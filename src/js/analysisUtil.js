// const SQRT_PI = Math.sqrt(Math.PI);
// const SQRT_2 = Math.sqrt(2);
// const FACTORIAL = [
//   1, 1, 2, 6, 24, 120, 720, 5040, 40320, 362880, 3628800, 39916800, 479001600,
//   6227020800, 87178291200, 1307674368000, 20922789888000, 355687428096000,
//   6402373705728000, 121645100408832000, 2432902008176640000,
//   51090942171709440000, 1.1240007277776077e21, 2.585201673888498e22,
//   6.204484017332394e23, 1.5511210043330986e25, 4.0329146112660565e26,
//   1.0888869450418352e28, 3.0488834461171384e29, 8.841761993739701e30,
//   2.6525285981219103e32, 8.222838654177922e33, 2.631308369336935e35,
//   8.683317618811886e36, 2.9523279903960412e38, 1.0333147966386144e40,
//   3.719933267899012e41, 1.3763753091226343e43, 5.23022617466601e44,
//   2.0397882081197442e46, 8.159152832478977e47, 3.3452526613163803e49,
//   1.4050061177528798e51, 6.041526306337383e52, 2.6582715747884485e54,
//   1.1962222086548019e56, 5.5026221598120885e57, 2.5862324151116818e59,
//   1.2413915592536073e61, 6.082818640342675e62, 3.0414093201713376e64,
//   1.5511187532873822e66, 8.065817517094388e67, 4.2748832840600255e69,
//   2.308436973392414e71, 1.2696403353658276e73, 7.109985878048635e74,
//   4.052691950487722e76, 2.350561331282879e78, 1.3868311854568986e80,
//   8.320987112741392e81, 5.075802138772248e83, 3.146997326038794e85,
//   1.98260831540444e87, 1.2688693218588417e89, 8.247650592082472e90,
//   5.443449390774431e92, 3.647111091818868e94, 2.4800355424368305e96,
//   1.711224524281413e98, 1.197857166996989e100, 8.504785885678622e101,
//   6.123445837688608e103, 4.4701154615126834e105, 3.3078854415193856e107,
//   2.480914081139539e109, 1.8854947016660498e111, 1.4518309202828584e113,
//   1.1324281178206295e115, 8.946182130782973e116, 7.156945704626378e118,
//   5.797126020747366e120, 4.75364333701284e122, 3.945523969720657e124,
//   3.314240134565352e126, 2.8171041143805494e128, 2.4227095383672724e130,
//   2.107757298379527e132, 1.8548264225739836e134, 1.6507955160908452e136,
//   1.4857159644817607e138, 1.3520015276784023e140, 1.24384140546413e142,
//   1.1567725070816409e144, 1.0873661566567424e146, 1.0329978488239052e148,
//   9.916779348709491e149, 9.619275968248206e151, 9.426890448883242e153,
//   9.33262154439441e155, 9.33262154439441e157, 9.425947759838354e159,
//   9.614466715035121e161, 9.902900716486175e163, 1.0299016745145622e166,
//   1.0813967582402903e168, 1.1462805637347078e170, 1.2265202031961373e172,
//   1.3246418194518284e174, 1.4438595832024928e176, 1.5882455415227421e178,
//   1.7629525510902437e180, 1.9745068572210728e182, 2.2311927486598123e184,
//   2.543559733472186e186, 2.925093693493014e188, 3.3931086844518965e190,
//   3.969937160808719e192, 4.6845258497542883e194, 5.574585761207603e196,
//   6.689502913449124e198, 8.09429852527344e200, 9.875044200833598e202,
//   1.2146304367025325e205, 1.5061417415111404e207, 1.8826771768889254e209,
//   2.372173242880046e211, 3.012660018457658e213, 3.8562048236258025e215,
//   4.9745042224772855e217, 6.466855489220472e219, 8.471580690878817e221,
//   1.118248651196004e224, 1.4872707060906852e226, 1.992942746161518e228,
//   2.6904727073180495e230, 3.659042881952547e232, 5.01288874827499e234,
//   6.917786472619486e236, 9.615723196941086e238, 1.346201247571752e241,
//   1.89814375907617e243, 2.6953641378881614e245, 3.8543707171800706e247,
//   5.550293832739301e249, 8.047926057471987e251, 1.17499720439091e254,
//   1.7272458904546376e256, 2.5563239178728637e258, 3.808922637630567e260,
// ];

function clamp(value, min, max) {
  return Math.max(min, Math.min(max, value));
}

// function error_function(x, n = 50) {
//   let sign = 1;
//   let i = 0;
//   let sum = 0;
//   for (i = 0; i < n; i++) {
//     sum +=
//       (sign == 1 ? Math.pow(x, 2 * i + 1) : -Math.pow(x, 2 * i + 1)) /
//       (2 * i + 1) /
//       FACTORIAL[i];
//     sign = -sign;
//   }
//   return (2 / SQRT_PI) * sum;
// }

// function CDF_normal_period(miu, sigma, x1, x2) {
//   function P_N(sigma, x) {
//     return 0.5 * error_function(x / SQRT_2 / sigma);
//   }
//   if (x1 < x2) {
//     return P_N(sigma, x2 - miu) - P_N(sigma, x1 - miu);
//   } else {
//     return 0;
//   }
// }

// function CDF_normal(miu, sigma, x) {
//   function P_N(sigma, x) {
//     return 0.5 * error_function(x / SQRT_2 / sigma);
//   }
//   return 0.5 + P_N(sigma, x - miu);
// }

function lichess_raw_wins(cp) {
  return Math.round(1000 / (1 + Math.exp(-0.004 * cp)));
}

function stockfish_14_wins(cp, ply) {
  // https://github.com/official-stockfish/Stockfish/blob/sf_14/src/uci.cpp#L200-L220
  const m = clamp(ply, 0, 240) / 64;
  const a =
    ((-3.68389304 * m + 30.07065921) * m + -60.52878723) * m + 149.53378557;
  const b =
    ((-2.0181857 * m + 15.85685038) * m + -29.83452023) * m + 47.59078827;
  const x = clamp(cp, -2000, 2000);
  return Math.round(0.5 + 1000 / (1 + Math.exp((a - x) / b)));
}

function average(number_list) {
  if (number_list instanceof Array) {
    let i = 0,
      sum = 0;
    for (i = 0; i < number_list.length; i++) {
      sum += number_list[i];
    }
    return number_list.length > 0 ? sum / number_list.length : 0;
  }
  return 0;
}

function standard_deviation(number_list) {
  if (number_list instanceof Array && number_list.length > 0) {
    let i = 0,
      sum = 0;
    const number_average = average(number_list);
    for (i = 0; i < number_list.length; i++) {
      sum +=
        (number_list[i] - number_average) * (number_list[i] - number_average);
    }
    return number_list.length > 0 ? Math.sqrt(sum / number_list.length) : 1;
  }
  return 1;
}

function sample_central_moment(number_list, n) {
  if (number_list instanceof Array && number_list.length > 0) {
    let i = 0,
      sum = 0;
    const number_average = average(number_list);
    for (i = 0; i < number_list.length; i++) {
      sum += Math.pow(number_list[i] - number_average, n);
    }
    return sum / number_list.length;
  }
  return NaN;
}

function skewness(number_list) {
  if (number_list instanceof Array && number_list.length > 0) {
    return (
      sample_central_moment(number_list, 3) /
        Math.pow(sample_central_moment(number_list, 2), 1.5) || 0
    );
  }
  return NaN;
}

function excess_kurtosis(number_list) {
  if (number_list instanceof Array && number_list.length > 0) {
    return (
      sample_central_moment(number_list, 4) /
        Math.pow(sample_central_moment(number_list, 2), 2) -
        3 || 0
    );
  }
  return NaN;
}

function maximum_likelihood_estimation_normal_distribution(number_list) {
  if (number_list instanceof Array && number_list.length > 0) {
    return {
      miu: average(number_list),
      sigma: standard_deviation(number_list),
    };
  }
  return null;
}

function get_accuracy(win_rate_loss_list) {
  if (win_rate_loss_list instanceof Array && win_rate_loss_list.length > 0) {
    function sigmoid(x) {
      return 2 / (Math.exp(-3 * x) + 1) - 1;
    }
    const distribution =
      maximum_likelihood_estimation_normal_distribution(win_rate_loss_list);
    console.log(distribution.miu, distribution.sigma);
    // if (distribution.sigma == 0) {
    //   return 1;
    // }
    // const cumulative_distribution = CDF_normal(distribution.miu, distribution.sigma, 0);
    const volatility_punishment_factor =
      1 - 1 * Math.pow(clamp(distribution.sigma, 0, 1), 0.5);
    const average_punishment_factor =
      1 - 1 * sigmoid(clamp(distribution.miu, 0, 1));
    // return (1 - cumulative_distribution) / cumulative_distribution * volatility_punishment_factor * average_punishment_factor;
    return volatility_punishment_factor * average_punishment_factor;
  }
  return NaN;
}

export function EvaluationToString(eval_num, is_mate) {
  if (is_mate) {
    return `#${eval_num > 0 ? "+" : ""}${parseInt(eval_num)}`;
  } else {
    return `${eval_num > 0 ? "+" : ""}${eval_num.toFixed(2)}`;
  }
}

export function GetEvaluationLevelDifference(
  eval_num_before,
  is_mate_before,
  eval_num_after,
  is_mate_after,
  is_first_mover = true,
) {
  function sigmoid(x) {
    return 22 * (2 / (1 + Math.exp(-(0.35 * x))) - 1);
  }
  let eval_before = is_mate_before
    ? 1000000 / eval_num_before
    : eval_num_before;
  let eval_after = is_mate_after ? 1000000 / eval_num_after : eval_num_after;
  let eval_difference = is_first_mover
    ? sigmoid(eval_after) - sigmoid(eval_before)
    : sigmoid(eval_before) - sigmoid(eval_after);
  return eval_difference >= 0
    ? Math.floor(eval_difference)
    : Math.ceil(eval_difference);
}

export function GetEvaluationDescription(eval_num, is_mate) {
  const better_side = eval_num > 0 ? "First" : eval_num < 0 ? "Second" : "none";
  const score = Math.abs(eval_num);
  if (isNaN(eval_num)) {
    return "Invalid evaluation";
  }
  if (is_mate) {
    if (eval_num == 0) {
      return "The game has ended";
    } else {
      return `${better_side} mover can win in ${score} move(s)`;
    }
  } else {
    if (score < 0.2) {
      return "The position is equal";
    } else if (score < 0.4) {
      return `${better_side} mover is minimally better`;
    } else if (score < 0.8) {
      return `${better_side} mover is slightly better`;
    } else if (score < 1.5) {
      return `${better_side} mover is better`;
    } else if (score < 2.5) {
      return `${better_side} mover is clearly better`;
    } else if (score < 5) {
      return `${better_side} mover has a decisive advantage`;
    } else if (score < 10) {
      return `${better_side} mover is winning`;
    } else {
      return `${better_side} mover is clearly winning`;
    }
  }
}

export function ClampEvaluation(
  EvaluationNumber,
  IsMate,
  MateNumberClampValue,
) {
  if (
    typeof EvaluationNumber != "number" ||
    typeof IsMate != "boolean" ||
    typeof MateNumberClampValue != "number"
  ) {
    throw TypeError();
  }
  return IsMate
    ? EvaluationNumber > 0
      ? MateNumberClampValue
      : -MateNumberClampValue
    : clamp(EvaluationNumber, -MateNumberClampValue, MateNumberClampValue);
}

export function UncappedEvaluation(
  EvaluationNumber,
  IsMate,
  MateEvaluationNumber = 100,
) {
  if (
    typeof EvaluationNumber != "number" ||
    typeof IsMate != "boolean" ||
    typeof MateEvaluationNumber != "number"
  ) {
    throw TypeError();
  }
  return IsMate
    ? EvaluationNumber > 0
      ? MateEvaluationNumber - EvaluationNumber
      : EvaluationNumber - MateEvaluationNumber
    : EvaluationNumber;
}

export function CentipawnLoss(
  EvaluationNumberBestMoveClamped,
  EvaluationNumberActualMoveClamped,
  IsFirstMoverPerspective,
) {
  if (
    typeof EvaluationNumberBestMoveClamped != "number" ||
    typeof EvaluationNumberActualMoveClamped != "number" ||
    typeof IsFirstMoverPerspective != "boolean"
  ) {
    throw TypeError();
  }
  return (
    (IsFirstMoverPerspective
      ? EvaluationNumberBestMoveClamped - EvaluationNumberActualMoveClamped
      : EvaluationNumberActualMoveClamped - EvaluationNumberBestMoveClamped) *
    100
  );
}

export function WinRateLoss(
  EvaluationNumberBestMoveUncapped,
  EvaluationNumberActualMoveUncapped,
  IsFirstMoverPerspective,
) {
  if (
    typeof EvaluationNumberBestMoveUncapped != "number" ||
    typeof EvaluationNumberActualMoveUncapped != "number" ||
    typeof IsFirstMoverPerspective != "boolean"
  ) {
    throw TypeError();
  }
  function sigmoid(x) {
    return 1000 / (Math.exp(-0.003 * x) + 1);
  }
  return IsFirstMoverPerspective
    ? (sigmoid(EvaluationNumberBestMoveUncapped * 100) -
        sigmoid(EvaluationNumberActualMoveUncapped * 100)) /
        1000
    : (sigmoid(EvaluationNumberActualMoveUncapped * 100) -
        sigmoid(EvaluationNumberBestMoveUncapped * 100)) /
        1000;
}

export function CentipawnToWinDrawLoss(EvaluationNumber, Model, HalfMoveCount) {
  if (
    typeof EvaluationNumber != "number" ||
    typeof Model != "string" ||
    typeof HalfMoveCount != "number"
  ) {
    throw TypeError();
  }
  const centipawn_evaluation = EvaluationNumber * 100;
  let wins = 0,
    losses = 0,
    draws = 0;
  if (Model == "lichess") {
    wins = lichess_raw_wins(clamp(centipawn_evaluation, -1000, 1000));
    losses = 1000 - wins;
  } else if (Model == "stockfish") {
    wins = stockfish_14_wins(centipawn_evaluation, HalfMoveCount);
    losses = stockfish_14_wins(-centipawn_evaluation, HalfMoveCount);
  } else {
    return null;
  }
  draws = 1000 - wins - losses;
  return { wins: wins, draws: draws, losses: losses };
}

export function WinDrawLossExpectation(Wins, Draws, Losses) {
  if (
    typeof Wins != "number" ||
    typeof Draws != "number" ||
    typeof Losses != "number"
  ) {
    throw TypeError();
  }
  return (Wins + 0.5 * Draws) / (Wins + Draws + Losses);
}

export function ExpectationLoss(
  EvaluationNumberBestMove,
  EvaluationNumberActualMove,
  Model,
  HalfMoveCount,
  IsFirstMoverPerspective = true,
) {
  if (
    typeof EvaluationNumberBestMove != "number" ||
    typeof EvaluationNumberActualMove != "number" ||
    typeof Model != "string" ||
    typeof HalfMoveCount != "number"
  ) {
    throw TypeError();
  }
  const wdl_1 = CentipawnToWinDrawLoss(
    EvaluationNumberBestMove,
    Model,
    HalfMoveCount,
  );
  const wdl_2 = CentipawnToWinDrawLoss(
    EvaluationNumberActualMove,
    Model,
    HalfMoveCount,
  );
  if (IsFirstMoverPerspective) {
    return (
      WinDrawLossExpectation(wdl_1.wins, wdl_1.draws, wdl_1.losses) -
      WinDrawLossExpectation(wdl_2.wins, wdl_2.draws, wdl_2.losses)
    );
  } else {
    return (
      WinDrawLossExpectation(wdl_2.wins, wdl_2.draws, wdl_2.losses) -
      WinDrawLossExpectation(wdl_1.wins, wdl_1.draws, wdl_1.losses)
    );
  }
}

export function EqualWeightedExpectationLossLichessModel(
  EvaluationNumberBestMove,
  EvaluationNumberActualMove,
  HalfMoveCount,
  IsFirstMoverPerspective = true,
) {
  const expectation_loss = ExpectationLoss(
    EvaluationNumberBestMove,
    EvaluationNumberActualMove,
    "lichess",
    HalfMoveCount,
    IsFirstMoverPerspective,
  );
  const wdl = CentipawnToWinDrawLoss(
    IsFirstMoverPerspective
      ? EvaluationNumberBestMove
      : -EvaluationNumberBestMove,
    "lichess",
    HalfMoveCount,
  );
  const expectation_value = WinDrawLossExpectation(
    wdl.wins,
    wdl.draws,
    wdl.losses,
  );
  return expectation_loss / expectation_value;
}

class PositionEvaluation {
  constructor(
    EvaluationNumberBestMove,
    IsBestMoveMate,
    EvaluationNumberActualMove,
    IsActualMoveMate,
    IsFirstMoverPerspective,
    IsActualMoveBestMove,
    LevelDifference,
  ) {
    if (
      typeof EvaluationNumberBestMove != "number" ||
      typeof IsBestMoveMate != "boolean" ||
      typeof EvaluationNumberActualMove != "number" ||
      typeof IsActualMoveMate != "boolean" ||
      typeof IsFirstMoverPerspective != "boolean" ||
      typeof IsActualMoveBestMove != "boolean" ||
      typeof LevelDifference != "number"
    ) {
      throw TypeError();
    }
    this.EvaluationNumberBestMove = EvaluationNumberBestMove;
    this.IsBestMoveMate = IsBestMoveMate;
    this.EvaluationNumberActualMove = EvaluationNumberActualMove;
    this.IsActualMoveMate = IsActualMoveMate;
    this.IsFirstMoverPerspective = IsFirstMoverPerspective;
    this.IsActualMoveBestMove = IsActualMoveBestMove;
    this.LevelDifference = LevelDifference;
  }
}

export class AnalysisStatistics {
  constructor() {
    this.Evaluations = [];
    this.MATE_NUMBER_CLAMP_VALUE = 10;
    this.Blunders = 0;
    this.Mistakes = 0;
    this.Inaccuracies = 0;
    this.AcceptableMoves = 0;
    this.SuboptimalMoves = 0;
    this.BestMoves = 0;
    this.TotalMoves = 0;
    this.TotalMeaningfulMoves = 0;
    this.Accuracy = 0;
    this.CentipawnLoss = 0;
    this.CentipawnLossOnBlunders = 0;
    this.CentipawnLossOnMistakes = 0;
    this.CentipawnLossOnInaccuracies = 0;
    this.ExpectationLossStockfish = 0;
    this.EqualWeightedExpectationLossLichessModel = 0;
    this.WinRateLossMean = 0;
    this.WinRateLossDeviation = 0;
    this.WinRateLossSkewness = 0;
    this.WinRateLossExcessKurtosis = 0;
  }

  PushEvaluation(
    EvaluationNumberBestMove,
    IsBestMoveMate,
    EvaluationNumberActualMove,
    IsActualMoveMate,
    IsFirstMoverPerspective,
    IsActualMoveBestMove,
  ) {
    if (
      typeof EvaluationNumberBestMove != "number" ||
      typeof IsBestMoveMate != "boolean" ||
      typeof EvaluationNumberActualMove != "number" ||
      typeof IsActualMoveMate != "boolean" ||
      typeof IsFirstMoverPerspective != "boolean" ||
      typeof IsActualMoveBestMove != "boolean"
    ) {
      throw TypeError();
    }
    const level_difference = GetEvaluationLevelDifference(
      EvaluationNumberBestMove,
      IsBestMoveMate,
      EvaluationNumberActualMove,
      IsActualMoveMate,
      IsFirstMoverPerspective,
    );
    this.TotalMoves++;
    this.Evaluations.push(
      new PositionEvaluation(
        EvaluationNumberBestMove,
        IsBestMoveMate,
        EvaluationNumberActualMove,
        IsActualMoveMate,
        IsFirstMoverPerspective,
        IsActualMoveBestMove,
        level_difference,
      ),
    );
    if (IsActualMoveBestMove) {
      this.BestMoves++;
      return "bestmove";
    } else if (level_difference <= -8) {
      this.Blunders++;
      return "blunder";
    } else if (level_difference <= -4) {
      this.Mistakes++;
      return "mistake";
    } else if (level_difference <= -2) {
      this.Inaccuracies++;
      return "inaccuracy";
    } else if (level_difference <= -1) {
      this.AcceptableMoves++;
      return "acceptable";
    } else {
      this.SuboptimalMoves++;
      return "suboptimal";
    }
  }

  Calculate() {
    const evaluations = this.Evaluations.filter(
      (value) => value instanceof PositionEvaluation,
    );
    const meaningful_move_marks = evaluations.map(() => true);
    let i = 0;
    let invalid_evaluation_start_index = null;
    let invalid_end_sequence_type = "";
    let current_evaluation;
    let centipawn_loss = 0;
    let eval_num_before_clamped = 0;
    let eval_num_after_clamped = 0;
    let eval_num_before_uncapped = 0;
    let eval_num_after_uncapped = 0;
    let win_rate_loss_list = [];

    // Ignore moves on dead drawn, clear win or forced mate (Described as "Exploitability" in https://github.com/ianfab/chess-analysis/blob/main/README.md)
    for (i = evaluations.length - 1; i >= 0; i--) {
      current_evaluation = evaluations[i];
      if (
        current_evaluation.EvaluationNumberBestMove == 0 &&
        current_evaluation.EvaluationNumberActualMove == 0
      ) {
        // Continuous exact 0 evaluations sequence till end of the game in evaluation history is considered as dead drawn move sequence
        // Such sequence will be removed
        if (!invalid_end_sequence_type) {
          invalid_end_sequence_type = "draw";
        } else if (invalid_end_sequence_type != "draw") {
          break;
        }
        invalid_evaluation_start_index = i;
      } else if (
        current_evaluation.EvaluationNumberBestMove *
          current_evaluation.EvaluationNumberActualMove >=
          0 &&
        ((current_evaluation.IsBestMoveMate &&
          current_evaluation.IsActualMoveMate) ||
          (Math.abs(current_evaluation.EvaluationNumberBestMove) >=
            this.MATE_NUMBER_CLAMP_VALUE &&
            Math.abs(current_evaluation.EvaluationNumberActualMove) >=
              this.MATE_NUMBER_CLAMP_VALUE))
      ) {
        // Forced mate (same side) or clearly winning / losing positions (same side) are not meaningful
        if (!invalid_end_sequence_type) {
          invalid_end_sequence_type = "mate";
        } else if (invalid_end_sequence_type != "mate") {
          break;
        }
        invalid_evaluation_start_index = i;
      } else {
        break;
      }
    }
    if (invalid_evaluation_start_index != null) {
      for (i = invalid_evaluation_start_index; i < evaluations.length; i++) {
        meaningful_move_marks[i] = false;
      }
    }
    console.log("Evaluations:", evaluations);
    console.log("Meaningful move marks:", meaningful_move_marks);
    this.TotalMeaningfulMoves = meaningful_move_marks.filter(
      (value) => value == true,
    ).length;
    for (i = 0; i < evaluations.length; i++) {
      if (meaningful_move_marks[i]) {
        current_evaluation = evaluations[i];
        if (!current_evaluation.IsActualMoveBestMove) {
          eval_num_before_clamped = ClampEvaluation(
            current_evaluation.EvaluationNumberBestMove,
            current_evaluation.IsBestMoveMate,
            this.MATE_NUMBER_CLAMP_VALUE,
          );
          eval_num_after_clamped = ClampEvaluation(
            current_evaluation.EvaluationNumberActualMove,
            current_evaluation.IsActualMoveMate,
            this.MATE_NUMBER_CLAMP_VALUE,
          );
          eval_num_before_uncapped = UncappedEvaluation(
            current_evaluation.EvaluationNumberBestMove,
            current_evaluation.IsBestMoveMate,
          );
          eval_num_after_uncapped = UncappedEvaluation(
            current_evaluation.EvaluationNumberActualMove,
            current_evaluation.IsActualMoveMate,
          );
          win_rate_loss_list.push(
            WinRateLoss(
              eval_num_before_uncapped,
              eval_num_after_uncapped,
              current_evaluation.IsFirstMoverPerspective,
            ),
          );

          // Centipawn loss calculation
          centipawn_loss = CentipawnLoss(
            eval_num_before_clamped,
            eval_num_after_clamped,
            current_evaluation.IsFirstMoverPerspective,
          );
          this.CentipawnLoss += centipawn_loss;
          if (current_evaluation.LevelDifference <= -8) {
            this.CentipawnLossOnBlunders += centipawn_loss;
          } else if (current_evaluation.LevelDifference <= -4) {
            this.CentipawnLossOnMistakes += centipawn_loss;
          } else if (current_evaluation.LevelDifference <= -2) {
            this.CentipawnLossOnInaccuracies += centipawn_loss;
          }

          this.ExpectationLossStockfish += ExpectationLoss(
            eval_num_before_uncapped,
            eval_num_after_uncapped,
            "stockfish",
            this.TotalMoves,
            current_evaluation.IsFirstMoverPerspective,
          );

          this.EqualWeightedExpectationLossLichessModel +=
            EqualWeightedExpectationLossLichessModel(
              eval_num_before_uncapped,
              eval_num_after_uncapped,
              this.TotalMoves,
              current_evaluation.IsFirstMoverPerspective,
            );
        } else {
          win_rate_loss_list.push(0);
        }
      }
    }

    this.CentipawnLoss /= this.TotalMeaningfulMoves;
    this.CentipawnLossOnBlunders /= this.Blunders;
    this.CentipawnLossOnMistakes /= this.Mistakes;
    this.CentipawnLossOnInaccuracies /= this.Inaccuracies;
    this.ExpectationLossStockfish /= this.TotalMoves;
    this.EqualWeightedExpectationLossLichessModel /= this.TotalMoves;
    this.Accuracy = get_accuracy(win_rate_loss_list);
    this.WinRateLossMean = average(win_rate_loss_list);
    this.WinRateLossDeviation = standard_deviation(win_rate_loss_list);
    this.WinRateLossSkewness = skewness(win_rate_loss_list);
    this.WinRateLossExcessKurtosis = excess_kurtosis(win_rate_loss_list);
  }
}

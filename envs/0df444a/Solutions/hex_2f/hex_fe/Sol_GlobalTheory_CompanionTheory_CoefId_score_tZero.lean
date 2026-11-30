-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CoefId.score_tZero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:07:25.285624+00:00
-- url     : https://prove2.me/submissions/24b5033e-4943-4fda-94f0-215fdab9cc50

import Mathlib
import Definitions.hex_ec.hex_3e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_HighestVectorsRegularLine
import Definitions.hex_9d.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WtRInjective
import Definitions.hex_54.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TZero
import Definitions.hex_b4.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonomialCoefficientComparisonStatement
import Definitions.hex_1c.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeylDenominatorProductStatement
import Definitions.hex_2e.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VandermondeSquaresStatement
import Definitions.hex_52.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProdPairSumsEqSumPowersetScoreStatement
import Definitions.hex_43.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScoreTZeroEqLevelCountStatement
import Definitions.hex_31.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScoreRigidityPermEqOneStatement
import Definitions.hex_63.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HarmonicWeightsCoefficient
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_21.hex_87.Thm_GlobalTheory_T_score_tZero_eq_level_count


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCountG
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CoefId
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.CoefId
theorem _root_.solution (lev : Fin n → ℕ) (hm : Monotone lev) (a : Fin n) :
    score (tZero lev) a = ((univ.filter fun b => lev a < lev b).card : ℤ) -
      ((univ.filter fun b => lev b < lev a).card : ℤ) + ((a : ℕ) : ℤ) :=
  GlobalTheory.T.score_tZero_eq_level_count lev hm a
end GlobalTheory.CompanionTheory.CoefId

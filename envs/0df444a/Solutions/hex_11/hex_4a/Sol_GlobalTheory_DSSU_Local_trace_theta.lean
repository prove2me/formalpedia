-- Prove2me | solution 1 for GlobalTheory.DSSU.Local.trace_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:33:30.728179+00:00
-- url     : https://prove2.me/submissions/b9edd4af-5f25-4170-8216-9bc991fdf725

import Mathlib
import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_8f.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDensityOfImmersion
import Definitions.hex_28.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TraceFreeDerivCongrOnUnitaryGroup
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.DSSU GlobalTheory.DSSU.Local
variable {n : ℕ}
namespace GlobalTheory.DSSU.Local
theorem _root_.solution (ε : Fin n → Bool) (Z : Matrix (Fin n) (Fin n) ℂ) (hZ : Z.trace = 0) :
    (Formalism.REAL.Jm ε * Zᴴ * Formalism.REAL.Jm ε).trace = 0 := by
  rw [Matrix.trace_mul_cycle, Formalism.REAL.Jm_mul_self, Matrix.one_mul, Matrix.trace_conjTranspose, hZ, star_zero]
end GlobalTheory.DSSU.Local

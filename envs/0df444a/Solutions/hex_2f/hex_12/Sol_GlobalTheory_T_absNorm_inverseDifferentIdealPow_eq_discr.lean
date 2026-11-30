-- Prove2me | solution 1 for GlobalTheory.T.absNorm_inverseDifferentIdealPow_eq_discr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:34:28.984726+00:00
-- url     : https://prove2.me/submissions/78bc3bc4-b3e0-4bf4-8245-7a9996d3ea95

import Mathlib
import Definitions.hex_83.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AbsNormInverseDifferentIdealPowEqDiscr
import Definitions.hex_21.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImV
import Definitions.hex_da.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AbsNormInverseDifferentIdealPowEqDiscrStatement
import Theorems.hex_8a.hex_e8.Thm_GlobalTheory_SnMass_VolN_absNorm_dInv_eq_abs_discr_pow_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN GlobalTheory.SnMass.SkewVol
open scoped TensorProduct ENNReal nonZeroDivisors Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (j : ℕ), (FractionalIdeal.absNorm (dInv K j) : ℝ) = (|(discr K : ℝ)| ^ j)⁻¹ := by
  first | exact @GlobalTheory.SnMass.VolN.absNorm_dInv_eq_abs_discr_pow_inv | exact GlobalTheory.SnMass.VolN.absNorm_dInv_eq_abs_discr_pow_inv | (intros; apply GlobalTheory.SnMass.VolN.absNorm_dInv_eq_abs_discr_pow_inv <;> assumption)
end _root_.GlobalTheory.T

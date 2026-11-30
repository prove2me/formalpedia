-- Prove2me | solution 1 for GlobalTheory.SqIntSU.norm_det_umat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:19:50.321125+00:00
-- url     : https://prove2.me/submissions/e8eea069-c79e-44c3-8337-b55422efad30

import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_77.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SquareIntegrableIffExtension
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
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
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.SqIntSU
variable {n : ℕ}
attribute [local instance] circleBorelMS
attribute [local instance] circleBorelSpace
variable (ε : Fin n → Bool)
attribute [local instance] locallyCompact_special
attribute [local instance] secondCountable_special
attribute [local instance] sigmaCompact_special
namespace GlobalTheory.SqIntSU
theorem _root_.solution (g : UJ ε) : ‖(umat g).det‖ = 1 := by
  have hg : (umat g)ᴴ * Jm ε * umat g = Jm ε := g.2
  have h := congrArg Matrix.det hg
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose] at h
  have hJ : (Jm ε).det ≠ 0 := by
    have h1 := congrArg Matrix.det (Jm_mul_self ε)
    rw [Matrix.det_mul, Matrix.det_one] at h1
    exact left_ne_zero_of_mul_eq_one h1
  have h2 : star (umat g).det * (umat g).det = 1 := by
    have h3 : (star (umat g).det * (umat g).det) * (Jm ε).det = 1 * (Jm ε).det := by
      rw [one_mul]
      calc (star (umat g).det * (umat g).det) * (Jm ε).det = star (umat g).det * (Jm ε).det * (umat g).det := by ring
        _ = (Jm ε).det := h
    exact mul_right_cancel₀ hJ h3
  rw [Complex.star_def, Complex.conj_mul'] at h2
  have h4 : ‖(umat g).det‖ ^ 2 = 1 := by exact_mod_cast h2
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h4
end GlobalTheory.SqIntSU

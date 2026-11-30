-- Prove2me | solution 1 for GlobalTheory.SmoothCentral.contDiff_det_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:20:23.741411+00:00
-- url     : https://prove2.me/submissions/3945e738-fd2c-4350-80ab-c63bf96d2e0e

import Mathlib
import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_21.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothOnGroupOfSpecial
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_59.hex_11.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SmoothCentral
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace GlobalTheory.SmoothCentral
theorem _root_.solution : ContDiff ℝ ∞ (fun x : Matrix (Fin n) (Fin n) ℂ => x.det) := by
  have h : (fun x : Matrix (Fin n) (Fin n) ℂ => x.det) =
      fun x => ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, x (σ i) i := by
    funext x
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
  rw [h]
  refine ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => ?_)
  exact contDiff_apply_apply (𝕜 := ℝ) (E := ℂ) (σ i) i
end GlobalTheory.SmoothCentral

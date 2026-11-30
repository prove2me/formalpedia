-- Prove2me | solution 1 for GlobalTheory.SmChart.hasStrictFDerivAt_cay
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:21:14.098254+00:00
-- url     : https://prove2.me/submissions/7ffa2329-b444-4fce-9007-48c7f4a41bd0

import Mathlib
import Definitions.hex_f6.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LinMulti
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_46.hex_84.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ISmulOneMemUnitaryLie
import Definitions.hex_e8.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothVectorsLieIff
import Theorems.hex_bd.hex_06.Thm_GlobalTheory_SmChart_isUnit_two

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.MainNotions.S GlobalTheory.Ell Filter
open scoped InnerProductSpace ContDiff Topology
open GlobalTheory GlobalTheory.SmChart
variable {n : ℕ}
attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
namespace GlobalTheory.SmChart
theorem _root_.solution :
    HasStrictFDerivAt (cay : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ)
      (1 : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ) 1 := by
  have h2 := (isUnit_two (n := n))
  obtain ⟨L, hL⟩ : ∃ L : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ,
      HasStrictFDerivAt (Ring.inverse : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) L
      ((fun g : Matrix (Fin n) (Fin n) ℂ => g + 1) 1) :=
    ⟨_, hasStrictFDerivAt_ringInverse (𝕜 := ℝ) h2.unit⟩
  have hadd : HasStrictFDerivAt (fun g : Matrix (Fin n) (Fin n) ℂ => g + 1)
      (ContinuousLinearMap.id ℝ (Matrix (Fin n) (Fin n) ℂ)) 1 :=
    (hasStrictFDerivAt_id (1 : Matrix (Fin n) (Fin n) ℂ)).add_const 1
  have hu := (HasStrictFDerivAt.comp (f := fun g : Matrix (Fin n) (Fin n) ℂ => g + 1) (1 : Matrix (Fin n) (Fin n) ℂ)
    hL hadd).const_mul (1 + 1)
  have hv : HasStrictFDerivAt (fun g : Matrix (Fin n) (Fin n) ℂ => g - 1)
      (ContinuousLinearMap.id ℝ (Matrix (Fin n) (Fin n) ℂ)) 1 :=
    (hasStrictFDerivAt_id (1 : Matrix (Fin n) (Fin n) ℂ)).sub_const 1
  have hm := hu.fun_mul' hv
  have e : (cay : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) =
      fun g => (1 + 1) * (Ring.inverse ∘ fun g : Matrix (Fin n) (Fin n) ℂ => g + 1) g * (g - 1) := by
    funext g; rfl
  rw [e]
  refine hm.congr_fderiv ?_
  ext1 H
  change (1 + 1) * Ring.inverse ((1 : Matrix (Fin n) (Fin n) ℂ) + 1) * H + _ * ((1 : Matrix (Fin n) (Fin n) ℂ) - 1) = H
  rw [Ring.mul_inverse_cancel _ h2, one_mul, sub_self, mul_zero, add_zero]
end GlobalTheory.SmChart

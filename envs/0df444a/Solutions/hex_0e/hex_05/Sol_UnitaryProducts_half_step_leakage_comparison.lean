-- Prove2me | solution 1 for UnitaryProducts.half_step_leakage_comparison
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:27:43.023968+00:00
-- url     : https://prove2.me/submissions/14c4b83b-4fcf-47ef-a34b-cc60a03f133f

module
public import Definitions.hex_ea.hex_6b.Def_UnitaryProducts_Approximation_SimulationError
public import Definitions.hex_cb.hex_8e.Def_UnitaryProducts_Evolution_RoundedTransfer
public import Definitions.hex_6f.hex_69.Def_UnitaryProducts_Evolution_UnitaryGenerators
public import Theorems.hex_96.hex_5a.Thm_UnitaryProducts_commute_evol_right
public import Theorems.hex_69.hex_a8.Thm_UnitaryProducts_norm_evol_mul_mul_evol
public import Theorems.hex_8a.hex_3a.Thm_UnitaryProducts_projector_leakage_comparison


set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex
open UnitaryProducts
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution {H₀ H₁ P Q : 𝕄}
    (hH₀ : H₀.IsHermitian) (hH₁ : H₁.IsHermitian)
    (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hPc : Commute P H₀) (hQc : Commute Q H₁) (W U : 𝕄) :
    |‖(1 - Q) * W * P‖ - ‖(1 - Q) * U * P‖|
      ≤ ‖W - evol H₁ (-(1 / 2)) * U * evol H₀ (1 / 2)‖ := by
  have hQ' : Commute (1 - Q) (evol H₁ (-(1 / 2))) :=
    (Commute.one_left _).sub_left (commute_evol_right hQc _)
  have hP' : Commute P (evol H₀ (1 / 2)) := commute_evol_right hPc _
  have e : (1 - Q) * (evol H₁ (-(1 / 2)) * U * evol H₀ (1 / 2)) * P
      = evol H₁ (-(1 / 2)) * ((1 - Q) * U * P) * evol H₀ (1 / 2) := by
    simp only [mul_assoc]; rw [← hP'.eq, ← mul_assoc, hQ'.eq, mul_assoc]
  have hn : ‖(1 - Q) * U * P‖
      = ‖(1 - Q) * (evol H₁ (-(1 / 2)) * U * evol H₀ (1 / 2)) * P‖ := by
    rw [e, norm_evol_mul_mul_evol hH₁ hH₀]
  rw [hn]; exact projector_leakage_comparison hP hQ le_rfl
end UnitaryProducts

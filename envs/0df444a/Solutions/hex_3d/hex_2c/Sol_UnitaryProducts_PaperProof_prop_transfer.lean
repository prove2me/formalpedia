-- Prove2me | solution 1 for UnitaryProducts.PaperProof.prop_transfer
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:36:26.233534+00:00
-- url     : https://prove2.me/submissions/6b3e7866-2f9d-4e76-9179-cd1182a3ece1

module
public import Definitions.hex_f0.hex_19.Def_UnitaryProducts_Approximation_Adiabatic
public import Definitions.hex_71.hex_d8.Def_UnitaryProducts_PaperProof_PropTransfer
public import Theorems.hex_8b.hex_3d.Thm_UnitaryProducts_PaperProof_transfer_identity
public import Theorems.hex_76.hex_a5.Thm_UnitaryProducts_PaperProof_transfer_phase_norm
public import Theorems.hex_65.hex_f2.Thm_UnitaryProducts_norm_le_one_of_isStarProjection


set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {P Q Pt Qt U W A B : 𝕄}
    (hP : IsStarProjection P) (_hQ : IsStarProjection Q)
    (hPt : IsStarProjection Pt) (hQt : IsStarProjection Qt)
    (hA : A ∈ unitary 𝕄) (hB : B ∈ unitary 𝕄)
    (hAQ : Commute A Qt) (hBP : Commute B Pt) :
    |‖(1 - Qt) * W * Pt‖ - ‖(1 - Q) * U * P‖| ≤
      ‖A * W * B - U‖ + ‖U‖ * (‖Pt - P‖ + ‖Qt - Q‖) := by
  have hphase := transfer_phase_norm W hA hB hAQ hBP
  have hPc := norm_le_one_of_isStarProjection hP
  have hPtc := norm_le_one_of_isStarProjection hPt
  have hQtc := norm_le_one_of_isStarProjection hQt.one_sub
  have herror : ‖(1 - Qt) * (A * W * B - U) * Pt‖ ≤ ‖A * W * B - U‖ := by
    simpa only [one_mul, mul_one] using
      norm_mul_le_of_le (norm_mul_le_of_le hQtc (le_refl ‖A * W * B - U‖)) hPtc
  have hfinal : ‖(Q - Qt) * U * P‖ ≤ ‖Qt - Q‖ * ‖U‖ := by
    simpa only [mul_one, norm_sub_rev] using
      norm_mul_le_of_le (norm_mul_le (Q - Qt) U) hPc
  have hinitial : ‖(1 - Qt) * U * (Pt - P)‖ ≤ ‖U‖ * ‖Pt - P‖ := by
    simpa only [one_mul] using
      norm_mul_le_of_le (norm_mul_le_of_le hQtc (le_refl ‖U‖)) (le_refl ‖Pt - P‖)
  calc
    _ = |‖(1 - Qt) * A * W * B * Pt‖ - ‖(1 - Q) * U * P‖| := by rw [hphase]
    _ ≤ ‖(1 - Qt) * A * W * B * Pt - (1 - Q) * U * P‖ := abs_norm_sub_norm_le _ _
    _ = ‖(1 - Qt) * (A * W * B - U) * Pt +
          (Q - Qt) * U * P + (1 - Qt) * U * (Pt - P)‖ := by rw [transfer_identity]
    _ ≤ ‖A * W * B - U‖ + ‖Qt - Q‖ * ‖U‖ + ‖U‖ * ‖Pt - P‖ :=
      norm_add_le_of_le (norm_add_le_of_le herror hfinal) hinitial
    _ = _ := by ring
end UnitaryProducts.PaperProof

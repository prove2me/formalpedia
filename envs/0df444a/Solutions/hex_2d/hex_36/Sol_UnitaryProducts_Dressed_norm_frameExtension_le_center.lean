-- Prove2me | solution 1 for UnitaryProducts.Dressed.norm_frameExtension_le_center
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:22:43.033925+00:00
-- url     : https://prove2.me/submissions/184ed4b7-513f-4883-a6be-127a0c1f37fe

module
public import Definitions.hex_4d.hex_03.Def_UnitaryProducts_Corrector_PeriodicFrameDecomposition
public import Definitions.hex_01.hex_04.Def_UnitaryProducts_Corrector_SeparatedFrameBounds
public import Mathlib.Data.Matrix.Basis
public import Definitions.hex_03.hex_29.Def_UnitaryProducts_Corrector_SineBounds
public import Definitions.hex_df.hex_78.Def_UnitaryProducts_Corrector_PeriodicCharacterization
public import Definitions.hex_10.hex_4f.Def_UnitaryProducts_Comparison_EndpointFrame
public import Theorems.hex_72.hex_36.Thm_UnitaryProducts_Dressed_norm_cellPrimitive_sub_center_le
public import Theorems.hex_13.hex_71.Thm_UnitaryProducts_evol_add
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_45.hex_e2.Thm_UnitaryProducts_norm_evol_conj_le
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator
open Real Complex Set MeasureTheory
noncomputable section
open UnitaryProducts UnitaryProducts.Dressed
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Dressed
theorem _root_.solution (h D Ybar : 𝕄) (hh : h.IsHermitian) (s : ℝ) :
    ‖frameExtension h D Ybar s‖ ≤
      ‖frameExtension h D Ybar (1/2)‖+(s-1/2)^2/2*‖D‖ := by
  have hrot : evol h (s-1/2)*frameExtension h D Ybar (1/2)*evol h (-(s-1/2)) =
      evol h s*(Ybar+cellPrimitive h D (1/2))*evol h (-s) := by
    simp only [frameExtension, ← mul_assoc, ← evol_add, sub_add_cancel]
    rw [mul_assoc, ← evol_add, show -(1/2:ℝ)+ -(s-1/2) = -s by ring]
  have he : frameExtension h D Ybar s =
      evol h (s-1/2)*frameExtension h D Ybar (1/2)*evol h (-(s-1/2)) +
      evol h s*(cellPrimitive h D s-cellPrimitive h D (1/2))*evol h (-s) := by
    rw [hrot, frameExtension]
    simp only [mul_add, add_mul, mul_sub, sub_mul]
    abel
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · simpa only [neg_neg] using norm_evol_conj_le hh (frameExtension h D Ybar (1/2)) (-(s-1/2))
  · simpa only [neg_neg] using
      (norm_evol_conj_le hh (cellPrimitive h D s-cellPrimitive h D (1/2)) (-s)).trans
        (norm_cellPrimitive_sub_center_le h D hh s)
end UnitaryProducts.Dressed

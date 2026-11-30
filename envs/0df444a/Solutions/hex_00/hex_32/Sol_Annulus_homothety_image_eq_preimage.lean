-- Prove2me | solution 1 for Annulus.homothety_image_eq_preimage
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:21:41.266129+00:00
-- url     : https://prove2.me/submissions/a7b75616-3dd6-4897-b406-df2255f59970

module
public import Definitions.hex_62.hex_2e.Def_PlanksLean_Overlap_Basic
public import Definitions.hex_a8.hex_38.Def_PlanksLean_Overlap_Cone

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
namespace Annulus
theorem _root_.solution (v : Plane) {t : ℝ} (ht : t ≠ 0) (K : Set Plane) :
    AffineMap.homothety v t '' K = AffineMap.homothety v t⁻¹ ⁻¹' K := by
  ext y
  simp only [mem_image, mem_preimage, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
  constructor
  · rintro ⟨x, hx, rfl⟩
    convert hx using 1
    rw [add_sub_cancel_right, smul_smul, inv_mul_cancel₀ ht, one_smul, sub_add_cancel]
  · intro hy
    refine ⟨_, hy, ?_⟩
    rw [add_sub_cancel_right, smul_smul, mul_inv_cancel₀ ht, one_smul, sub_add_cancel]
end Annulus

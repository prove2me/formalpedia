-- Prove2me | solution 2 for image_mul_ofReal_setOf
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:07:46.872659+00:00
-- url     : https://prove2.me/submissions/19b8a2e3-b9fd-4dcb-93cd-848bb8de4cf6

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
theorem _root_.solution {r : ℝ} (hr : 0 < r) (P : ℝ → Prop) :
    (fun η : ℂ => (r : ℂ) * η) '' {η | P ‖η‖} = {z | P (‖z‖ / r)} := by
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  ext z
  simp only [mem_image, mem_setOf_eq]
  constructor
  · rintro ⟨η, hη, rfl⟩
    rwa [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
      mul_div_cancel_left₀ _ hr.ne']
  · intro hz
    refine ⟨z / r, ?_, by field_simp⟩
    rwa [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]

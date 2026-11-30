-- Prove2me | solution 1 for PolyaBridge.CoerciveForm.formInverse_positive
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:29:48.927129+00:00
-- url     : https://prove2.me/submissions/6bde148e-c47b-45e6-9d31-49299e773d61

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_05.hex_c9.Thm_PolyaBridge_CoerciveForm_formInverse_inner
public import Theorems.hex_87.hex_4d.Thm_PolyaBridge_CoerciveForm_formInverse_symmetric
public import Theorems.hex_c9.hex_23.Thm_PolyaBridge_CoerciveForm_form_self_nonneg

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
open PolyaBridge PolyaBridge.CoerciveForm
open scoped InnerProductSpace
variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
namespace PolyaBridge.CoerciveForm
theorem _root_.solution (J : V →L[ℝ] H) (B : V →L[ℝ] V →L[ℝ] ℝ)
    (hB : IsCoercive B) (hBsym : ∀ u v, B u v = B v u) :
    (formInverse J B hB).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff]
  refine ⟨formInverse_symmetric J B hB hBsym, ?_⟩
  intro f
  rw [formInverse_inner]
  exact form_self_nonneg B hB _
end PolyaBridge.CoerciveForm

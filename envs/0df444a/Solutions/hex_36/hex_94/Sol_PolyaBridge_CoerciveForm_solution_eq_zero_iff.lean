-- Prove2me | solution 1 for PolyaBridge.CoerciveForm.solution_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:30:07.441889+00:00
-- url     : https://prove2.me/submissions/f6e4edee-e507-4ceb-884b-3ef677fe0be8

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_01.hex_57.Thm_PolyaBridge_AbstractForm_adjoint_eq_zero_iff
public import Theorems.hex_e1.hex_24.Thm_PolyaBridge_CoerciveForm_riesz_solution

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
theorem _root_.solution (J : V →L[ℝ] H) (hJdense : DenseRange J)
    (B : V →L[ℝ] V →L[ℝ] ℝ) (hB : IsCoercive B) (f : H) :
    solution J B hB f = 0 ↔ f = 0 := by
  constructor
  · intro hf
    apply (AbstractForm.adjoint_eq_zero_iff J hJdense f).mp
    rw [← riesz_solution J B hB f, hf, map_zero]
  · rintro rfl
    exact map_zero _
end PolyaBridge.CoerciveForm

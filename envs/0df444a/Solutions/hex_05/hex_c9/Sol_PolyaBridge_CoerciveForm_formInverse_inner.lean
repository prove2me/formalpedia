-- Prove2me | solution 1 for PolyaBridge.CoerciveForm.formInverse_inner
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:07:03.438748+00:00
-- url     : https://prove2.me/submissions/dc293bb4-a484-4311-bb65-6a341b7dd56d

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_4c.hex_54.Thm_PolyaBridge_CoerciveForm_solution_form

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
    (hB : IsCoercive B) (f g : H) :
    ⟪formInverse J B hB f, g⟫_ℝ = B (solution J B hB g) (solution J B hB f) := by
  rw [solution_form, formInverse_apply, real_inner_comm]
end PolyaBridge.CoerciveForm

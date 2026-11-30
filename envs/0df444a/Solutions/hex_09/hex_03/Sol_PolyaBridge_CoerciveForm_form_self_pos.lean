-- Prove2me | solution 1 for PolyaBridge.CoerciveForm.form_self_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:29:34.898941+00:00
-- url     : https://prove2.me/submissions/981d08a1-f4a3-461d-9897-0ad674af1745

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral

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
omit [CompleteSpace V]
namespace PolyaBridge.CoerciveForm
theorem _root_.solution (B : V →L[ℝ] V →L[ℝ] ℝ)
    (hB : IsCoercive B) (u : V) (hu : u ≠ 0) : 0 < B u u := by
  obtain ⟨c, hc, hbound⟩ := hB
  exact lt_of_lt_of_le (by positivity : 0 < c * ‖u‖ * ‖u‖) (hbound u)
end PolyaBridge.CoerciveForm

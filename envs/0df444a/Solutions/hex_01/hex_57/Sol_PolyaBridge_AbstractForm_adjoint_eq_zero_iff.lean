-- Prove2me | solution 1 for PolyaBridge.AbstractForm.adjoint_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:29:19.04237+00:00
-- url     : https://prove2.me/submissions/73db5ce9-3b52-4859-b10e-5aec38fd7b2b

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
open PolyaBridge PolyaBridge.AbstractForm
open scoped InnerProductSpace
variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
namespace PolyaBridge.AbstractForm
theorem _root_.solution (J : V →L[ℝ] H) (hJdense : DenseRange J) (f : H) :
    ContinuousLinearMap.adjoint J f = 0 ↔ f = 0 := by
  constructor
  · intro hf
    have hd : Dense (J.range : Set H) := hJdense
    apply hd.eq_zero_of_inner_left (𝕜 := ℝ)
    intro y hy
    obtain ⟨v, rfl⟩ := hy
    change ⟪f, J v⟫_ℝ = 0
    rw [← ContinuousLinearMap.adjoint_inner_left J v f, hf, inner_zero_left]
  · rintro rfl
    exact map_zero _
end PolyaBridge.AbstractForm

-- Prove2me | solution 1 for PolyaBridge.InverseOperator.nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:29:23.146466+00:00
-- url     : https://prove2.me/submissions/2352c01f-0bab-47b4-a049-b4356a0012ec

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_f8.hex_c8.Thm_PolyaBridge_InverseOperator_inverse_apply

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
open PolyaBridge PolyaBridge.InverseOperator
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H]
omit [CompleteSpace H]
namespace PolyaBridge.InverseOperator
theorem _root_.solution (K : H →L[ℝ] H) (hKinj : Function.Injective K)
    (hKpositive : K.IsPositive) (u : (operator K).domain) :
    0 ≤ ⟪operator K u, (u : H)⟫_ℝ := by
  rw [← inverse_apply K hKinj u]
  exact hKpositive.inner_nonneg_right _
end PolyaBridge.InverseOperator

-- Prove2me | solution 1 for PolyaBridge.ComplexInverseOperator.nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:51:10.575041+00:00
-- url     : https://prove2.me/submissions/65299174-a701-4755-afcf-bed32762e080

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_f8.hex_c8.Thm_PolyaBridge_InverseOperator_inverse_apply
public import Theorems.hex_97.hex_f3.Thm_PolyaBridge_ComplexInverseOperator_inverse_apply

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
set_option synthInstance.maxHeartbeats 200000
noncomputable section
noncomputable section
open PolyaBridge PolyaBridge.ComplexInverseOperator
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]
omit [CompleteSpace H]
namespace PolyaBridge.ComplexInverseOperator
theorem _root_.solution (K : H →L[ℂ] H) (hKinj : Function.Injective K)
    (hKpositive : K.IsPositive) (u : (operator K).domain) :
    0 ≤ (⟪operator K u, (u : H)⟫_ℂ).re := by
  rw [← inverse_apply K hKinj u]
  exact hKpositive.re_inner_nonneg_right _
end PolyaBridge.ComplexInverseOperator

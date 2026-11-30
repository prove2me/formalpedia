-- Prove2me | solution 1 for PolyaBridge.InverseOperator.closed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:47:18.910507+00:00
-- url     : https://prove2.me/submissions/ee1ac458-d1fa-43dd-bf94-fc84a1e4f483

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_8c.hex_fc.Thm_PolyaBridge_InverseOperator_selfAdjoint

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
namespace PolyaBridge.InverseOperator
theorem _root_.solution (K : H →L[ℝ] H) (hKinj : Function.Injective K)
    (hKsym : K.IsSymmetric) (hKdense : DenseRange K) : (operator K).IsClosed :=
  (selfAdjoint K hKinj hKsym hKdense).isClosed
end PolyaBridge.InverseOperator

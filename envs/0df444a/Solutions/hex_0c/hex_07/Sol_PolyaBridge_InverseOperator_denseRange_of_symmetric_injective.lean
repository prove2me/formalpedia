-- Prove2me | solution 1 for PolyaBridge.InverseOperator.denseRange_of_symmetric_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:58:23.859064+00:00
-- url     : https://prove2.me/submissions/c33d958c-18b9-46d5-af2a-a3e2a6315049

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
open PolyaBridge PolyaBridge.InverseOperator
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H]
namespace PolyaBridge.InverseOperator
theorem _root_.solution (K : H →L[ℝ] H)
    (hKsym : K.IsSymmetric) (hKinj : Function.Injective K) : DenseRange K := by
  change Dense (K.range : Set H)
  rw [Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff, ContinuousLinearMap.orthogonal_range,
    hKsym.clm_adjoint_eq, LinearMap.ker_eq_bot]
  exact hKinj
end PolyaBridge.InverseOperator

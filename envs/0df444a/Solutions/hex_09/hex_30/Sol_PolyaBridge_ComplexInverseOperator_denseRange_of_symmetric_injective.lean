-- Prove2me | solution 1 for PolyaBridge.ComplexInverseOperator.denseRange_of_symmetric_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:43:07.205228+00:00
-- url     : https://prove2.me/submissions/29bb7cd0-c74d-4d95-8437-cf6f8763ea0f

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
namespace PolyaBridge.ComplexInverseOperator
theorem _root_.solution (K : H →L[ℂ] H)
    (hKsym : K.IsSymmetric) (hKinj : Function.Injective K) : DenseRange K := by
  change Dense (K.range : Set H)
  rw [Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff, ContinuousLinearMap.orthogonal_range,
    hKsym.clm_adjoint_eq, LinearMap.ker_eq_bot]
  exact hKinj
end PolyaBridge.ComplexInverseOperator

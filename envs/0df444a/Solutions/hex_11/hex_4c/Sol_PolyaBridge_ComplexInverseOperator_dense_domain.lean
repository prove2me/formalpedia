-- Prove2me | solution 1 for PolyaBridge.ComplexInverseOperator.dense_domain
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:11:25.071111+00:00
-- url     : https://prove2.me/submissions/291ebb6e-7370-46f1-af28-433e4334ba18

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
omit [CompleteSpace H]
namespace PolyaBridge.ComplexInverseOperator
theorem _root_.solution (K : H →L[ℂ] H) (hKdense : DenseRange K) :
    Dense ((operator K).domain : Set H) := by
  rw [domain]
  exact hKdense
end PolyaBridge.ComplexInverseOperator

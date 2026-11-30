-- Prove2me | solution 1 for PolyaBridge.InverseOperator.dense_domain
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:03:34.972697+00:00
-- url     : https://prove2.me/submissions/b33e24ce-cf9a-41ca-8b10-a1860207217e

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
omit [CompleteSpace H]
namespace PolyaBridge.InverseOperator
theorem _root_.solution (K : H →L[ℝ] H) (hKdense : DenseRange K) :
    Dense ((operator K).domain : Set H) := by
  rw [domain]
  exact hKdense
end PolyaBridge.InverseOperator

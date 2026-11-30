-- Prove2me | solution 1 for PolyaBridge.CoreMinmax.dense_core_families
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:02:54.181195+00:00
-- url     : https://prove2.me/submissions/edb47592-ac62-4e29-9024-edf01e15d473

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
open PolyaBridge PolyaBridge.CoreMinmax
open Set Filter Topology
open scoped InnerProductSpace
variable {V H : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
namespace PolyaBridge.CoreMinmax
theorem _root_.solution (S : Submodule ℝ V) (hS : Dense (S : Set V)) (n : ℕ) :
    Dense (Set.pi (Set.univ : Set (Fin n)) (fun _ => (S : Set V))) :=
  dense_pi Set.univ (fun _ _ => hS)
end PolyaBridge.CoreMinmax

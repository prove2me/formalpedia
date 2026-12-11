-- Prove2me | Definitions.hex_d4.hex_17.Def_DynApproxIdx_Main_NativeTreeNodesDone
-- name    : DynApproxIdx_Main_NativeTreeNodesDone
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T11:07:19.409471+00:00
-- url     : https://prove2.me/theorems/d4172937-3dfd-50a1-a201-15f44826be69
-- title:
--   Nodes of a ready placed tree are placed records
-- statement:
--   In a healthy measured arena, if the root of a level's placed dictionary tree is ready, then every node of the tree is one of the placed records of the arena.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_ab.hex_d6.Def_DynApproxIdx_Main_DualPatchFringes
import Definitions.hex_d2.hex_c0.Def_DynApproxIdx_Main_NativeSignatureReachabilityTransport

namespace DynApproxIdx.Main.NativeTreeNodesDone
open NativeNumericFormation (Pass)
open NativeMeasuredSplice (Arena Healthy rootReady)

/-- In a healthy measured arena, every node of a level's placed dictionary tree whose root is
ready is itself a placed record. -/
def Spec : Prop :=
  ∀ (mode : Pass) (a : Arena) (top : ℕ) (done : Finset ℕ) (s : RangeTree.RAM.NatState) (r : ℕ) (x : OrderedNameTable.Table),
    Healthy mode a top s.mem done → rootReady s.mem done r x → SignatureArena.optionPlaced a.B a.R top s r x →
    ∀ p∈SignatureProvenance.optional s r x,p∈done
end DynApproxIdx.Main.NativeTreeNodesDone



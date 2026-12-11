-- Prove2me | Definitions.hex_95.hex_1b.Def_DynApproxIdx_Main_NativeParseLevelsKeep
-- name    : DynApproxIdx_Main_NativeParseLevelsKeep
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T11:06:32.072099+00:00
-- url     : https://prove2.me/theorems/951b7765-cce6-579a-bb7f-4ccbf19d497c
-- title:
--   A parse layer at one level keeps the other levels of the persistent parse
-- statement:
--   If the measured arenas are separated, the placed records lie above the directory, and a layer repairs the dictionary of one level, then every other level keeps its pass row, its placed dictionary tree at the advanced cursor, its health with the updated placed records of the repaired mode, its root and lookup readiness, and its set of tree nodes.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_f0.hex_2d.Def_DynApproxIdx_Main_NativeParseLevels
import Definitions.hex_ca.hex_cb.Def_DynApproxIdx_Main_NativeLookupReadyFrame
import Definitions.hex_d2.hex_c0.Def_DynApproxIdx_Main_NativeSignatureReachabilityTransport
import Definitions.hex_09.hex_b2.Def_DynApproxIdx_Main_NativeTransportQueryMeasuredHealth

namespace DynApproxIdx.Main.NativeParseLevelsKeep
open FixedScaleController DirectoryParseRepair NativeEditFringes NativeNumericFormation
open RangeTree.RAM NativeMeasuredSplice OrderedNameTable
open DualPatchFringes
open NativeParseLevels (Image arenaAt doneAt)
open MeasuredSpliceCompanion (base)
open Classical

/-- The two measured arenas are separated: every jobs region lies above every companion plane,
and companion planes of different modes are disjoint. -/
def Separated (ops : ℕ → FragmentPass) (arenas : Pass → Arena) (H : ℕ) : Prop :=
  ∀ l<H,∀ l'<H,base (arenaAt ops arenas l').C (arenaAt ops arenas l').limit ≤ (arenaAt ops arenas l).jobs ∧
    (NativeParseInfo.kind (ops l)≠NativeParseInfo.kind (ops l') →
      base (arenaAt ops arenas l).C (arenaAt ops arenas l).limit ≤ (arenaAt ops arenas l').C ∨
      base (arenaAt ops arenas l').C (arenaAt ops arenas l').limit ≤ (arenaAt ops arenas l).C)

/-- One layer at level `j` that repairs the level's dictionary keeps every other level of the
persistent parse: with the cursor advanced to `top+words` and the placed records of level `j`'s
mode replaced by the layer's, each level `l ≠ j` keeps its row, its placed dictionary tree, its
health, root and lookup readiness and its faithful contexts. -/
def Spec : Prop :=
  ∀ (ops : ℕ → FragmentPass) (arenas : Pass → Arena) (D H top U : ℕ) (rows : ℕ → PassRow) (xs : ℕ → Table)
    (dones : Pass → Finset ℕ) (decs : ℕ → ℕ → ParseSymbol) (names : ℕ → ParseSymbol → ℕ) (s d : NatState)
    (j words : ℕ) (x : Table) (done : Finset ℕ),
    Image ops arenas D H top U rows xs dones decs names s → j<H → Separated ops arenas H →
    (∀ mo,highReady (minSource D H) (dones mo)) → top+words ≤ U →
    (∀ l<H,∀ p∈SignatureProvenance.optional s (rowAddress D l) (xs l),minSource D H ≤ p) →
    Output (NativeParseInfo.kind (ops j)) (arenaAt ops arenas j) j H D top words (rows j) x (doneAt ops dones j) done s d →
    let dones':=Function.update dones (NativeParseInfo.kind (ops j)) done
    ∀ l<H,l≠j →
      let a:=arenaAt ops arenas l
      let dn:=doneAt ops dones' l
      rowAt d.mem D l (rows l) ∧ top+words ≤ a.limit ∧
      SignatureArena.optionPlaced a.B a.R (top+words) d (rowAddress D l) (xs l) ∧
      Healthy (NativeParseInfo.kind (ops l)) a (top+words) d.mem dn ∧ rootReady d.mem dn (rowAddress D l) (xs l) ∧
      lookupReady (NativeParseInfo.kind (ops l)) a d.mem (rowAddress D l) (xs l) ∧
      SignatureProvenance.optional d (rowAddress D l) (xs l)=SignatureProvenance.optional s (rowAddress D l) (xs l)
end DynApproxIdx.Main.NativeParseLevelsKeep



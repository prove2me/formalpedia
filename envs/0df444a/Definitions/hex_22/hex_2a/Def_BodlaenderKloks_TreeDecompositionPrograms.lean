-- Prove2me | Definitions.hex_22.hex_2a.Def_BodlaenderKloks_TreeDecompositionPrograms
-- name    : BodlaenderKloks_TreeDecompositionPrograms
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-11-28T15:21:12.998372+00:00
-- url     : https://prove2.me/theorems/222a068f-6393-457e-a552-4ee309f183a5
-- title:
--   Programs for characteristic tables and tree-decomposition reconstruction
-- statement:
--   These term definitions specify the functional programs for characteristic-table updates, introduce and join witnesses, the extraction of a decomposition and the graph-width driver. The named entry points and cost expressions are shared by the execution theorems for these programs.
-- source:
--   https://github.com/yuvalyitz/treewidth-lax/tree/b6743cf02087f552d8f023581f4718e68c42e444/proofs/Lax689794Proofs/Fun

import Definitions.hex_73.hex_3c.Def_BodlaenderKloks_CharacteristicTables
import Definitions.hex_cb.hex_e4.Def_BodlaenderKloks_FunctionalMachine
import Definitions.hex_a6.hex_e1.Def_EdgeSublinearMWIS_Main_NativeSchemeInterfaces
import Definitions.hex_c2.hex_c0.Def_EdgeSublinearMWIS_Main_NativeWordRAM
import Definitions.hex_50.hex_d6.Def_Lax228581_Treewidth
import Definitions.hex_a4.hex_34.Def_Lax689794_GraphWords
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Induction
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Lattice
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Card
import Mathlib.Logic.Relation
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3200000

-- Lax689794Proofs.Fun.E1Seq
section SourceModule51

/-!
# E1 (layer A): the typical-sequence stack algorithm and `domB` as F-functions

Ids `128 …`.  `inR`, `allInR`, `cut`, `push`, `typical`, `domB` (the lattice-path recursion, exponential in the length
exactly as the Lean function).
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

namespace Lax689794Proofs.Fun

namespace E1A

open ToVal Lib1 Lax689794Proofs.Seq

abbrev fInR : ℕ := 128

abbrev fAllInR : ℕ := 129

abbrev fCut : ℕ := 130

abbrev fPush : ℕ := 131

abbrev fTypAux : ℕ := 133

abbrev fTypical : ℕ := 134

abbrev fDomB : ℕ := 135

/-- `a ≤ b` as a term (`1 - (b < a)`); no natural above `1` is produced. -/
abbrev leT (a b : Tm) : Tm := .sub (.lit 1) (.lt b a)

/-- `inR z x y` : `z` lies between `x` and `y` -/
def inRTm : Tm :=
  .ite (.lt (V 1) (V 2))
    (.ite (leT (V 1) (V 0)) (leT (V 0) (V 2)) (.lit 0))
    (.ite (leT (V 2) (V 0)) (leT (V 0) (V 1)) (.lit 0))

/-- `allInR l x y` : every entry of `l` lies between `x` and `y` -/
def allInRTm : Tm :=
  .ite (.isNat (V 0)) (.lit 1)
    (.ite (.call fInR [.fst (V 0), V 1, V 2]) (.call fAllInR [.snd (V 0), V 1, V 2]) (.lit 0))

/-- `Seq.cut t y` -/
def cutTm : Tm :=
  .ite (.isNat (V 0)) (V 0)
    (.ite (.call fAllInR [.snd (V 0), .fst (V 0), V 1])
      (.ite (.isNat (.snd (V 0))) (.ite (.eq (.fst (V 0)) (V 1)) (.lit 0) (.cons (.fst (V 0)) (.lit 0)))
        (.cons (.fst (V 0)) (.lit 0)))
      (.cons (.fst (V 0)) (.call fCut [.snd (V 0), V 1])))

/-- `Seq.push t y` -/
def pushTm : Tm := .call fAppend [.call fCut [V 0, V 1], .cons (V 1) (.lit 0)]

/-- `push` with a (dummy) context, the calling convention of `foldl` -/
def pushCTm : Tm := .call fPush [V 1, V 2]

/-- `typAux acc l = l.foldl push acc` -/
def typAuxTm : Tm :=
  .ite (.isNat (V 1)) (V 0) (.call fTypAux [.call fPush [V 0, .fst (V 1)], .snd (V 1)])

/-- `Seq.typical a` -/
def typicalTm : Tm := .call fTypAux [.lit 0, V 0]

/-- `Seq.domB a b` (lazy `||`, so the cost is that of the Lean recursion) -/
def domBRest : Tm :=
  .ite (.call fDomB [.snd (V 0), V 1]) (.lit 1)
    (.ite (.call fDomB [V 0, .snd (V 1)]) (.lit 1) (.call fDomB [.snd (V 0), .snd (V 1)]))

def domBTm : Tm :=
  .ite (.isNat (V 0)) (.ite (.isNat (V 1)) (.lit 1) (.lit 0))
    (.ite (.isNat (V 1)) (.lit 0)
      (.ite (leT (.fst (V 0)) (.fst (V 1)))
        (.ite (.mul (.isNat (.snd (V 0))) (.isNat (.snd (V 1)))) (.lit 1) domBRest)
        (.lit 0)))

/-- `domB` on a pair (the unary calling convention of `Embeds`) -/
def domBPTm : Tm := .call fDomB [.fst (V 0), .snd (V 0)]

def tbl : ℕ → Option Tm := fun f =>
  match f with
  | 128 => some inRTm | 129 => some allInRTm | 130 => some cutTm | 131 => some pushTm
  | 132 => some pushCTm | 133 => some typAuxTm | 134 => some typicalTm | 135 => some domBTm | 136 => some domBPTm | _ => none

end E1A

end Lax689794Proofs.Fun

end SourceModule51

-- Lax689794Proofs.Fun.E1
section SourceModule55

/-! ### `Lax689794Proofs.Fun.E1Wit` -/

section

/-!
# E1 (layer B): `witnesses` (the witness positions of the typical sequence)

Ids `137 …`: `allInRP`, `wpush`, `witnessesAux`, `sndF`, `witnesses`.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

namespace Lax689794Proofs.Fun

namespace E1B

open ToVal Lib1 Lax689794Proofs.Seq Lax689794Proofs.Chars E1A

abbrev fAllInRP : ℕ := 137

abbrev fWpush : ℕ := 138

abbrev fWitAux : ℕ := 139

abbrev fSndF : ℕ := 140

abbrev fWitnesses : ℕ := 141

/-- `allInRP l x y`: the first components of the pairs of `l` all lie between `x` and `y` -/
def allInRPTm : Tm :=
  .ite (.isNat (V 0)) (.lit 1)
    (.ite (.call fInR [.fst (.fst (V 0)), V 1, V 2]) (.call fAllInRP [.snd (V 0), V 1, V 2]) (.lit 0))

/-- `wpush st y j` -/
def wpushTm : Tm :=
  .ite (.isNat (V 0)) (.cons (.cons (V 1) (V 2)) (.lit 0))
    (.ite (.call fAllInRP [.snd (V 0), .fst (.fst (V 0)), V 1])
      (.ite (.mul (.isNat (.snd (V 0))) (.eq (.fst (.fst (V 0))) (V 1)))
        (.cons (.fst (V 0)) (.lit 0))
        (.cons (.fst (V 0)) (.cons (.cons (V 1) (V 2)) (.lit 0))))
      (.cons (.fst (V 0)) (.call fWpush [.snd (V 0), V 1, V 2])))

/-- `witnessesAux j st l` -/
def witAuxTm : Tm :=
  .ite (.isNat (V 2)) (V 1)
    (.call fWitAux [.add (V 0) (.lit 1), .call fWpush [V 1, .fst (V 2), V 0], .snd (V 2)])

/-- `map snd` step -/
def sndFTm : Tm := .snd (V 1)

/-- `witnesses a` -/
def witnessesTm : Tm :=
  .call fMap [.lit fSndF, .lit 0, .call fWitAux [.lit 0, .lit 0, V 0]]

def tbl : ℕ → Option Tm := fun f =>
  match f with
  | 137 => some allInRPTm | 138 => some wpushTm | 139 => some witAuxTm | 140 => some sndFTm
  | 141 => some witnessesTm | _ => none

end E1B

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E1Lat` -/

section

/-!
# E1 (layer C): the lattice dynamic programme `latticeStates` / `ringTypList`

Ids `142 …`.  The functions are the Lean ones (`dedupKey`, `cellOf`, `rowCells`, `latticeRows`, `latticeStates`,
`ringTypList`); the cost is stated in terms of the bounds `4^(L₁+L₂+1)` (number of states of a cell,
`Size/Lattice.lean`) and `2(L₁+L₂)+1` (length of a state's typical sequence), `L₁, L₂` bounding the entries of `a`, `b`.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

namespace Lax689794Proofs.Fun

namespace E1C

open ToVal Lib1 Lax689794Proofs.Seq Lax689794Proofs.Chars Lax689794Proofs.Chars.CT E1A E1B

abbrev fHasKey : ℕ := 142

abbrev fDedupAux : ℕ := 143

abbrev fDedupKey : ℕ := 144

abbrev fMkState : ℕ := 145

abbrev fCellOf : ℕ := 146

abbrev fRowCells : ℕ := 147

abbrev fLatRows : ℕ := 148

abbrev fLastD : ℕ := 149

abbrev fLatticeStates : ℕ := 150

abbrev fFstF : ℕ := 151

abbrev fRingTypList : ℕ := 152

/-- `hasKey acc s`: some state of `acc` has the key of `s` -/
def hasKeyTm : Tm :=
  .ite (.isNat (V 0)) (.lit 0)
    (.ite (.call fEqV [.fst (.fst (V 0)), .fst (V 1)]) (.lit 1) (.call fHasKey [.snd (V 0), V 1]))

/-- `dedupAux acc l = l.foldl step acc` (the step of `dedupKey`) -/
def dedupAuxTm : Tm :=
  .ite (.isNat (V 1)) (V 0)
    (.call fDedupAux
      [.ite (.call fHasKey [V 0, .fst (V 1)]) (V 0) (.call fAppend [V 0, .cons (.fst (V 1)) (.lit 0)]),
       .snd (V 1)])

/-- `dedupKey l` -/
def dedupKeyTm : Tm := .call fDedupAux [.lit 0, V 0]

/-- `mkState (z,(i,j)) s = (push s.1 z, (i,j) :: s.2)` -/
def mkStateTm : Tm :=
  .cons (.call fPush [.fst (V 1), .fst (V 0)])
    (.cons (.cons (.fst (.snd (V 0))) (.snd (.snd (V 0)))) (.snd (V 1)))

/-- `cellOf i j z up left diag` -/
def cellOfTm : Tm :=
  .call fDedupKey
    [.call fMap [.lit fMkState, .cons (V 2) (.cons (V 0) (V 1)),
      .call fAppend [.call fAppend [V 3, V 4], V 5]]]

/-- `ups.headD []` -/
abbrev headDT (u : Tm) : Tm := .ite (.isNat u) (.lit 0) (.fst u)

/-- `ups.tail` -/
abbrev tailT (u : Tm) : Tm := .ite (.isNat u) (.lit 0) (.snd u)

/-- `rowCells i x bl j ups diag left` -/
def rowCellsTm : Tm :=
  .ite (.isNat (V 2)) (.lit 0)
    (.letE (.call fCellOf [V 0, V 3, .add (V 1) (.fst (V 2)), headDT (V 4), V 6, V 5])
      (.cons (V 0)
        (.call fRowCells [V 1, V 2, .snd (V 3), .add (V 4) (.lit 1), tailT (V 5), headDT (V 5), V 0])))

/-- `latticeRows b i al prev` -/
def latRowsTm : Tm :=
  .ite (.isNat (V 2)) (V 3)
    (.call fLatRows [V 0, .add (V 1) (.lit 1), .snd (V 2),
      .call fRowCells [V 1, .fst (V 2), V 0, .lit 0, V 3,
        .ite (.eq (V 1) (.lit 0)) (.cons (.cons (.lit 0) (.lit 0)) (.lit 0)) (.lit 0), .lit 0]])

/-- `l.getLast?.getD []` -/
def lastDTm : Tm :=
  .ite (.isNat (V 0)) (.lit 0) (.ite (.isNat (.snd (V 0))) (.fst (V 0)) (.call fLastD [.snd (V 0)]))

/-- `latticeStates a b` -/
def latticeStatesTm : Tm :=
  .ite (.isNat (V 0)) (.lit 0)
    (.ite (.isNat (V 1)) (.lit 0) (.call fLastD [.call fLatRows [V 1, .lit 0, V 0, .lit 0]]))

/-- `map fst` step -/
def fstFTm : Tm := .fst (V 1)

/-- `ringTypList a b` -/
def ringTypListTm : Tm := .call fMap [.lit fFstF, .lit 0, .call fLatticeStates [V 0, V 1]]

/-- `ringTypList` on a pair (unary calling convention) -/
def ringTypListPTm : Tm := .call fRingTypList [.fst (V 0), .snd (V 0)]

def tbl : ℕ → Option Tm := fun f =>
  match f with
  | 142 => some hasKeyTm | 143 => some dedupAuxTm | 144 => some dedupKeyTm | 145 => some mkStateTm
  | 146 => some cellOfTm | 147 => some rowCellsTm | 148 => some latRowsTm | 149 => some lastDTm
  | 150 => some latticeStatesTm | 151 => some fstFTm | 152 => some ringTypListTm
  | 153 => some ringTypListPTm | _ => none

/-! ### the size bounds of the cells of the DP (from `Size/Lattice.lean`) -/

end E1C

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E1Path` -/

section

/-!
# E1 (layer D): `findPath`

Ids `154 …`: `subC`, `predDom`, `findPath`, and the pair-argument form `findPathP`.
`findPath sa sb c want` = the first state of `latticeStates sa sb` (in DP order) whose `τ`-sum, minus `c`, is dominated by
`want` (`domB`), returning its lattice path.  Cost: the lattice DP plus (number of states) × (a `domB` run, exponential in
the length of the state's sequence plus `|want|`, exactly as in Lean).
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

namespace Lax689794Proofs.Fun

namespace E1D

open ToVal Lib1 Lax689794Proofs.Seq Lax689794Proofs.Chars Lax689794Proofs.Chars.CT E1A E1B E1C

abbrev fSubC : ℕ := 154

abbrev fPredDom : ℕ := 155

abbrev fFindPath : ℕ := 156

/-- `map (· - c)` step, `c` the context -/
def subCTm : Tm := .sub (V 1) (V 0)

/-- predicate of the `find?`: context `(c, want)` -/
def predDomTm : Tm :=
  .call fDomB [.call fMap [.lit fSubC, .fst (V 0), .fst (V 1)], .snd (V 0)]

/-- `findPath sa sb c want` -/
def findPathTm : Tm :=
  .letE (.call Lib4.fFind [.lit fPredDom, .cons (V 2) (V 3), .call fLatticeStates [V 0, V 1]])
    (.ite (.isNat (V 0)) (V 0) (.cons (.lit 1) (.call Lib2.fReverse [.snd (.snd (V 0))])))

/-- `findPath` on a 4-tuple `(sa, sb, c, want)` -/
def findPathPTm : Tm :=
  .call fFindPath [.fst (V 0), .fst (.snd (V 0)), .fst (.snd (.snd (V 0))), .snd (.snd (.snd (V 0)))]

def tbl : ℕ → Option Tm := fun f =>
  match f with
  | 154 => some subCTm | 155 => some predDomTm | 156 => some findPathTm | 157 => some findPathPTm | _ => none

end E1D

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E1` -/

section

/-!
# E1: the table `e1Tbl` (ids `128 … 157`) and the `Embeds` statements of the sequence layer

`e1Tbl : ℕ → Option Tm` has the functions of layers A–D of `E1Seq / E1Wit / E1Lat / E1Path`;
`e1Δ = Lib.extend e1Tbl = layerΔ Lib.Δ 128 e1Tbl`.  Every `Runs`/`Embeds` theorem of E1 is stated for an arbitrary
extension `Δ'` of the layer table of the file it lives in; `E1.ext : E1D.Δ ⊑ e1Δ` (and hence, by `Ext.trans`, every
layer's table is contained in `e1Δ` and in any larger assembly `layerΔ Lib.Δ 128 (orElseΔ e1Tbl …)`, see
`E1.ext_orElse_left`).

| function | id | file | `Runs` lemma (cost) | unary `Embeds` |
|---|---|---|---|---|
| `Seq.typical` | `fTypical = 134` | `E1Seq` | `typical_runs` `110 (n+1)^3` | `embeds_typical`, `embeds_typical_os` (`osCost 3`) |
| `Seq.cut`, `Seq.push` | `130`, `131` (`132`: `foldl` convention) | `E1Seq` | `cut_runs` `60 (n+1)^2`, `push_runs` `80 (n+1)^2` | — |
| `Seq.domB` | `fDomB = 135` (`fDomBP = 136`, pair) | `E1Seq` | `domB_runs` `60·3^(|a|+|b|)` (exponential, as the Lean recursion) | `embeds_domB` |
| `Chars.witnesses` (`wpush`, `witnessesAux`) | `fWitnesses = 141` (`138`, `139`) | `E1Wit` | `witnesses_runs` `150 (n+1)^3` | `embeds_witnesses`, `_os` |
| `Chars.dedupKey`, `cellOf`, `rowCells`, `latticeRows` | `144, 146, 147, 148` | `E1Lat` | `dedupKey_runs`, `cellOf_runs`, `rowCells_runs`, `latRows_runs` | — |
| `Chars.latticeStates` | `fLatticeStates = 150` | `E1Lat` | `latticeStates_runs` | — |
| `CT.ringTypList` | `fRingTypList = 152` (`fRingTypListP = 153`, pair) | `E1Lat` | `ringTypList_runs` `6000 (|a|+1)(|b|+1)(4^(L₁+L₂+1)+1)^2 (2(L₁+L₂)+3)^2`, entries `≤ L₁, L₂` | `embeds_ringTypList` (`ringCost`, `L = maxOf`) |
| `Chars.findPath` | `fFindPath = 156` (`fFindPathP = 157`, 4-tuple) | `E1Path` | `findPath_runs` (lattice DP + `4^(L+1)` many `domB`s) | `embeds_findPath` (`findPathCost`) |
-/

namespace Lax689794Proofs.Fun

namespace E1

/-- The functions of E1: ids `128 … 157`. -/
def e1Tbl : ℕ → Option Tm := fun f =>
  if 154 ≤ f then E1D.tbl f else if 142 ≤ f then E1C.tbl f else if 137 ≤ f then E1B.tbl f else E1A.tbl f

/-- The library extended by the E1 functions. -/
def e1Δ : ℕ → Option Tm := Lib.extend e1Tbl

/-! ### the statements for the assembled table `e1Δ` (use `Embeds.ext` to pass to a larger table) -/

end E1

end Lax689794Proofs.Fun

end

end SourceModule55

-- Lax689794Proofs.Fun.E2
section SourceModule68

/-! ### `Lax689794Proofs.Fun.E2Defs` -/

section

/-!
# E2: the table `e2Tbl` (ids `160 … 255`) — `norm`, `forgetC`, `joinC`, `domCB` as F-functions

Ids:

| id | function | arguments |
|---|---|---|
| 160 `fVerts` | `CT.verts` | `[c]` |
| 161 `fVertsL` | `CT.vertsL` | `[ks]` |
| 162 `fKeyLe` | `decide (key S a ≤ key S b)` | `[S, a, b]` |
| 163 `fSortKids` | `CT.sortKids` | `[S, ks]` |
| 164 `fKeep` | `CT.keep` | `[S, k]` |
| 165 `fNormNode` | `CT.normF`-shaped `normNode` on the *filtered/normalised* kids | `[S, y, ks]` |
| 166 `fNorm` | `CT.norm` | `[c]` |
| 167 `fNormC` | `norm` with a dummy context (calling convention of `map`) | `[ctx, c]` |
| 168 `fRelE` | `CT.relabel (·.erase x)` (also usable as a `map` callee) | `[x, c]` |
| 169 `fForgetC` | `CT.forgetC` | `[x, c]` |
| 170 `fSubC` | `e - c` (`map` callee) | `[c, e]` |
| 171 `fSubMap` | `d.map (· - c)` (`map` callee) | `[c, d]` |
| 172 `fLeK` | `decide (e ≤ kmax)` | `[kmax, e]` |
| 173 `fAllLe` | `d.all (· ≤ kmax)` | `[kmax, d]` |
| 174 `fJoinYs` | the list `ys` of `joinC` | `[S, kmax, y, y']` |
| 175 `fMkNode` | `node S d kk` (`map` callee, context `(S, kk)`) | `[(S, kk), d]` |
| 176 `fMapKK` | `ys.map (node S · kk)` (`flatMap` callee, context `(S, ys)`) | `[(S, ys), kk]` |
| 177 `fJoinC` | `CT.joinC` | `[kmax, a, b]` |
| 178 `fJoinKids` | `CT.joinKids` | `[kmax, ks, ks']` |
| 179 `fConsTo` | `c :: l` | `[c, l]` |
| 180 `fConsAll` | `rest.map (c :: ·)` (`flatMap` callee, context `rest`) | `[rest, c]` |
| 181 `fDomC` | `CT.domCB` | `[a, b]` |
| 182 `fDomCL` | `CT.domCBL` | `[ks, ks']` |

The function `ringTypList` (E1) is called through an id `rid` that the assembler chooses (`e2Tbl rid`).
-/

namespace Lax689794Proofs.Fun

namespace E2

open Lib1

abbrev fVerts : ℕ := 160

abbrev fVertsL : ℕ := 161

abbrev fKeyLe : ℕ := 162

abbrev fSortKids : ℕ := 163

abbrev fKeep : ℕ := 164

abbrev fNormNode : ℕ := 165

abbrev fNorm : ℕ := 166

abbrev fNormC : ℕ := 167

abbrev fRelE : ℕ := 168

abbrev fForgetC : ℕ := 169

abbrev fSubC : ℕ := 170

abbrev fSubMap : ℕ := 171

abbrev fLeK : ℕ := 172

abbrev fAllLe : ℕ := 173

abbrev fJoinYs : ℕ := 174

abbrev fMkNode : ℕ := 175

abbrev fMapKK : ℕ := 176

abbrev fJoinC : ℕ := 177

abbrev fJoinKids : ℕ := 178

abbrev fConsTo : ℕ := 179

abbrev fConsAll : ℕ := 180

abbrev fDomC : ℕ := 181

abbrev fDomCL : ℕ := 182

/-- `a ≤ b` as a term (`1 - (b < a)`). -/
abbrev leT (a b : Tm) : Tm := .sub (.lit 1) (.lt b a)

abbrev cS (t : Tm) : Tm := .fst t

abbrev cY (t : Tm) : Tm := .fst (.snd t)

abbrev cK (t : Tm) : Tm := .snd (.snd t)

def vertsTm : Tm := .call Lib3.fUnionS [cS (V 0), .call fVertsL [cK (V 0)]]

def vertsLTm : Tm :=
  .ite (.isNat (V 0)) (.lit 0) (.call Lib3.fUnionS [.call fVerts [.fst (V 0)], .call fVertsL [.snd (V 0)]])

def keyLeTm : Tm :=
  .letE (.call Lib3.fDiffS [.call fVerts [V 1], V 0])
    (.letE (.call Lib3.fDiffS [.call fVerts [V 3], V 1])
      (.ite (.isNat (V 0)) (.lit 1) (.ite (.isNat (V 1)) (.lit 0) (leT (.fst (V 1)) (.fst (V 0))))))

def sortKidsTm : Tm := .call Lib2.fISort [.lit fKeyLe, V 0, V 1]

def keepTm : Tm :=
  .sub (.lit 1) (.mul (.isNat (cK (V 1))) (.call Lib3.fSubsetS [cS (V 1), V 0]))

def normNodeTm : Tm :=
  .letE (.call fFilter [.lit fKeep, V 0, V 2])
    (.ite (.isNat (V 0))
      (.cons (V 1) (.cons (.call fTake [.lit 1, V 2]) (.lit 0)))
      (.ite (.isNat (.snd (V 0)))
        (.ite (.call fEqV [cS (.fst (V 0)), V 1])
          (.cons (V 1) (.cons (.call E1A.fTypical [.call fAppend [V 2, cY (.fst (V 0))]]) (cK (.fst (V 0)))))
          (.cons (V 1) (.cons (V 2) (.cons (.fst (V 0)) (.lit 0)))))
        (.cons (V 1) (.cons (V 2) (.call fSortKids [V 1, V 0])))))

def normTm : Tm :=
  .call fNormNode [cS (V 0), cY (V 0), .call fMap [.lit fNormC, .lit 0, cK (V 0)]]

def normCTm : Tm := .call fNorm [V 1]

def relETm : Tm :=
  .cons (.call Lib3.fEraseS [V 0, cS (V 1)]) (.cons (cY (V 1)) (.call fMap [.lit fRelE, V 0, cK (V 1)]))

def forgetCTm : Tm := .call fNorm [.call fRelE [V 0, V 1]]

def subCTm : Tm := .sub (V 1) (V 0)

def subMapTm : Tm := .call fMap [.lit fSubC, V 0, V 1]

def leKTm : Tm := leT (V 1) (V 0)

def allLeTm : Tm := .call fAll [.lit fLeK, V 0, V 1]

/-- `ys` of `joinC`, given the id `rid` of `ringTypList`. -/
def joinYsTm (rid : ℕ) : Tm :=
  .call fFilter [.lit fAllLe, V 1,
    .call Lib2.fDedup [.call fMap [.lit fSubMap, .call fLength [V 0], .call rid [V 2, V 3]]]]

def mkNodeTm : Tm := .cons (.fst (V 0)) (.cons (V 1) (.snd (V 0)))

def mapKKTm : Tm := .call fMap [.lit fMkNode, .cons (.fst (V 0)) (V 1), .snd (V 0)]

def joinCTm : Tm :=
  .ite (.call fEqV [cS (V 1), cS (V 2)])
    (.ite (.eq (.call fLength [cK (V 1)]) (.call fLength [cK (V 2)]))
      (.letE (.call fJoinYs [cS (V 1), V 0, cY (V 1), cY (V 2)])
        (.letE (.call fJoinKids [V 1, cK (V 2), cK (V 3)])
          (.call fFlatMap [.lit fMapKK, .cons (.fst (V 3)) (V 1), V 0])))
      (.lit 0))
    (.lit 0)

def consToTm : Tm := .cons (V 0) (V 1)

def consAllTm : Tm := .call fMap [.lit fConsTo, V 1, V 0]

def joinKidsTm : Tm :=
  .ite (.isNat (V 1))
    (.ite (.isNat (V 2)) (.cons (.lit 0) (.lit 0)) (.lit 0))
    (.ite (.isNat (V 2)) (.lit 0)
      (.letE (.call fJoinKids [V 0, .snd (V 1), .snd (V 2)])
        (.call fFlatMap [.lit fConsAll, V 0, .call fJoinC [V 1, .fst (V 2), .fst (V 3)]])))

def domCTm : Tm :=
  .ite (.call fEqV [cS (V 0), cS (V 1)])
    (.ite (.call E1A.fDomB [cY (V 0), cY (V 1)]) (.call fDomCL [cK (V 0), cK (V 1)]) (.lit 0))
    (.lit 0)

def domCLTm : Tm :=
  .ite (.isNat (V 0)) (.ite (.isNat (V 1)) (.lit 1) (.lit 0))
    (.ite (.isNat (V 1)) (.lit 0)
      (.ite (.call fDomC [.fst (V 0), .fst (V 1)]) (.call fDomCL [.snd (V 0), .snd (V 1)]) (.lit 0)))

/-- the table of E2 (ids `160 … 182`); `rid` is the id of `ringTypList` in the assembled table. -/
def e2Tbl (rid : ℕ) : ℕ → Option Tm := fun f =>
  match f with
  | 160 => some vertsTm | 161 => some vertsLTm | 162 => some keyLeTm | 163 => some sortKidsTm
  | 164 => some keepTm | 165 => some normNodeTm | 166 => some normTm | 167 => some normCTm
  | 168 => some relETm | 169 => some forgetCTm | 170 => some subCTm | 171 => some subMapTm
  | 172 => some leKTm | 173 => some allLeTm | 174 => some (joinYsTm rid) | 175 => some mkNodeTm
  | 176 => some mapKKTm | 177 => some joinCTm | 178 => some joinKidsTm | 179 => some consToTm
  | 180 => some consAllTm | 181 => some domCTm | 182 => some domCLTm
  | _ => none

/-- the E2 layer on top of the library -/
def e2Δ (rid : ℕ) : ℕ → Option Tm := layerΔ Lib.Δ 128 (e2Tbl rid)

end E2

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E2Base` -/

/-!
# arithmetic of tree recursions, size lemmas, `verts`, `keyLe`, `sortKids`

* `wt c = 2·count c - 1`; `tree_step` : the potential argument that turns a per-node cost `C·(m+1)·s^e`
  (`m` = number of kids) into the whole-tree bound `C·wt c·s^e ≤ 2C·count·s^e`;
* `card_verts_le : |verts c| ≤ sz c`, `sz_relE_le`, `sz_norm_le`;
* `verts_runs`, `keyLe_runs`, `sortKids_runs`.
-/

/-! ## potentials -/

/-! ## sizes -/

/-! ## `Ext` plumbing -/

/-! ## `verts` -/

/-! ## `keyLe`, `sortKids` -/

/-! ### `Lax689794Proofs.Fun.E2Sz` -/

/-!
# sizes never grow under `norm`, `relabel (erase ·)`, `filter`, `sort`, `typical`

`sz_norm_le : sz (norm c) ≤ sz c` and the same for `forgetC`.  These make the cost of `norm` and `forgetC` bounds in terms of
the *input* size only.
-/

/-! ### `Lax689794Proofs.Fun.E2Norm` -/

/-!
# `keep`, `normNode`, `norm` as F-functions

* `keep_runs`, `normNode_runs` (cost `3000 (m+1) (s+1)^4`, `m` = number of kids);
* `norm_runs_aux` : `Runs fNorm [toVal c] (toVal (norm c)) (3100 · wt c · (sz c + 1)^4)`, `wt c = 2 count c - 1`
  (the per-node local cost is charged through the potential `tree_step` of `E2Base`);
* `norm_runs` : cost `6200 (s + 1)^5` for `sz c ≤ s`, hypothesis `14000 (s+1)^5 < B`.
-/

/-! ### `Lax689794Proofs.Fun.E2Forget` -/

/-!
# `forgetC` as an F-function

`relE x c = relabel (·.erase x) c` (id 168, also the `map` callee of its own recursion) and `forgetC x c = norm (relE x c)`.
Cost `≤ 7000 (s + 1)^5` for `sz c ≤ s`.
-/

/-! ### `Lax689794Proofs.Fun.E2Join1` -/

/-!
# `joinC`, part 1 — Lean-level facts and the helpers (`subMap`, `allLe`, `joinYs`, `mapKK`, `consAll`)

Notation: `xb nb k = cbound nb k 1 = 2^(4(nb+k+2))` (so `cbound nb k m = (xb nb k)^m`);  `4^(2k+1) ≤ xb`, `k+1 ≤ xb`, `256 ≤ xb`.
-/

/-! ## Lean-level facts -/

/-! ## `Runs` helpers -/

/-! ### `Lax689794Proofs.Fun.E2Join2` -/

/-!
# `joinC` and `joinKids` as F-functions

Cost of `joinC kmax a b` for `Good B0 a`, `Good B0 b`, entries `≤ kmax`, `sz ≤ s`:

    Hb X R0 s a = 8000 (s+1) (X^3)^(count a) + count a · R0,     X = cbound |B0| kmax 1 = 2^(4(|B0|+kmax+2)),

where `R0` bounds the cost of one call of `ringTypList` on entries `≤ kmax` and length `≤ 2 kmax + 1`.
-/

/-! ### `Lax689794Proofs.Fun.E2Dom` -/

/-!
# `domCB` as an F-function (used by `realIntro` / `realJoin`)

`domCB a b` (`DomC`-decision).  Cost `C · wt a` with `C = 60·3^(2L) + 60 s + 300` when every run sequence of `a`, `b` has length `≤ L`
(`CT.RB s L`) and `sz ≤ s`; the exponential factor is `E1A.domB`'s (`60·3^(|y|+|y'|)`, as the Lean recursion).
-/

/-! ### `Lax689794Proofs.Fun.E2` -/

/-!
# E2: the assembled interface — table `e2Tbl` (ids 160…182), concrete cost bounds with the E1 functions

`e2Tbl rid` (E2Defs) has the E2 functions; `rid` is the id of `ringTypList` in the assembled table.  With E1's table
(`E1.e1Tbl`, ids `128 … 157`, `ringTypList` at `E1C.fRingTypList = 152`) the combined table is `e12Tbl`.

**How the assembler uses this.**  Every theorem below is stated for an arbitrary table `Δ'` with `hΔ : e2Δ 152 ⊑ Δ'` and
`hE1 : E1.e1Δ ⊑ Δ'` (for the assembly `layerΔ Lib.Δ 128 (orElseΔ e1Tbl (orElseΔ (e2Tbl 152) e3Tbl))`, obtain both by
`Ext.layer_mono (Ext.orElse_left …)` / `Ext.layer_mono (Ext.orElse_right (disj) …)`; `e2Tbl_disj_e1` is the disjointness fact).
The ids are `E2.fNorm = 166`, `E2.fForgetC = 169`, `E2.fJoinC = 177`, `E2.fJoinKids = 178`, `E2.fDomC = 181`, `E2.fKeyLe`, `E2.fSortKids`, `E2.fVerts`.

| Lean function | id | arguments | theorem | cost |
|---|---|---|---|---|
| `CT.norm` | `fNorm` | `[c]` | `norm_runs_e12` | `6200 (s+1)^5`, `sz c ≤ s` |
| `CT.forgetC` | `fForgetC` | `[x, c]` | `forgetC_runs_e12` | `7000 (s+1)^5` |
| `CT.joinC` | `fJoinC` | `[kmax, a, b]` | `joinC_runs_e12` | `14000 (s+1) 2^(48 (|B|+kmax+2)^3)` for `Wf B kmax a, b`, `sz ≤ s` |
| `CT.domCB` | `fDomC` | `[a, b]` | `domC_runs_e12` | `(30 s + 60·3^(2L) + 100)·2 count a`, run sequences `≤ L` |
-/

/-! ## the interface with `ringTypList` -/

/-! ## the pure-arithmetic bound on the `ringTypList` contribution -/

/-! ## the concrete statements -/

/-! ### the `Fits` forms: the hypothesis on `B` is `(cost + 2)^2 < B` (what `Fits B v cost` provides) -/

end SourceModule68

-- Lax689794Proofs.Fun.E3
section SourceModule69

/-! ### `Lax689794Proofs.Fun.E3DefsA` -/

section

/-!
# E3 (layer A): helpers, `winPlans`, `kidChoices` — the terms (ids `256 …`)

| id | function | arguments |
|---|---|---|
| 256 `fPlus1` | `plus1 y` | `[y]` |
| 257 `fRangeP` | `List.range' lo n` | `[lo, n]` |
| 258 `fEnds1` | the first-type end plans of `winPlans` (`map` callee) | `[(v,lo,t), f]` |
| 259 `fEnds2` | the second-type end plans | `[(v,lo,t), f]` |
| 260 `fFstF` | `x.1` (`map` callee) | `[_, x]` |
| 261 `fSndFstF` | `x.2.1` | `[_, x]` |
| 262 `fUnionStep` | `acc ∪ x.2.2` (`foldl` callee) | `[_, acc, x]` |
| 263 `fWhole` | the whole-plans of `winPlans` (`map` callee) | `[(v,lo,t), combo]` |
| 264 `fWinPlans` | `CT.winPlans` | `[v, lo, t]` |
| 265 `fSomeF` | `(some p.1, p.2.1, p.2.2)` | `[_, p]` |
| 266 `fConsF` | `o :: x` (`map` callee, context `o`) | `[o, x]` |
| 267 `fKcLam` | `(kidChoices v ks).map (o :: ·)` (`flatMap` callee, context = that list) | `[kc, o]` |
| 268 `fKidChoices` | `CT.kidChoices` | `[v, ks]` |
-/

namespace Lax689794Proofs.Fun

namespace E3A

open Lib1

abbrev fPlus1 : ℕ := 256

abbrev fRangeP : ℕ := 257

abbrev fEnds1 : ℕ := 258

abbrev fEnds2 : ℕ := 259

abbrev fFstF : ℕ := 260

abbrev fSndFstF : ℕ := 261

abbrev fUnionStep : ℕ := 262

abbrev fWhole : ℕ := 263

abbrev fWinPlans : ℕ := 264

abbrev fSomeF : ℕ := 265

abbrev fConsF : ℕ := 266

abbrev fKcLam : ℕ := 267

abbrev fKidChoices : ℕ := 268

/-- `plus1 y = y.map (· + 1)` -/
def plus1Tm : Tm :=
  .ite (.isNat (V 0)) (V 0) (.cons (.add (.fst (V 0)) (.lit 1)) (.call fPlus1 [.snd (V 0)]))

/-- `List.range' lo n` -/
def rangePTm : Tm :=
  .ite (.eq (V 1) (.lit 0)) (.lit 0)
    (.cons (V 0) (.call fRangeP [.add (V 0) (.lit 1), .sub (V 1) (.lit 1)]))

abbrev cxV (c : Tm) : Tm := .fst c

abbrev cxLo (c : Tm) : Tm := .fst (.snd c)

abbrev cxT (c : Tm) : Tm := .snd (.snd c)

abbrev cS (t : Tm) : Tm := .fst t

abbrev cY (t : Tm) : Tm := .fst (.snd t)

abbrev cK (t : Tm) : Tm := .snd (.snd t)

/-- `f ↦ (endAt (t1 f), node (insert v S) (plus1 ((y.take (f+1)).drop lo)) [node S (y.drop f) ks], S)` -/
def ends1Tm : Tm :=
  .cons (.cons (.lit 1) (.cons (.lit 1) (V 1)))
    (.cons
      (.cons (.call Lib3.fInsertS [cxV (V 0), cS (cxT (V 0))])
        (.cons (.call fPlus1 [.call fDrop [cxLo (V 0), .call fTake [.add (V 1) (.lit 1), cY (cxT (V 0))]]])
          (.cons (.cons (cS (cxT (V 0))) (.cons (.call fDrop [V 1, cY (cxT (V 0))]) (cK (cxT (V 0))))) (.lit 0))))
      (cS (cxT (V 0))))

/-- the second-type variant (`y.drop (f+1)`, cut `t2 f`) -/
def ends2Tm : Tm :=
  .cons (.cons (.lit 1) (.cons (.lit 2) (V 1)))
    (.cons
      (.cons (.call Lib3.fInsertS [cxV (V 0), cS (cxT (V 0))])
        (.cons (.call fPlus1 [.call fDrop [cxLo (V 0), .call fTake [.add (V 1) (.lit 1), cY (cxT (V 0))]]])
          (.cons (.cons (cS (cxT (V 0))) (.cons (.call fDrop [.add (V 1) (.lit 1), cY (cxT (V 0))]) (cK (cxT (V 0)))))
            (.lit 0))))
      (cS (cxT (V 0))))

def fstFTm : Tm := .fst (V 1)

def sndFstFTm : Tm := .fst (.snd (V 1))

def unionStepTm : Tm := .call Lib3.fUnionS [V 1, .snd (.snd (V 2))]

/-- `combo ↦ (whole (combo.map (·.1)), node (insert v S) (plus1 (y.drop lo)) (combo.map (·.2.1)), combo.foldl (· ∪ ·.2.2) S)` -/
def wholeTm : Tm :=
  .cons (.cons (.lit 2) (.call fMap [.lit fFstF, .lit 0, V 1]))
    (.cons
      (.cons (.call Lib3.fInsertS [cxV (V 0), cS (cxT (V 0))])
        (.cons (.call fPlus1 [.call fDrop [cxLo (V 0), cY (cxT (V 0))]])
          (.call fMap [.lit fSndFstF, .lit 0, V 1])))
      (.call fFoldl [.lit fUnionStep, .lit 0, cS (cxT (V 0)), V 1]))

/-- `winPlans v lo t` -/
def winPlansTm : Tm :=
  .letE (.cons (V 0) (.cons (V 1) (V 2)))
    (.call fAppend
      [.call fAppend
        [.call fMap [.lit fEnds1, V 0, .call fRangeP [V 2, .sub (.call fLength [cY (V 3)]) (V 2)]],
         .call fMap [.lit fEnds2, V 0,
           .call fRangeP [V 2, .sub (.sub (.call fLength [cY (V 3)]) (.lit 1)) (V 2)]]],
       .call fMap [.lit fWhole, V 0, .call fKidChoices [V 1, cK (V 3)]]])

def someFTm : Tm :=
  .cons (.cons (.lit 1) (.fst (V 1))) (.cons (.fst (.snd (V 1))) (.snd (.snd (V 1))))

def consFTm : Tm := .cons (V 0) (V 1)

def kcLamTm : Tm := .call fMap [.lit fConsF, V 1, V 0]

/-- `kidChoices v ks` -/
def kidChoicesTm : Tm :=
  .ite (.isNat (V 1)) (.cons (.lit 0) (.lit 0))
    (.letE (.call fWinPlans [V 0, .lit 0, .fst (V 1)])
      (.letE (.cons (.cons (.lit 0) (.cons (.fst (V 2)) (.lit 0))) (.call fMap [.lit fSomeF, .lit 0, V 0]))
        (.letE (.call fKidChoices [V 2, .snd (V 3)])
          (.call fFlatMap [.lit fKcLam, V 0, V 1]))))

def tbl : ℕ → Option Tm := fun f =>
  match f with
  | 256 => some plus1Tm | 257 => some rangePTm | 258 => some ends1Tm | 259 => some ends2Tm
  | 260 => some fstFTm | 261 => some sndFstFTm | 262 => some unionStepTm | 263 => some wholeTm
  | 264 => some winPlansTm | 265 => some someFTm | 266 => some consFTm | 267 => some kcLamTm
  | 268 => some kidChoicesTm | _ => none

/-- layer A of the E3 table -/
def Δ : ℕ → Option Tm := layerΔ Lib.Δ 128 tbl

end E3A

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E3DefsB` -/

section

/-!
# E3 (layer B): `wtopPlans`, `allChains`, `attachPlans` — the terms (ids `288 …`)

| id | function | arguments |
|---|---|---|
| 288 `fTopDirect` | `(top none p.1, p.2.1, p.2.2)` (`map` callee) | `[_, p]` |
| 289 `fPre1In` | first-type pre-cut result (`map` callee, context `(f, v, t)`) | `[(f,v,t), p]` |
| 290 `fPre1` | `f ↦ (winPlans v f t).map …` (`flatMap` callee, context `(v, t)`) | `[(v,t), f]` |
| 291 `fPre2In` | second-type pre-cut result | `[(f,v,t), p]` |
| 292 `fPre2` | `f ↦ (winPlans v (f+1) t).map …` | `[(v,t), f]` |
| 293 `fWtopPlans` | `CT.wtopPlans` | `[v, t]` |
| 294 `fCandFn` | `c ↦ N ∪ c.toFinset` (context `N`) | `[N, c]` |
| 295 `fChainCands` | `CT.chainCands` | `[S, N]` |
| 296 `fPairCh` | `M ↦ (chain, M)` (context `chain`) | `[chain, M]` |
| 297 `fSubOf` | `X ↦ decide (X ⊆ bound)` (context `bound`) | `[bound, X]` |
| 298 `fSel` | `X ↦ X ⊆ bound && (chain.isEmpty || X ⊂ bound)` (context `(bound, chain)`) | `[(bound,chain), X]` |
| 299 `fGoStep` | `X ↦ chainsGo cands fuel X (chain ++ [X])` (context `(cands, fuel, chain)`) | `[ctx, X]` |
| 300 `fChainsGo` | `CT.chainsGo` | `[cands, fuel, bound, chain]` |
| 301 `fAllChains` | `CT.allChains` | `[S, N]` |
| 302 `fPathStep` | `node X [X.card] [acc]` (`foldr` callee) | `[_, X, acc]` |
| 303 `fPathSubtree` | `CT.pathSubtree` | `[v, chain, M]` |
| 304 `fAttIn1` | first-type cut result of `attachPlans` (context `(br, cm, t)`) | `[ctx, f]` |
| 305 `fAttIn2` | second-type cut result | `[ctx, f]` |
| 306 `fAtt` | `cm ↦ …` (`flatMap` callee, context `(v, t)`) | `[(v,t), cm]` |
| 307 `fAttachPlans` | `CT.attachPlans` | `[v, N, t]` |
-/

namespace Lax689794Proofs.Fun

namespace E3B

open Lib1

abbrev fTopDirect : ℕ := 288

abbrev fPre1In : ℕ := 289

abbrev fPre1 : ℕ := 290

abbrev fPre2In : ℕ := 291

abbrev fPre2 : ℕ := 292

abbrev fWtopPlans : ℕ := 293

abbrev fCandFn : ℕ := 294

abbrev fChainCands : ℕ := 295

abbrev fPairCh : ℕ := 296

abbrev fSubOf : ℕ := 297

abbrev fSel : ℕ := 298

abbrev fGoStep : ℕ := 299

abbrev fChainsGo : ℕ := 300

abbrev fAllChains : ℕ := 301

abbrev fPathStep : ℕ := 302

abbrev fPathSubtree : ℕ := 303

abbrev fAttIn1 : ℕ := 304

abbrev fAttIn2 : ℕ := 305

abbrev fAtt : ℕ := 306

abbrev fAttachPlans : ℕ := 307

open E3A in
/-- `p ↦ (Plan.top none p.1, p.2.1, p.2.2)` -/
def topDirectTm : Tm :=
  .cons (.cons (.lit 2) (.cons (.lit 0) (.fst (V 1)))) (.cons (.fst (.snd (V 1))) (.snd (.snd (V 1))))

open E3A in
/-- `(top (some (t1 f)) p.1, node S (y.take (f+1)) [p.2.1], p.2.2)` -/
def pre1InTm : Tm :=
  .cons (.cons (.lit 2) (.cons (.cons (.lit 1) (.cons (.lit 1) (.fst (V 0)))) (.fst (V 1))))
    (.cons
      (.cons (cS (cxT (V 0)))
        (.cons (.call fTake [.add (.fst (V 0)) (.lit 1), cY (cxT (V 0))]) (.cons (.fst (.snd (V 1))) (.lit 0))))
      (.snd (.snd (V 1))))

open E3A in
def pre2InTm : Tm :=
  .cons (.cons (.lit 2) (.cons (.cons (.lit 1) (.cons (.lit 2) (.fst (V 0)))) (.fst (V 1))))
    (.cons
      (.cons (cS (cxT (V 0)))
        (.cons (.call fTake [.add (.fst (V 0)) (.lit 1), cY (cxT (V 0))]) (.cons (.fst (.snd (V 1))) (.lit 0))))
      (.snd (.snd (V 1))))

/-- `f ↦ (winPlans v f t).map …` with context `(v, t)` -/
def pre1Tm : Tm :=
  .call fMap [.lit fPre1In, .cons (V 1) (V 0), .call E3A.fWinPlans [.fst (V 0), V 1, .snd (V 0)]]

def pre2Tm : Tm :=
  .call fMap [.lit fPre2In, .cons (V 1) (V 0), .call E3A.fWinPlans [.fst (V 0), .add (V 1) (.lit 1), .snd (V 0)]]

open E3A in
/-- `wtopPlans v t` -/
def wtopPlansTm : Tm :=
  .letE (.cons (V 0) (V 1))
    (.call fAppend
      [.call fAppend
        [.call fMap [.lit fTopDirect, .lit 0, .call fWinPlans [V 1, .lit 0, V 2]],
         .call fFlatMap [.lit fPre1, V 0, .call fRange [.call fLength [cY (V 2)]]]],
       .call fFlatMap [.lit fPre2, V 0, .call fRange [.sub (.call fLength [cY (V 2)]) (.lit 1)]]])

/-- `c ↦ N ∪ c.toFinset` -/
def candFnTm : Tm := .call Lib3.fUnionS [V 0, .call Lib4.fToFinset [V 1]]

/-- `chainCands S N` -/
def chainCandsTm : Tm :=
  .call fMap [.lit fCandFn, V 1, .call Lib4.fSublists [.call Lib3.fDiffS [V 0, V 1]]]

def pairChTm : Tm := .cons (V 0) (V 1)

def subOfTm : Tm := .call Lib3.fSubsetS [V 1, V 0]

/-- `X ⊆ bound && (chain.isEmpty || X ⊂ bound)` with context `(bound, chain)` -/
def selTm : Tm :=
  .ite (.call Lib3.fSubsetS [V 1, .fst (V 0)])
    (.ite (.isNat (.snd (V 0))) (.lit 1) (.sub (.lit 1) (.call Lib3.fSubsetS [.fst (V 0), V 1])))
    (.lit 0)

/-- `X ↦ chainsGo cands fuel X (chain ++ [X])` with context `(cands, fuel, chain)` -/
def goStepTm : Tm :=
  .call fChainsGo [.fst (V 0), .fst (.snd (V 0)), V 1, .call fAppend [.snd (.snd (V 0)), .cons (V 1) (.lit 0)]]

/-- `chainsGo cands fuel bound chain` -/
def chainsGoTm : Tm :=
  .letE (.call fMap [.lit fPairCh, V 3, .call fFilter [.lit fSubOf, V 2, V 0]])
    (.ite (.eq (V 2) (.lit 0)) (V 0)
      (.call fAppend
        [V 0,
         .call fFlatMap [.lit fGoStep, .cons (V 1) (.cons (.sub (V 2) (.lit 1)) (V 4)),
           .call fFilter [.lit fSel, .cons (V 3) (V 4), V 1]]]))

/-- `allChains S N` -/
def allChainsTm : Tm :=
  .letE (.call fChainCands [V 0, V 1])
    (.call fChainsGo [V 0, .add (.call fLength [V 1]) (.lit 1), V 1, .lit 0])

def pathStepTm : Tm :=
  .cons (V 1) (.cons (.cons (.call fLength [V 1]) (.lit 0)) (.cons (V 2) (.lit 0)))

/-- `pathSubtree v chain M` -/
def pathSubtreeTm : Tm :=
  .call Lib2.fFoldr
    [.lit fPathStep, .lit 0,
     .cons (.call Lib3.fInsertS [V 0, V 2]) (.cons (.cons (.add (.call fLength [V 2]) (.lit 1)) (.lit 0)) (.lit 0)),
     V 1]

open E3A in
/-- `(att (some (t1 f)) cm.1 cm.2, node S (y.take (f+1)) [br, node S (y.drop f) ks])` -/
def attIn1Tm : Tm :=
  .cons
    (.cons (.lit 1) (.cons (.cons (.lit 1) (.cons (.lit 1) (V 1)))
      (.cons (.fst (.fst (.snd (V 0)))) (.snd (.fst (.snd (V 0)))))))
    (.cons (cS (.snd (.snd (V 0))))
      (.cons (.call fTake [.add (V 1) (.lit 1), cY (.snd (.snd (V 0)))])
        (.cons (.fst (V 0))
          (.cons (.cons (cS (.snd (.snd (V 0)))) (.cons (.call fDrop [V 1, cY (.snd (.snd (V 0)))]) (cK (.snd (.snd (V 0))))))
            (.lit 0)))))

open E3A in
def attIn2Tm : Tm :=
  .cons
    (.cons (.lit 1) (.cons (.cons (.lit 1) (.cons (.lit 2) (V 1)))
      (.cons (.fst (.fst (.snd (V 0)))) (.snd (.fst (.snd (V 0)))))))
    (.cons (cS (.snd (.snd (V 0))))
      (.cons (.call fTake [.add (V 1) (.lit 1), cY (.snd (.snd (V 0)))])
        (.cons (.fst (V 0))
          (.cons (.cons (cS (.snd (.snd (V 0)))) (.cons (.call fDrop [.add (V 1) (.lit 1), cY (.snd (.snd (V 0)))]) (cK (.snd (.snd (V 0))))))
            (.lit 0)))))

open E3A in
/-- `cm ↦ (att none … :: …) ++ …` with context `(v, t)` -/
def attTm : Tm :=
  .letE (.call fPathSubtree [.fst (V 0), .fst (V 1), .snd (V 1)])
    (.call fAppend
      [.cons
        (.cons (.cons (.lit 1) (.cons (.lit 0) (.cons (.fst (V 2)) (.snd (V 2)))))
          (.cons (cS (.snd (V 1)))
            (.cons (cY (.snd (V 1))) (.call fAppend [cK (.snd (V 1)), .cons (V 0) (.lit 0)]))))
        (.call fMap [.lit fAttIn1, .cons (V 0) (.cons (V 2) (.snd (V 1))),
          .call fRange [.call fLength [cY (.snd (V 1))]]]),
       .call fMap [.lit fAttIn2, .cons (V 0) (.cons (V 2) (.snd (V 1))),
         .call fRange [.sub (.call fLength [cY (.snd (V 1))]) (.lit 1)]]])

open E3A in
/-- `attachPlans v N t` -/
def attachPlansTm : Tm :=
  .letE (.cons (V 0) (V 2))
    (.call fFlatMap [.lit fAtt, V 0, .call fAllChains [cS (V 3), V 2]])

def tbl : ℕ → Option Tm := fun f =>
  match f with
  | 288 => some topDirectTm | 289 => some pre1InTm | 290 => some pre1Tm | 291 => some pre2InTm
  | 292 => some pre2Tm | 293 => some wtopPlansTm | 294 => some candFnTm | 295 => some chainCandsTm
  | 296 => some pairChTm | 297 => some subOfTm | 298 => some selTm | 299 => some goStepTm
  | 300 => some chainsGoTm | 301 => some allChainsTm | 302 => some pathStepTm | 303 => some pathSubtreeTm
  | 304 => some attIn1Tm | 305 => some attIn2Tm | 306 => some attTm | 307 => some attachPlansTm
  | _ => none

/-- layers A and B of the E3 table -/
def Δ : ℕ → Option Tm := layerΔ E3A.Δ 288 tbl

end E3B

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E3DefsC` -/

section

/-!
# E3 (layer C): `introKids`, `introPlans`, `maxEntry`, `introC` — the terms (ids `320 …`)

| id | function | arguments |
|---|---|---|
| 320 `fSubN` | `p ↦ decide (N ⊆ p.2.2)` (`filter` callee, context `N`) | `[N, p]` |
| 321 `fMk1` | `p ↦ ([], p.1, p.2.1)` (`map` callee) | `[_, p]` |
| 322 `fMk2` | `p ↦ ([], p.1, p.2)` (`map` callee) | `[_, p]` |
| 323 `fKid` | `r ↦ (pre.length :: r.1, r.2.1, node S y (pre ++ r.2.2 :: post))` (context `(pre.length, S, y, pre, post)`) | `[ctx, r]` |
| 324 `fIntroKids` | `CT.introKids` | `[v, N, S, y, pre, ks]` |
| 325 `fIntroPlans` | `CT.introPlans` | `[v, N, t]` |
| 326 `fMaxL` | `l.foldr max 0` | `[l]` |
| 327 `fMaxEntryL` | `CT.maxEntryL` | `[ks]` |
| 328 `fMaxEntry` | `CT.maxEntry` | `[c]` |
| 329 `fNormOf` | `r ↦ norm r.2.2` (`map` callee; calls the id `fNormId = 166` of `E2`) | `[_, r]` |
| 330 `fLeKC` | `c ↦ decide (c.maxEntry ≤ kmax)` (`filter` callee, context `kmax`) | `[kmax, c]` |
| 331 `fIntroC` | `CT.introC` | `[kmax, v, N, t]` |
| 332 `fIntroCUn` | `CT.introC` on the packed argument `(kmax, v, N, t)` | `[p]` |

The id of `CT.norm` in the table of E2 is `fNormId = 166` (`E2.fNorm`).
-/

namespace Lax689794Proofs.Fun

namespace E3C

open Lib1

abbrev fSubN : ℕ := 320

abbrev fMk1 : ℕ := 321

abbrev fMk2 : ℕ := 322

abbrev fKid : ℕ := 323

abbrev fIntroKids : ℕ := 324

abbrev fIntroPlans : ℕ := 325

abbrev fMaxL : ℕ := 326

abbrev fMaxEntryL : ℕ := 327

abbrev fMaxEntry : ℕ := 328

abbrev fNormOf : ℕ := 329

abbrev fLeKC : ℕ := 330

abbrev fIntroC : ℕ := 331

/-- the id of `CT.norm` in the table of E2 (`E2.fNorm`) -/
abbrev fNormId : ℕ := 166

def subNTm : Tm := .call Lib3.fSubsetS [V 0, .snd (.snd (V 1))]

def mk1Tm : Tm := .cons (.lit 0) (.cons (.fst (V 1)) (.fst (.snd (V 1))))

def mk2Tm : Tm := .cons (.lit 0) (.cons (.fst (V 1)) (.snd (V 1)))

def kidTm : Tm :=
  .cons (.cons (.fst (V 0)) (.fst (V 1)))
    (.cons (.fst (.snd (V 1)))
      (.cons (.fst (.snd (V 0)))
        (.cons (.fst (.snd (.snd (V 0))))
          (.call fAppend
            [.fst (.snd (.snd (.snd (V 0)))), .cons (.snd (.snd (V 1))) (.snd (.snd (.snd (.snd (V 0)))))]))))

/-- `introKids v N S y pre ks` -/
def introKidsTm : Tm :=
  .ite (.isNat (V 5)) (.lit 0)
    (.letE (.call fIntroPlans [V 0, V 1, .fst (V 5)])
      (.call fAppend
        [.call fMap [.lit fKid, .cons (.call fLength [V 5]) (.cons (V 3) (.cons (V 4) (.cons (V 5) (.snd (V 6))))), V 0],
         .call fIntroKids [V 1, V 2, V 3, V 4, .call fAppend [V 5, .cons (.fst (V 6)) (.lit 0)], .snd (V 6)]]))

open E3A in
/-- `introPlans v N t` -/
def introPlansTm : Tm :=
  .call fAppend
    [.call fAppend
      [.call fMap [.lit fMk1, .lit 0, .call fFilter [.lit fSubN, V 1, .call E3B.fWtopPlans [V 0, V 2]]],
       .ite (.call Lib3.fSubsetS [V 1, cS (V 2)])
         (.call fMap [.lit fMk2, .lit 0, .call E3B.fAttachPlans [V 0, V 1, V 2]]) (.lit 0)],
     .call fIntroKids [V 0, V 1, cS (V 2), cY (V 2), .lit 0, cK (V 2)]]

def maxLTm : Tm := .ite (.isNat (V 0)) (.lit 0) (.call fMax [.fst (V 0), .call fMaxL [.snd (V 0)]])

def maxEntryLTm : Tm :=
  .ite (.isNat (V 0)) (.lit 0) (.call fMax [.call fMaxEntry [.fst (V 0)], .call fMaxEntryL [.snd (V 0)]])

open E3A in
def maxEntryTm : Tm := .call fMax [.call fMaxL [cY (V 0)], .call fMaxEntryL [cK (V 0)]]

def normOfTm : Tm := .call fNormId [.snd (.snd (V 1))]

def leKCTm : Tm := .sub (.lit 1) (.lt (V 0) (.call fMaxEntry [V 1]))

/-- `introC kmax v N t` -/
def introCTm : Tm :=
  .call fFilter [.lit fLeKC, V 0, .call fMap [.lit fNormOf, .lit 0, .call fIntroPlans [V 1, V 2, V 3]]]

/-- `introC` on the packed argument `p = (kmax, v, N, t)` -/
def introCUnTm : Tm :=
  .call fIntroC [.fst (V 0), .fst (.snd (V 0)), .fst (.snd (.snd (V 0))), .snd (.snd (.snd (V 0)))]

def tbl : ℕ → Option Tm := fun f =>
  match f with
  | 320 => some subNTm | 321 => some mk1Tm | 322 => some mk2Tm | 323 => some kidTm
  | 324 => some introKidsTm | 325 => some introPlansTm | 326 => some maxLTm | 327 => some maxEntryLTm
  | 328 => some maxEntryTm | 329 => some normOfTm | 330 => some leKCTm | 331 => some introCTm
  | 332 => some introCUnTm
  | _ => none

/-- layers A, B and C of the E3 table -/
def Δ : ℕ → Option Tm := layerΔ E3B.Δ 320 tbl

end E3C

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E3Util` -/

/-!
# E3: small utilities (size / `mx` facts about the data the enumerations manipulate)
-/

/-! ### `Lax689794Proofs.Fun.E3MathA` -/

/-!
# E3: facts about `winPlans` / `kidChoices` used by the cost analysis

* every vertex set in the output is contained in `verts` of the input (so its cardinality is `≤ sz`);
* `card_verts_le_sz`;
* every combination has one entry per kid, and `kidChoices` is never empty;
* the `whole` part of `winPlans` is at least as long as `kidChoices`.
-/

/-! ### `Lax689794Proofs.Fun.E3A1` -/

/-! ### `Lax689794Proofs.Fun.E3A2` -/

/-! ### `Lax689794Proofs.Fun.E3B1` -/

/-! ### `Lax689794Proofs.Fun.E3B2` -/

/-! ### `Lax689794Proofs.Fun.E3MathC` -/

/-!
# E3: facts about `wtopPlans` used by the cost analysis of `introPlans`
-/

/-! ### `Lax689794Proofs.Fun.E3C1` -/

/-! ### `maxEntry` -/

/-! ### `Lax689794Proofs.Fun.E3C2` -/

/-! ### `Lax689794Proofs.Fun.E3C3` -/

/-! ### `Lax689794Proofs.Fun.E3D` -/

/-!
# E3 (assembly, part 1): discharging the length hypotheses of `introPlans_runs` with the bounds of P1

For a well-formed characteristic `t` (`Wf Bs kmax t`), with `b = |Bs|` and `M = runBound b`:

* `AM = (4·kmax+3)·(4·kmax+4)^(2M) + (2^b+1)^(b+2)·(4·kmax+3)`,
* `G = M·AM + 1`, `Ω = 2^b + 1`,

and every sub-run-tree `ν` (`Good Bs ν`, `maxEntry ν ≤ kmax`, `count ν ≤ M`) satisfies the hypotheses `hG`, `hΩ` of
`introPlans_runs` (`wtopPlans`, `allChains`, `attachPlans`, `introPlans` have fewer than `G` elements,
`chainCands` fewer than `Ω`).
-/

/-! ### `Lax689794Proofs.Fun.E3Arith` -/

/-!
# E3 (assembly, part 2): the pure arithmetic of the final cost bound
-/

/-! ### `Lax689794Proofs.Fun.E3Final` -/

section

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

/-!
# E3 (assembly, part 3): the `Runs` theorem for `CT.introC` with the closed-form cost

`introCCost W s = 10^16 · W^15 · 2^(128 s³)` with `W = U + 1` (`U ≥` all sizes and naturals of the input) and
`s = |B| + kmax + 2`: polynomial in the size times `2^{O((|B|+kmax+2)^3)}`.
-/

namespace Lax689794Proofs.Fun

namespace E3C

open ToVal Lax689794Proofs.Chars CT

/-- the closed-form cost bound of `introC` -/
def introCCost (W s : ℕ) : ℕ := 10 ^ 16 * W ^ 15 * 2 ^ (128 * s ^ 3)

end E3C

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E3` -/

/-!
# E3: the assembled interface — table `e3Tbl` (ids `256 … 332`), `Runs` / `Embeds` for `CT.introC`

The table is `e3Tbl = orElseΔ E3A.tbl (orElseΔ E3B.tbl E3C.tbl)`; `E3C.Δ` is the layered table used in the proofs and
`ext_e3 : E3C.Δ ⊑ layerΔ Lib.Δ 128 e3Tbl`.  **How the assembler uses this.**  Let `Δ'` be a table with
`hΔ : layerΔ Lib.Δ 128 e3Tbl ⊑ Δ'` (for the assembly `layerΔ Lib.Δ 128 (orElseΔ e1Tbl (orElseΔ e2Tbl e3Tbl))` obtain `hΔ` by
`Ext.layer_mono (Ext.orElse_right …)` from the disjointness fact `e3Tbl_lt : e3Tbl f = some _ → 256 ≤ f ∧ f < 333`);
then `Ext.trans ext_e3 hΔ : E3C.Δ ⊑ Δ'` is the hypothesis of every theorem of the `E3A/E3B/E3C` layers.
The function `norm` is *not* part of this table: its id is `E3C.fNormId = 166` (= `E2.fNorm`); the theorems take its
behaviour as a hypothesis (`hnorm`), discharged by `E2.norm_runs_e12` (cost `6200 (s+1)^5`), and `hnsz` by `E2.sz_norm_le`.

| Lean function | id | arguments | theorem | cost |
|---|---|---|---|---|
| `plus1`, `List.range'` | 256, 257 | `[y]`, `[lo, n]` | `E3A.plus1_runs`, `rangeP_runs` | `12|y|+6`, `14 n+6` |
| `CT.winPlans` | 264 | `[v, lo, t]` | `E3A.winPlans_runs` | `Q (3 count t - 1) (|out|+1)`, `Q ≥ 1000 (U+1)^2` (output-sensitive) |
| `CT.kidChoices` | 268 | `[v, ks]` | `E3A.kidChoices_runs` | `Q (3 countL ks + 1) (|out|+1)` |
| `CT.wtopPlans` | 293 | `[v, t]` | `E3B.wtopPlans_runs` | `100 P (|out|+1)`, `P ≥ Q (3 count t - 1)` |
| `CT.chainCands` | 295 | `[S, N]` | `E3B.chainCands_runs` | `500 (U+1)^2 · 2^{|S \ N|}` |
| `CT.chainsGo` | 300 | `[cands, fuel, bound, chain]` | `E3B.chainsGo_runs` | `Qc (fuel+1)(2|out|+1)`, `Qc ≥ 1000 (U+1)(|cands|+1)` |
| `CT.allChains` | 301 | `[S, N]` | `E3B.allChains_runs` | `Qc (U+1)(2|out|+2)` |
| `CT.pathSubtree` | 303 | `[v, chain, M]` | `E3B.pathSubtree_runs` | `300 (U+1)^2` |
| `CT.attachPlans` | 307 | `[v, N, t]` | `E3B.attachPlans_runs` | `2 Qc (U+1) (2|allChains|+2)` |
| `CT.introKids` | 324 | `[v, N, S, y, pre, ks]` | `E3C.introKids_runs` | `Q₀ (3 countL ks + 1)` |
| `CT.introPlans` | 325 | `[v, N, t]` | `E3C.introPlans_runs` | `Q₀ (3 count t - 1)` |
| `CT.maxEntry` | 328 | `[c]` | `E3C.maxEntry_runs` | `40 sz c` |
| `CT.introC` | 331 | `[kmax, v, N, t]` | `E3C.introC_runs`, **`E3C.introC_runs_wf`** | `introCCost (U+1) (|B|+kmax+2) = 10^16 (U+1)^15 2^{128 (|B|+kmax+2)^3}` |
| `CT.introC` (packed) | 332 | `[(kmax, v, N, t)]` | `introCUn_runs`, **`introC_embeds`** | `introCCost (sz p + mx p + 1) (|verts t|+kmax+2) + 20` |
-/

end SourceModule69

-- Lax689794Proofs.Fun.E4Defs
section SourceModule71

/-!
# the table `e4Tbl` (ids `384 … 447`) — `nbrs`, `forgetTable`, `introTable`, `joinTable`, `tables`

`Adj` (a function) is not a value, so every function that reads adjacency takes the graph word `x : List ℕ` and reads
`adjOfWord x u v` (`= decide (u < n ∧ v < n ∧ x[1 + u n + v] = 1)`, `n = x[0]`, out of range `= 0`) with the library's `nth`.

| id | function | arguments |
|---|---|---|
| 384 `fAdjW` | `adjOfWord x u v` (a Boolean) | `[x, u, v]` |
| 385 `fNbrPred` | `w ↦ adjOfWord x v w` (`filter` callee, context `(x, v)`) | `[(x, v), w]` |
| 386 `fNbrs` | `nbrs (adjOfWord x) v B` | `[x, v, B]` |
| 387 `fNtBag` | `NT.bag nt` | `[nt]` |
| 388 `fForgetTable` | `forgetTable x T` | `[x, T]` |
| 389 `fIntroCb` | `t ↦ introC kmax v N t` (`flatMap` callee, context `(kmax, v, N)`) | `[(kmax, v, N), t]` |
| 390 `fIntroTable` | `introTable kmax v N T` | `[kmax, v, N, T]` |
| 391 `fJoinInner` | `cb ↦ joinC kmax ca cb` (context `(kmax, ca)`) | `[(kmax, ca), cb]` |
| 392 `fJoinOuter` | `ca ↦ Tb.flatMap (joinC kmax ca ·)` (context `(kmax, Tb)`) | `[(kmax, Tb), ca]` |
| 393 `fJoinTable` | `joinTable kmax Ta Tb` | `[kmax, Ta, Tb]` |
| 394 `fTables` | `tables (adjOfWord x) k nt` | `[x, k, nt]` |
| 395 `fTablesUn` | the same on the packed argument `(x, k, nt)` | `[p]` |
| 396 `fTablesFirst` | `(tables (adjOfWord x) k nt).head?` | `[x, k, nt]` |

`forgetTable`, `introTable`, `joinTable` are exactly the Lean definitions (`dedup` of a `map` / `flatMap`), so the
value of a run is *literally* the Lean function; only the cost needs the size bounds of P1.
-/

namespace Lax689794Proofs.Fun

namespace E4

open Lib1

/-- the number of vertices of a graph word -/
def nOfWord (x : List ℕ) : ℕ := x.getD 0 0

def adjOfWord (x : List ℕ) : Lax689794Proofs.Chars.Adj :=
  fun u v => decide (u < nOfWord x ∧ v < nOfWord x ∧ x.getD (1 + u * nOfWord x + v) 0 = 1)

abbrev fAdjW : ℕ := 384

abbrev fNbrPred : ℕ := 385

abbrev fNbrs : ℕ := 386

abbrev fNtBag : ℕ := 387

abbrev fForgetTable : ℕ := 388

abbrev fIntroCb : ℕ := 389

abbrev fIntroTable : ℕ := 390

abbrev fJoinInner : ℕ := 391

abbrev fJoinOuter : ℕ := 392

abbrev fJoinTable : ℕ := 393

abbrev fTables : ℕ := 394

/-- `adjOfWord x u v`: `n := x[0]`; `u < n ∧ v < n ∧ x[1 + u n + v] = 1` (the multiplication only happens when `u < n`). -/
def adjWTm : Tm :=
  .letE (.call fNth [V 0, .lit 0])
    (.ite (.lt (V 2) (V 0))
      (.ite (.lt (V 3) (V 0))
        (.eq (.call fNth [V 1, .add (.add (.lit 1) (.mul (V 2) (V 0))) (V 3)]) (.lit 1))
        (.lit 0))
      (.lit 0))

def nbrPredTm : Tm := .call fAdjW [.fst (V 0), .snd (V 0), V 1]

def nbrsTm : Tm := .call fFilter [.lit fNbrPred, .cons (V 0) (V 1), V 2]

def ntBagTm : Tm :=
  .ite (.isNat (V 0)) (.lit 0)
    (.ite (.eq (.fst (V 0)) (.lit 1))
      (.call Lib3.fInsertS [.fst (.snd (V 0)), .call fNtBag [.snd (.snd (V 0))]])
      (.ite (.eq (.fst (V 0)) (.lit 2))
        (.call Lib3.fEraseS [.fst (.snd (V 0)), .call fNtBag [.snd (.snd (V 0))]])
        (.call fNtBag [.fst (.snd (V 0))])))

def forgetTableTm : Tm := .call Lib2.fDedup [.call fMap [.lit E2.fForgetC, V 0, V 1]]

def introCbTm : Tm := .call E3C.fIntroC [.fst (V 0), .fst (.snd (V 0)), .snd (.snd (V 0)), V 1]

def introTableTm : Tm :=
  .call Lib2.fDedup [.call fFlatMap [.lit fIntroCb, .cons (V 0) (.cons (V 1) (V 2)), V 3]]

def joinInnerTm : Tm := .call E2.fJoinC [.fst (V 0), .snd (V 0), V 1]

def joinOuterTm : Tm := .call fFlatMap [.lit fJoinInner, .cons (.fst (V 0)) (V 1), .snd (V 0)]

def joinTableTm : Tm :=
  .call Lib2.fDedup [.call fFlatMap [.lit fJoinOuter, .cons (V 0) (V 2), V 1]]

/-- the value of `CT.start = node ∅ [0] []` -/
def startTm : Tm := .cons (.lit 0) (.cons (.cons (.lit 0) (.lit 0)) (.lit 0))

/-- `tables`: environment `[x, k, nt]`; the `letE` environment is `[T, x, k, nt]`. -/
def tablesTm : Tm :=
  .ite (.isNat (V 2))
    (.cons startTm (.lit 0))
    (.ite (.eq (.fst (V 2)) (.lit 1))
      (.letE (.call fTables [V 0, V 1, .snd (.snd (V 2))])
        (.call fIntroTable [.add (V 2) (.lit 1), .fst (.snd (V 3)),
          .call fNbrs [V 1, .fst (.snd (V 3)), .call fNtBag [.snd (.snd (V 3))]], V 0]))
      (.ite (.eq (.fst (V 2)) (.lit 2))
        (.call fForgetTable [.fst (.snd (V 2)), .call fTables [V 0, V 1, .snd (.snd (V 2))]])
        (.call fJoinTable [.add (V 1) (.lit 1), .call fTables [V 0, V 1, .fst (.snd (V 2))],
          .call fTables [V 0, V 1, .snd (.snd (V 2))]])))

def tablesUnTm : Tm := .call fTables [.fst (V 0), .fst (.snd (V 0)), .snd (.snd (V 0))]

def tablesFirstTm : Tm := .call Lib4.fHead [.call fTables [V 0, V 1, V 2]]

/-- the functions of E4: ids `384 … 396` -/
def e4Tbl : ℕ → Option Tm := fun f =>
  match f with
  | 384 => some adjWTm | 385 => some nbrPredTm | 386 => some nbrsTm | 387 => some ntBagTm
  | 388 => some forgetTableTm | 389 => some introCbTm | 390 => some introTableTm
  | 391 => some joinInnerTm | 392 => some joinOuterTm | 393 => some joinTableTm
  | 394 => some tablesTm | 395 => some tablesUnTm | 396 => some tablesFirstTm
  | _ => none

/-- the E4 layer on top of the library (ids `≥ 128`) -/
def e4Δ : ℕ → Option Tm := layerΔ Lib.Δ 128 e4Tbl

/-- The hypotheses on a table `Δ'` used by every theorem of E4: it contains the tables of E1, E2 (with
`ringTypList` at `E1C.fRingTypList = 152`), E3 and the E4 layer. -/
structure Ext4 (Δ' : ℕ → Option Tm) : Prop where
  e1 : E1.e1Δ ⊑ Δ'
  e2 : E2.e2Δ E1C.fRingTypList ⊑ Δ'
  e3 : E3C.Δ ⊑ Δ'
  e4 : e4Δ ⊑ Δ'

end E4

end Lax689794Proofs.Fun

end SourceModule71

-- Lax689794Proofs.Fun.E5Inst
section SourceModule73

/-! ### `Lax689794Proofs.Fun.E5Util` -/

/-!
# generic arithmetic and size lemmas used by the E5 layers

* sums of per-element costs (`sum_map_le_mul`, `sum_map_const`);
* `sz` of `take / drop / filter / map / append / perm` of lists;
* powers `t ^ d` of `t = s + 1` as atoms (`pw_le`).
-/

/-! ## sums -/

/-! ## powers of `t = s + 1` -/

/-! ## sizes of list operations -/

/-! ## `typical` does not lengthen -/

/-! ## reaching the library / E1 from an extension of `e1Δ` -/

/-! ### `Lax689794Proofs.Fun.E5Ext` -/

section

/-!
# the external functions E5 calls, as hypotheses

`E5` embeds `analyze … realJoin`; these call functions owned by other work packages:

| function | owner | id | shape of the hypothesis |
|---|---|---|---|
| `CT.norm` | E2 | `166` (`E5.idNorm`) | `Ext5.norm` : `Runs` for `sz c ≤ s`, cost `cNorm s`, plus `sz (norm c) ≤ sz c` |
| `decide (CT.key S a ≤ CT.key S b)` | E2 | `162` (`E5.idKeyLe`) | `Ext5.keyLe` |
| `CT.domCB` | E2 | `181` (`E5.idDomC`) | `Ext5.domC` (precondition `Ext5.PD`) |
| `CT.joinC` | E2 | `177` (`E5.idJoinC`) | `ExtJ` (precondition `PJ`, cost `cJ`) |
| `CT.introPlans` | E3 | passed at run time (first argument of `realIntro`) | `ExtIP` (precondition `PIP`, cost `cIP`) |

The E2 ids are those of the docstring table of `Fun/E2Defs.lean` (contract: the assembler must use them, or re-point
`E5.idNorm …`).  Every hypothesis has the same shape as the corresponding `E2`/`E3` theorem
(`E2.norm_runs`, `E2.keyLe_runs`, …): *for every `B` above the cost, the function runs within the cost*.  The cost functions
are abstract (`ℕ → ℕ` in the size bound `s`), so nothing here depends on the constants of E2/E3.
-/

namespace Lax689794Proofs.Fun

namespace E5

open ToVal Lax689794Proofs.Chars Lax689794Proofs.Trees

abbrev idKeyLe : ℕ := 162

abbrev idNorm : ℕ := 166

abbrev idJoinC : ℕ := 177

abbrev idDomC : ℕ := 181

end E5

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E5A` -/

section

/-!
# E5 (layer A): small helpers, `AR.char`, `AR.toRT`, `RT.prof`, `RT.char`

Ids `448 …`:

| id | function | arguments |
|---|---|---|
| 448 `fNthD` | `List.getD` | `[xs, i, d]` |
| 449 `fCards` | `ns.map (·.bag.card)` | `[ns]` |
| 450 `fCharAR` | `AR.char` | `[r]` |
| 451 `fCharARL` | `AR.charL` | `[ks]` |
| 452 `fChainToRT` | `AR.chainToRT` | `[ns, ks]` |
| 453 `fToRT` | `AR.toRT` | `[r]` |
| 454 `fToRTL` | `AR.toRTL` | `[ks]` |
| 455 `fProf` | `RT.prof B t` | `[B, t]` |
| 456 `fProfL` | `RT.profL B ks` | `[B, ks]` |
| 457 `fChar` | `RT.char B t` (calls `norm`, id `E5.idNorm`) | `[B, t]` |

Cost shape: every function has cost `κ · (#nodes) · (s+1)^d` where `s` bounds the sizes of the arguments.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

namespace Lax689794Proofs.Fun

namespace E5A

open ToVal Lib1 Lax689794Proofs.Chars Lax689794Proofs.Trees E5

abbrev fNthD : ℕ := 448

abbrev fCards : ℕ := 449

abbrev fCharAR : ℕ := 450

abbrev fCharARL : ℕ := 451

abbrev fChainToRT : ℕ := 452

abbrev fToRT : ℕ := 453

abbrev fToRTL : ℕ := 454

abbrev fProf : ℕ := 455

abbrev fProfL : ℕ := 456

abbrev fChar : ℕ := 457

/-! ## the terms -/

/-- `xs.getD i d` -/
def nthDTm : Tm :=
  .ite (.isNat (V 0)) (V 2)
    (.ite (.eq (V 1) (.lit 0)) (.fst (V 0)) (.call fNthD [.snd (V 0), .sub (V 1) (.lit 1), V 2]))

/-- `ns.map (·.bag.card)` -/
def cardsTm : Tm :=
  .ite (.isNat (V 0)) (V 0)
    (.cons (.call fLength [.fst (.fst (V 0))]) (.call fCards [.snd (V 0)]))

/-- `AR.char` -/
def charARTm : Tm :=
  .cons (.fst (V 0))
    (.cons (.call E1A.fTypical [.call fCards [.fst (.snd (V 0))]]) (.call fCharARL [.snd (.snd (V 0))]))

def charARLTm : Tm :=
  .ite (.isNat (V 0)) (V 0) (.cons (.call fCharAR [.fst (V 0)]) (.call fCharARL [.snd (V 0)]))

/-- `AR.chainToRT ns ks` -/
def chainToRTTm : Tm :=
  .ite (.isNat (V 0)) (.cons (.lit 0) (V 1))
    (.ite (.isNat (.snd (V 0)))
      (.cons (.fst (.fst (V 0))) (.call fAppend [.snd (.fst (V 0)), V 1]))
      (.cons (.fst (.fst (V 0)))
        (.call fAppend [.snd (.fst (V 0)), .cons (.call fChainToRT [.snd (V 0), V 1]) (.lit 0)])))

def toRTTm : Tm := .call fChainToRT [.fst (.snd (V 0)), .call fToRTL [.snd (.snd (V 0))]]

def toRTLTm : Tm :=
  .ite (.isNat (V 0)) (V 0) (.cons (.call fToRT [.fst (V 0)]) (.call fToRTL [.snd (V 0)]))

/-- `RT.prof B t` -/
def profTm : Tm :=
  .cons (.call Lib3.fInterS [.fst (V 1), V 0])
    (.cons (.cons (.call fLength [.fst (V 1)]) (.lit 0)) (.call fProfL [V 0, .snd (V 1)]))

def profLTm : Tm :=
  .ite (.isNat (V 1)) (V 1) (.cons (.call fProf [V 0, .fst (V 1)]) (.call fProfL [V 0, .snd (V 1)]))

/-- `RT.char B t = norm (prof B t)` -/
def charTm : Tm := .call idNorm [.call fProf [V 0, V 1]]

def tbl : ℕ → Option Tm := fun f =>
  match f with
  | 448 => some nthDTm | 449 => some cardsTm | 450 => some charARTm | 451 => some charARLTm
  | 452 => some chainToRTTm | 453 => some toRTTm | 454 => some toRTLTm | 455 => some profTm
  | 456 => some profLTm | 457 => some charTm | _ => none

def Δ : ℕ → Option Tm := layerΔ E1.e1Δ 448 tbl

/-! ## counting runs of an analysis -/

/-! ## the lemmas -/

end E5A

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E5B` -/

section

/-!
# E5 (layer B): `sortAR`, `analyzeNode`, `analyze`

Ids `460 …`:

| id | function | arguments |
|---|---|---|
| 460 `fKeyLeAR` | `decide (key S a.char ≤ key S b.char)` (comparison of `sortAR`) | `[S, a, b]` |
| 461 `fSortAR` | `sortAR` | `[S, ks]` |
| 462 `fPruned` | the predicate `p.2.isLeaf && decide (p.2.S ⊆ S)` | `[S, p]` |
| 463 `fNotPruned` | its negation | `[S, p]` |
| 464 `fFstP` / 465 `fSndP` | `p.1` / `p.2` (`map` callees) | `[_, p]` |
| 466 `fAnalyzeNode` | `analyzeNode` | `[Bd, X, kids]` |
| 467 `fAnalyze` | `analyze` | `[Bd, t]` |
| 468 `fAnalyzeL` | `analyzeL` | `[Bd, ks]` |

The recursion of `analyze` is charged per node: `Runs … fAnalyze … (cA E s · t.size)`.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

namespace Lax689794Proofs.Fun

namespace E5B

open ToVal Lib1 Lax689794Proofs.Chars Lax689794Proofs.Trees E5 E5A

abbrev fKeyLeAR : ℕ := 460

abbrev fSortAR : ℕ := 461

abbrev fPruned : ℕ := 462

abbrev fNotPruned : ℕ := 463

abbrev fFstP : ℕ := 464

abbrev fSndP : ℕ := 465

abbrev fAnalyzeNode : ℕ := 466

abbrev fAnalyze : ℕ := 467

abbrev fAnalyzeL : ℕ := 468

def keyLeARTm : Tm := .call idKeyLe [V 0, .call fCharAR [V 1], .call fCharAR [V 2]]

def sortARTm : Tm := .call Lib2.fISort [.lit fKeyLeAR, V 0, V 1]

def prunedTm : Tm :=
  .mul (.isNat (.snd (.snd (.snd (V 1))))) (.call Lib3.fSubsetS [.fst (.snd (V 1)), V 0])

def notPrunedTm : Tm := .sub (.lit 1) (.call fPruned [V 0, V 1])

def fstPTm : Tm := .fst (V 1)

def sndPTm : Tm := .snd (V 1)

/-- environment after the three `let`s: `[core, junk, S, Bd, X, kids]` -/
def analyzeNodeTm : Tm :=
  .letE (.call Lib3.fInterS [V 1, V 0])
    (.letE (.call fMap [.lit fFstP, .lit 0, .call fFilter [.lit fPruned, V 0, V 3]])
      (.letE (.call fMap [.lit fSndP, .lit 0, .call fFilter [.lit fNotPruned, V 1, V 4]])
        (.ite (.isNat (V 0))
          (.cons (V 2) (.cons (.cons (.cons (V 4) (V 1)) (.lit 0)) (.lit 0)))
          (.ite (.isNat (.snd (V 0)))
            (.ite (.call fEqV [.fst (.fst (V 0)), V 2])
              (.cons (V 2) (.cons (.cons (.cons (V 4) (V 1)) (.fst (.snd (.fst (V 0)))))
                (.snd (.snd (.fst (V 0))))))
              (.cons (V 2) (.cons (.cons (.cons (V 4) (V 1)) (.lit 0)) (.cons (.fst (V 0)) (.lit 0)))))
            (.cons (V 2) (.cons (.cons (.cons (V 4) (V 1)) (.lit 0)) (.call fSortAR [V 2, V 0])))))))

def analyzeTm : Tm :=
  .call fAnalyzeNode [V 0, .fst (V 1), .call fAnalyzeL [V 0, .snd (V 1)]]

def analyzeLTm : Tm :=
  .ite (.isNat (V 1)) (V 1)
    (.cons (.cons (.fst (V 1)) (.call fAnalyze [V 0, .fst (V 1)])) (.call fAnalyzeL [V 0, .snd (V 1)]))

def tbl : ℕ → Option Tm := fun f =>
  match f with
  | 460 => some keyLeARTm | 461 => some sortARTm | 462 => some prunedTm | 463 => some notPrunedTm
  | 464 => some fstPTm | 465 => some sndPTm | 466 => some analyzeNodeTm | 467 => some analyzeTm
  | 468 => some analyzeLTm | _ => none

def Δ : ℕ → Option Tm := layerΔ E5A.Δ 460 tbl

/-! ## sizes -/

/-! ## the comparison and the sort -/

end E5B

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E5C1` -/

section

/-!
# E5 (layer C1): chain surgery — `dupAfter`, `cutAt`, `addV`, `addJunk`, `branchRT`

Ids `470 …`:

| id | function | arguments |
|---|---|---|
| 470 `fDupAfter` | `dupAfter` | `[i, ns]` |
| 471 `fCutAt` | `cutAt` | `[y, w, c, ns]` |
| 472 `fInRng` | `decide (s ≤ i) && e.elim true (fun e => decide (i ≤ e))` | `[s, e, i]` |
| 473 `fAddVAux` | `addV` with a running index (`addVL`) | `[v, s, e, i, ns]` |
| 474 `fAddV` | `addV` | `[v, s, e, ns]` |
| 475 `fAddJunkAux` | `addJunk` with a running index (`addJunkL`) | `[x, br, i, ns]` |
| 476 `fAddJunk` | `addJunk` | `[x, br, ns]` |
| 477 `fBranchRT` | `branchRT` | `[v, chain, M]` |
| 478 `fNxt` | `l.getD (f + 1) 0`, computed by `drop` (no arithmetic on `f`) | `[f, l]` |

The Lean `mapIdx` is replaced by the recursion with a running index (`addVL`, `addJunkL`; `addV_eq`, `addJunk_eq`).
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

namespace Lax689794Proofs.Fun

namespace E5C1

open ToVal Lib1 Lax689794Proofs.Chars Lax689794Proofs.Trees E5 E5A

abbrev fDupAfter : ℕ := 470

abbrev fCutAt : ℕ := 471

abbrev fInRng : ℕ := 472

abbrev fAddVAux : ℕ := 473

abbrev fAddV : ℕ := 474

abbrev fAddJunkAux : ℕ := 475

abbrev fAddJunk : ℕ := 476

abbrev fBranchRT : ℕ := 477

abbrev fNxt : ℕ := 478

/-- `a ≤ b` as a term (`1 - (b < a)`) -/
abbrev leT (a b : Tm) : Tm := .sub (.lit 1) (.lt b a)

/-! ## the Lean side: `addV`, `addJunk` with a running index -/

/-! ## the terms -/

def dupAfterTm : Tm :=
  .ite (.lt (V 0) (.call fLength [V 1]))
    (.call fAppend
      [.call fAppend [.call fTake [.add (V 0) (.lit 1), V 1],
        .cons (.cons (.fst (.call fNthD [V 1, V 0, .lit 0])) (.lit 0)) (.lit 0)],
       .call fDrop [.add (V 0) (.lit 1), V 1]])
    (V 1)

/-- `l.getD (f + 1) 0` without computing `f + 1`; `[f, l]` -/
def nxtTm : Tm :=
  .letE (.call fDrop [V 0, V 1])
    (.ite (.isNat (V 0)) (.lit 0) (.ite (.isNat (.snd (V 0))) (.lit 0) (.fst (.snd (V 0)))))

/-- environment `[y, w, c, ns]` -/
def cutAtTm : Tm :=
  .ite (.eq (.fst (V 2)) (.lit 1))
    (.letE (.call fNthD [V 1, .snd (V 2), .lit 0])
      (.cons (.call fDupAfter [V 0, V 4]) (V 0)))
    (.cons (V 3)
      (.ite (.lt (.call fNthD [V 0, .snd (V 2), .lit 0]) (.call fNxt [.snd (V 2), V 0]))
        (.call fNthD [V 1, .snd (V 2), .lit 0])
        (.sub (.call fNxt [.snd (V 2), V 1]) (.lit 1))))

/-- `[s, e, i]` -/
def inRngTm : Tm :=
  .mul (leT (V 0) (V 2)) (.ite (.isNat (V 1)) (.lit 1) (leT (V 2) (.snd (V 1))))

/-- `[v, s, e, i, ns]` -/
def addVAuxTm : Tm :=
  .ite (.isNat (V 4)) (V 4)
    (.cons
      (.ite (.call fInRng [V 1, V 2, V 3])
        (.cons (.call Lib3.fInsertS [V 0, .fst (.fst (V 4))]) (.snd (.fst (V 4))))
        (.fst (V 4)))
      (.call fAddVAux [V 0, V 1, V 2, .add (V 3) (.lit 1), .snd (V 4)]))

def addVTm : Tm := .call fAddVAux [V 0, V 1, V 2, .lit 0, V 3]

/-- `[x, br, i, ns]` -/
def addJunkAuxTm : Tm :=
  .ite (.isNat (V 3)) (V 3)
    (.cons
      (.ite (.eq (V 2) (V 0))
        (.cons (.fst (.fst (V 3))) (.call fAppend [.snd (.fst (V 3)), .cons (V 1) (.lit 0)]))
        (.fst (V 3)))
      (.call fAddJunkAux [V 0, V 1, .add (V 2) (.lit 1), .snd (V 3)]))

def addJunkTm : Tm := .call fAddJunkAux [V 0, V 1, .lit 0, V 2]

/-- `[v, chain, M]` -/
def branchRTTm : Tm :=
  .ite (.isNat (V 1)) (.cons (.call Lib3.fInsertS [V 0, V 2]) (.lit 0))
    (.cons (.fst (V 1)) (.cons (.call fBranchRT [V 0, .snd (V 1), V 2]) (.lit 0)))

def tbl : ℕ → Option Tm := fun f =>
  match f with
  | 470 => some dupAfterTm | 471 => some cutAtTm | 472 => some inRngTm | 473 => some addVAuxTm
  | 474 => some addVTm | 475 => some addJunkAuxTm | 476 => some addJunkTm | 477 => some branchRTTm
  | 478 => some nxtTm
  | _ => none

def Δ : ℕ → Option Tm := layerΔ E5B.Δ 470 tbl

/-! ## sizes -/

/-! ## the lemmas -/

end E5C1

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E5C2` -/

section

/-!
# E5 (layer C2): `processRun`, `applyKids`, `applyOpt`

Ids `480 …`:

| id | function | arguments |
|---|---|---|
| 480 `fMapP1` | `Option.map (· + 1)` | `[o]` |
| 481 `fEndStep` | the `endStep` of `processRun` | `[y, wp, w, ns]` |
| 482 `fPreStep` | the `preStep` of `processRun` | `[y, wp, pre, endS]` |
| 483 `fProcessRun` | `processRun` | `[v, pre, w, r]` |
| 484 `fApplyKids` | `applyKids` | `[v, ps, ks]` |
| 485 `fApplyOpt` | `applyOpt` | `[v, p, k]` |

The Lean `let`/`match` of `processRun` is exposed as `endStepL`, `preStepL` (`processRun_eq`).
Cost: `cPR s · wn w` where `wn` counts the nodes of the region plan.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

set_option maxRecDepth 100000

namespace Lax689794Proofs.Fun

namespace E5C2

open ToVal Lib1 Lax689794Proofs.Chars Lax689794Proofs.Trees E5 E5A E5C1

abbrev fMapP1 : ℕ := 480

abbrev fEndStep : ℕ := 481

abbrev fPreStep : ℕ := 482

abbrev fProcessRun : ℕ := 483

abbrev fApplyKids : ℕ := 484

abbrev fApplyOpt : ℕ := 485

/-! ## the Lean side -/

/-! ## the terms -/

def mapP1Tm : Tm := .ite (.isNat (V 0)) (.lit 0) (.cons (.lit 1) (.add (.snd (V 0)) (.lit 1)))

/-- `[y, wp, w, ns]` -/
def endStepTm : Tm :=
  .ite (.eq (.fst (V 2)) (.lit 1))
    (.letE (.call fCutAt [V 0, V 1, .snd (V 2), V 3])
      (.cons (.fst (V 0)) (.cons (.lit 1) (.snd (V 0)))))
    (.cons (V 3) (.lit 0))

/-- `[y, wp, pre, endS]` -/
def preStepTm : Tm :=
  .ite (.isNat (V 2))
    (.cons (.fst (V 3)) (.cons (.lit 0) (.snd (V 3))))
    (.letE (.call fCutAt [V 0, V 1, .snd (V 2), .fst (V 3)])
      (.cons (.fst (V 0))
        (.cons (.add (.snd (V 0)) (.lit 1))
          (.ite (.eq (.fst (.snd (V 3))) (.lit 1)) (.call fMapP1 [.snd (V 4)]) (.snd (V 4))))))

/-- `[v, pre, w, r]` -/
def processRunTm : Tm :=
  .letE (.call fCards [.fst (.snd (V 3))])
    (.letE (.call E1A.fTypical [V 0])
      (.letE (.call E1B.fWitnesses [V 1])
        (.letE (.call fEndStep [V 1, V 0, V 5, .fst (.snd (V 6))])
          (.letE (.call fPreStep [V 2, V 1, V 5, V 0])
            (.letE (.call fAddV [V 5, .fst (.snd (V 0)), .snd (.snd (V 0)), .fst (V 0)])
              (.cons (.fst (V 9))
                (.cons (V 0)
                  (.ite (.eq (.fst (V 8)) (.lit 1)) (.snd (.snd (V 9)))
                    (.call fApplyKids [V 6, .snd (V 8), .snd (.snd (V 9))])))))))))

/-- `[v, ps, ks]` -/
def applyKidsTm : Tm :=
  .ite (.isNat (V 1)) (V 2)
    (.ite (.isNat (V 2)) (.lit 0)
      (.cons (.call fApplyOpt [V 0, .fst (V 1), .fst (V 2)])
        (.call fApplyKids [V 0, .snd (V 1), .snd (V 2)])))

/-- `[v, p, k]` -/
def applyOptTm : Tm :=
  .ite (.isNat (V 1)) (V 2) (.call fProcessRun [V 0, .lit 0, .snd (V 1), V 2])

def tbl : ℕ → Option Tm := fun f =>
  match f with
  | 480 => some mapP1Tm | 481 => some endStepTm | 482 => some preStepTm | 483 => some processRunTm
  | 484 => some applyKidsTm | 485 => some applyOptTm | _ => none

def Δ : ℕ → Option Tm := layerΔ E5C1.Δ 480 tbl

/-! ## witnesses are small -/

/-! ## sizes of the steps -/

/-! ## region plans: size measure -/

/-! ## sizes of the results -/

/-! ## the lemmas -/

end E5C2

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E5C3` -/

section

/-!
# E5 (layer C3): `applyAt`, `applyRun`, `applyPlan`

Ids `490 …`:

| id | function | arguments |
|---|---|---|
| 490 `fAttCut` | the cut of `applyAt` for an attach plan | `[y, wp, c, ns]` |
| 491 `fApplyAt` | `applyAt` | `[v, p, r]` |
| 492 `fModifyRun` | `modifyNth (applyRun v p rest) i` | `[v, p, rest, i, ks]` |
| 493 `fApplyRun` | `applyRun` | `[v, p, path, r]` |
| 494 `fApplyPlan` | `applyPlan` | `[v, N, Bd, path, p, t]` |

`applyPlan v N Bd path p t = (applyRun v p path (analyze Bd t)).toRT`.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

set_option maxRecDepth 100000

namespace Lax689794Proofs.Fun

namespace E5C3

open ToVal Lib1 Lax689794Proofs.Chars Lax689794Proofs.Trees E5 E5A E5C1 E5C2

abbrev fAttCut : ℕ := 490

abbrev fApplyAt : ℕ := 491

abbrev fModifyRun : ℕ := 492

abbrev fApplyRun : ℕ := 493

abbrev fApplyPlan : ℕ := 494

/-! ## the Lean side -/

/-! ## the terms -/

/-- `[y, wp, c, ns]` -/
def attCutTm : Tm :=
  .ite (.isNat (V 2))
    (.cons (V 3) (.sub (.call fLength [V 3]) (.lit 1)))
    (.call fCutAt [V 0, V 1, .snd (V 2), V 3])

/-- `[v, p, r]` -/
def applyAtTm : Tm :=
  .ite (.eq (.fst (V 1)) (.lit 1))
    (.letE (.call fCards [.fst (.snd (V 2))])
      (.letE (.call E1A.fTypical [V 0])
        (.letE (.call E1B.fWitnesses [V 1])
          (.letE (.call fAttCut [V 1, V 0, .fst (.snd (V 4)), .fst (.snd (V 5))])
            (.cons (.fst (V 6))
              (.cons (.call fAddJunk [.snd (V 0),
                        .call fBranchRT [V 4, .fst (.snd (.snd (V 5))), .snd (.snd (.snd (V 5)))], .fst (V 0)])
                (.snd (.snd (V 6)))))))))
    (.call fProcessRun [V 0, .fst (.snd (V 1)), .snd (.snd (V 1)), V 2])

/-- `[v, p, rest, i, ks]` -/
def modifyRunTm : Tm :=
  .ite (.isNat (V 4)) (V 4)
    (.ite (.eq (V 3) (.lit 0))
      (.cons (.call fApplyRun [V 0, V 1, V 2, .fst (V 4)]) (.snd (V 4)))
      (.cons (.fst (V 4)) (.call fModifyRun [V 0, V 1, V 2, .sub (V 3) (.lit 1), .snd (V 4)])))

/-- `[v, p, path, r]` -/
def applyRunTm : Tm :=
  .ite (.isNat (V 2)) (.call fApplyAt [V 0, V 1, V 3])
    (.cons (.fst (V 3))
      (.cons (.fst (.snd (V 3)))
        (.call fModifyRun [V 0, V 1, .snd (V 2), .fst (V 2), .snd (.snd (V 3))])))

/-- `[v, N, Bd, path, p, t]` -/
def applyPlanTm : Tm :=
  .call E5A.fToRT [.call fApplyRun [V 0, V 4, V 3, .call E5B.fAnalyze [V 2, V 5]]]

def tbl : ℕ → Option Tm := fun f =>
  match f with
  | 490 => some attCutTm | 491 => some applyAtTm | 492 => some modifyRunTm | 493 => some applyRunTm
  | 494 => some applyPlanTm | _ => none

def Δ : ℕ → Option Tm := layerΔ E5C2.Δ 490 tbl

/-! ## sizes -/

/-! ## the lemmas -/

end E5C3

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E5R` -/

section

/-!
# E5 (layer R): `realIntro`

Ids `500 …`:

| id | function | arguments |
|---|---|---|
| 500 `fEntLeY` | `decide (y.foldr max 0 ≤ kmax)` | `[kmax, y]` |
| 501 `fEntLeL` | `decide (CT.maxEntryL ks ≤ kmax)` | `[kmax, ks]` |
| 502 `fEntLe` | `decide (c.maxEntry ≤ kmax)` | `[kmax, c]` |
| 503 `fPredIntro` | the predicate of `realIntro`'s `find?` (context `(target, kmax)`) | `[ctx, r]` |
| 504 `fRealIntro` | `realIntro` (the id of `introPlans` is the first argument) | `[ip, kmax, v, N, Bd, t, target]` |
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

set_option maxRecDepth 100000

namespace Lax689794Proofs.Fun

namespace E5R

open ToVal Lib1 Lax689794Proofs.Chars Lax689794Proofs.Trees E5 E5A E5C1 E5C2 E5C3

abbrev fEntLeY : ℕ := 500

abbrev fEntLeL : ℕ := 501

abbrev fEntLe : ℕ := 502

abbrev fPredIntro : ℕ := 503

abbrev fRealIntro : ℕ := 504

/-! ## the terms -/

def entLeYTm : Tm :=
  .ite (.isNat (V 1)) (.lit 1) (.mul (E5C1.leT (.fst (V 1)) (V 0)) (.call fEntLeY [V 0, .snd (V 1)]))

def entLeLTm : Tm :=
  .ite (.isNat (V 1)) (.lit 1) (.mul (.call fEntLe [V 0, .fst (V 1)]) (.call fEntLeL [V 0, .snd (V 1)]))

def entLeTm : Tm :=
  .mul (.call fEntLeY [V 0, .fst (.snd (V 1))]) (.call fEntLeL [V 0, .snd (.snd (V 1))])

def predIntroTm : Tm :=
  .letE (.call idNorm [.snd (.snd (V 1))])
    (.mul (.call idDomC [V 0, .fst (V 1)]) (.call fEntLe [.snd (V 1), V 0]))

def realIntroTm : Tm :=
  .letE (.callv (V 0) [V 2, V 3, .call fChar [V 4, V 5]])
    (.letE (.call Lib4.fFind [.lit fPredIntro, .cons (V 7) (V 2), V 0])
      (.ite (.isNat (V 0)) (.lit 0)
        (.cons (.lit 1)
          (.call fApplyPlan [V 4, V 5, V 6, .fst (.snd (V 0)), .fst (.snd (.snd (V 0))), V 7]))))

def tbl : ℕ → Option Tm := fun f =>
  match f with
  | 500 => some entLeYTm | 501 => some entLeLTm | 502 => some entLeTm | 503 => some predIntroTm
  | 504 => some realIntroTm | _ => none

def Δ : ℕ → Option Tm := layerΔ E5C3.Δ 500 tbl

/-! ## `maxEntry ≤ kmax` -/

end E5R

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E5D` -/

section

/-!
# E5 (layer D): `mergeChain`, `mergeAR`, `mergeKids`, `mergeReal`, `realJoin`

Ids `520 …`:

| id | function | arguments |
|---|---|---|
| 520 `fMergeChain` | `mergeChain` | `[na, nb, prev, path]` |
| 521 `fMergeAR` | `mergeAR` | `[a, b, target]` |
| 522 `fMergeKids` | `mergeKids` | `[ka, kb, tk]` |
| 523 `fMergeReal` | `mergeReal` | `[Bd, ta, tb, target]` |
| 524 `fPredJoin` | the predicate `fun d => domCB d target` of `realJoin` (context `target`) | `[target, d]` |
| 525 `fRealJoin` | `realJoin` | `[kmax, Bd, ta, tb, target]` |
| 526 `fFlagI` / 527 `fFlagJ` | the "first visit" flags of `mergeChain` | `[prev, i]` / `[prev, j]` |

The lattice path search is E1's `findPath` (id `E1D.fFindPath = 156`).
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

set_option maxRecDepth 100000

set_option maxHeartbeats 1000000

namespace Lax689794Proofs.Fun

namespace E5D

open ToVal Lib1 Lax689794Proofs.Chars Lax689794Proofs.Trees E5 E5A E5C1

abbrev fMergeChain : ℕ := 520

abbrev fMergeAR : ℕ := 521

abbrev fMergeKids : ℕ := 522

abbrev fMergeReal : ℕ := 523

abbrev fPredJoin : ℕ := 524

abbrev fRealJoin : ℕ := 525

abbrev fFlagI : ℕ := 526

abbrev fFlagJ : ℕ := 527

/-! ## the Lean side -/

/-! ## the terms -/

/-- `[prev, i]` -/
def flagITm : Tm := .ite (.isNat (V 0)) (.lit 1) (.sub (.lit 1) (.eq (.fst (.snd (V 0))) (V 1)))

/-- `[prev, j]` -/
def flagJTm : Tm := .ite (.isNat (V 0)) (.lit 1) (.sub (.lit 1) (.eq (.snd (.snd (V 0))) (V 1)))

/-- `[na, nb, prev, path]` -/
def mergeChainTm : Tm :=
  .ite (.isNat (V 3)) (V 3)
    (.letE (.call fNthD [V 0, .fst (.fst (V 3)), .cons (.lit 0) (.lit 0)])
      (.letE (.call fNthD [V 2, .snd (.fst (V 4)), .cons (.lit 0) (.lit 0)])
        (.cons
          (.cons (.call Lib3.fUnionS [.fst (V 1), .fst (V 0)])
            (.call fAppend
              [.ite (.call fFlagI [V 4, .fst (.fst (V 5))]) (.snd (V 1)) (.lit 0),
               .ite (.call fFlagJ [V 4, .snd (.fst (V 5))]) (.snd (V 0)) (.lit 0)]))
          (.call fMergeChain [V 2, V 3, .cons (.lit 1) (.fst (V 5)), .snd (V 5)]))))

/-- `[a, b, target]` -/
def mergeARTm : Tm :=
  .letE (.call fCards [.fst (.snd (V 0))])
    (.letE (.call fCards [.fst (.snd (V 2))])
      (.letE (.call E1D.fFindPath [V 1, V 0, .call fLength [.fst (V 2)], .fst (.snd (V 4))])
        (.ite (.isNat (V 0)) (.lit 0)
          (.letE (.call fMergeKids [.snd (.snd (V 3)), .snd (.snd (V 4)), .snd (.snd (V 5))])
            (.ite (.isNat (V 0)) (.lit 0)
              (.cons (.lit 1)
                (.cons (.fst (V 4))
                  (.cons (.call fMergeChain [.fst (.snd (V 4)), .fst (.snd (V 5)), .lit 0, .snd (V 1)])
                    (.snd (V 0))))))))))

/-- `[ka, kb, tk]` -/
def mergeKidsTm : Tm :=
  .ite (.isNat (V 0))
    (.ite (.isNat (V 1)) (.ite (.isNat (V 2)) (.cons (.lit 1) (.lit 0)) (.lit 0)) (.lit 0))
    (.ite (.isNat (V 1)) (.lit 0)
      (.ite (.isNat (V 2)) (.lit 0)
        (.letE (.call fMergeAR [.fst (V 0), .fst (V 1), .fst (V 2)])
          (.ite (.isNat (V 0)) (.lit 0)
            (.letE (.call fMergeKids [.snd (V 1), .snd (V 2), .snd (V 3)])
              (.ite (.isNat (V 0)) (.lit 0)
                (.cons (.lit 1) (.cons (.snd (V 1)) (.snd (V 0))))))))))

/-- `[Bd, ta, tb, target]` -/
def mergeRealTm : Tm :=
  .letE (.call fMergeAR [.call E5B.fAnalyze [V 0, V 1], .call E5B.fAnalyze [V 0, V 2], V 3])
    (.ite (.isNat (V 0)) (.lit 0) (.cons (.lit 1) (.call E5A.fToRT [.snd (V 0)])))

/-- `[target, d]` -/
def predJoinTm : Tm := .call idDomC [V 1, V 0]

/-- `[kmax, Bd, ta, tb, target]` -/
def realJoinTm : Tm :=
  .letE (.call idJoinC [V 0, .call fChar [V 1, V 2], .call fChar [V 1, V 3]])
    (.letE (.call Lib4.fFind [.lit fPredJoin, V 5, V 0])
      (.ite (.isNat (V 0)) (.lit 0) (.call fMergeReal [V 3, V 4, V 5, .snd (V 0)])))

def tbl : ℕ → Option Tm := fun f =>
  match f with
  | 520 => some mergeChainTm | 521 => some mergeARTm | 522 => some mergeKidsTm | 523 => some mergeRealTm
  | 524 => some predJoinTm | 525 => some realJoinTm | 526 => some flagITm | 527 => some flagJTm | _ => none

def Δ : ℕ → Option Tm := layerΔ E5R.Δ 520 tbl

/-! ## sizes -/

/-! ## size of the merged analysis -/

/-! ## chain cardinalities and the cost constants -/

/-! ## the lemmas -/

end E5D

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E5W` -/

section

/-!
# E5 (layer W): tuple-argument wrappers and the `Embeds` statements

Ids `530 …` (the functions of `Embeds` take *one* argument, the tuple):

| id | wrapper of | argument tuple |
|---|---|---|
| 530 `fAnalyzeP` | `analyze` | `(Bd, t)` |
| 531 `fCutAtP` | `cutAt` | `(y, w, c, ns)` |
| 532 `fApplyPlanP` | `applyPlan` | `(v, N, Bd, path, p, t)` |
| 533 `fMergeRealP` | `mergeReal` | `(Bd, ta, tb, target)` |
| 534 `fRealIntroP` | `realIntro` | `(ip, kmax, v, N, Bd, t, target)` (`ip` = id of `introPlans`) |
| 535 `fRealJoinP` | `realJoin` | `(kmax, Bd, ta, tb, target)` |

Tuples are right-nested pairs, `(a, b, c) = (a, (b, c))`.  Every `embeds_*` theorem is stated for an arbitrary table
`Δ'` extending `E5W.Δ` (equivalently `e5Δ`, see `E5Tbl`) and the hypothesis records `Ext5` (norm, key, domC),
`ExtIP` (introPlans), `ExtJ` (joinC), which the assembler instantiates by the theorems of WPs E2/E3.
The costs are `κ · (S+1)^d`-shaped in the size `S` of the argument (and, for `realIntro`/`realJoin`, of the list of plans/join
options), plus the symbolic costs of the external functions; see the docstrings.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

set_option maxRecDepth 100000

set_option maxHeartbeats 1000000

namespace Lax689794Proofs.Fun

namespace E5W

open ToVal Lib1 Lax689794Proofs.Chars Lax689794Proofs.Trees E5 E5A

/-! ## the terms -/

def analyzePTm : Tm := .call E5B.fAnalyze [.fst (V 0), .snd (V 0)]

def cutAtPTm : Tm :=
  .call E5C1.fCutAt [.fst (V 0), .fst (.snd (V 0)), .fst (.snd (.snd (V 0))), .snd (.snd (.snd (V 0)))]

def applyPlanPTm : Tm :=
  .call E5C3.fApplyPlan
    [.fst (V 0), .fst (.snd (V 0)), .fst (.snd (.snd (V 0))), .fst (.snd (.snd (.snd (V 0)))),
     .fst (.snd (.snd (.snd (.snd (V 0))))), .snd (.snd (.snd (.snd (.snd (V 0)))))]

def mergeRealPTm : Tm :=
  .call E5D.fMergeReal [.fst (V 0), .fst (.snd (V 0)), .fst (.snd (.snd (V 0))), .snd (.snd (.snd (V 0)))]

def realIntroPTm : Tm :=
  .call E5R.fRealIntro
    [.fst (V 0), .fst (.snd (V 0)), .fst (.snd (.snd (V 0))), .fst (.snd (.snd (.snd (V 0)))),
     .fst (.snd (.snd (.snd (.snd (V 0))))), .fst (.snd (.snd (.snd (.snd (.snd (V 0)))))),
     .snd (.snd (.snd (.snd (.snd (.snd (V 0))))))]

def realJoinPTm : Tm :=
  .call E5D.fRealJoin
    [.fst (V 0), .fst (.snd (V 0)), .fst (.snd (.snd (V 0))), .fst (.snd (.snd (.snd (V 0)))),
     .snd (.snd (.snd (.snd (V 0))))]

def tbl : ℕ → Option Tm := fun f =>
  match f with
  | 530 => some analyzePTm | 531 => some cutAtPTm | 532 => some applyPlanPTm | 533 => some mergeRealPTm
  | 534 => some realIntroPTm | 535 => some realJoinPTm | _ => none

def Δ : ℕ → Option Tm := layerΔ E5D.Δ 530 tbl

/-! ## costs -/

/-! ## the `Embeds` statements -/

end E5W

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E5Tbl` -/

/-!
# E5: the table `e5Tbl` (ids `448 … 535`) and its assembly

`e5Tbl : ℕ → Option Tm` is the union of the layer tables `E5A … E5W` (disjoint ids), `e5Δ = layerΔ e1Δ 448 e5Tbl`
(the E1 functions are contained in it: E5 calls `typical`, `witnesses`, `findPath`).  `E5W.Δ = e5Δ` (`e5_eq`).

**How the assembler uses it.**  Let `T` be the assembled table (`layerΔ Lib.Δ 128 T` the assembled Δ).  If `e1Tbl ⊑ T` and
`e5Tbl ⊑ T` then `e5Δ ⊑ layerΔ Lib.Δ 128 T` (`ext_asm`; `ext_orElse_left/right` for the two usual shapes of `T`), and every
theorem `embeds_* : … Δ' …` of `E5W`, stated for `Δ' ⊒ E5W.Δ`, applies to `Δ' := layerΔ Lib.Δ 128 T`.  External functions:
`CT.norm` (id `E5.idNorm = 166`), `decide (key S a ≤ key S b)` (`E5.idKeyLe = 162`), `CT.domCB` (`E5.idDomC = 181`),
`CT.joinC` (`E5.idJoinC = 177`) come from E2, `CT.introPlans` from E3 (its id is `ExtIP.ip`); they are hypotheses
(`Ext5`, `ExtJ`, `ExtIP` of `E5Ext`).
-/

/-! ### `Lax689794Proofs.Fun.E5Inst` -/

/-!
# E5: discharging the external hypotheses from the theorems of E2 and E3

`E5Ext` states what E5 needs from `norm`, `key`, `domCB`, `joinC` (E2) and `introPlans` (E3) as hypothesis records.  Here they
are *instantiated* by the proved theorems `E2.norm_runs_e12`, `E2.keyLe_runs`, `E2.domC_runs_e12`, `E2.joinC_runs_e12`,
`E3C.introPlans_runs` (with abstract costs equal to the thresholds of those theorems, so that the `Runs` facts are
`Runs.mono`-weakened).  Nothing of E5 depends on this file: it is the glue for the assembler.

* `ext5_e2 L` : `Ext5 Δ'` for every `Δ'` containing `e2Δ 152` and `e1Δ`; `Ext5.PD s a b := RB s L a ∧ RB s L b`
  (run sequences of length `≤ L`).
* `extJ_e2` : `ExtJ Δ'` (`PJ kmax a b := ∃ B0, a.Wf B0 kmax ∧ b.Wf B0 kmax`).
* `extIP_e3 …` : `ExtIP Δ'` (`ip = 325`) from `E3C.introPlans_runs`, for the parameters of that theorem.
-/

/-! ## a worked assembly: E1 + E2 + E3 + E5 -/

end SourceModule73

-- Lax689794Proofs.Fun.E6bRun
section SourceModule74

/-! ### `Lax689794Proofs.Fun.E4Steps` -/

/-!
# the three table steps, with abstract size parameters

`forgetTable_runs`, `introTable_runs`, `joinTable_runs`: the cost is stated in terms of bounds on the input list
(`L` = length, `s` = size of every entry) and on the intermediate list; `E4Tables` instantiates them with the P1 bounds.
-/

/-! ### `Lax689794Proofs.Fun.E4Arith` -/

section

set_option linter.unusedSectionVars false

/-!
# the arithmetic of the per-node cost bound

`cnode M k = (M+1)^15 · 2^(4000 (k+2)^3)`.  With `Y = (k+2)^3 ≥ 8` every polynomial factor `128 Y + 1`, every numeral
constant and every quantity `L = 2^(a Y)` is a power of two, so each node bound is a chain of `2^_ ≤ 2^_`.
All lemmas are stated for an abstract `Y ≥ 8` (the exponent shapes are the ones the P1 bounds have).
-/

namespace Lax689794Proofs.Fun

namespace E4

/-- the bound on the cost of the per-node work -/
def cnode (M k : ℕ) : ℕ := (M + 1) ^ 15 * 2 ^ (4000 * (k + 2) ^ 3)

/-! ### forget node -/

/-! ### intro node -/

/-! ### join node -/

/-! ### the same bounds in terms of the step-cost functions -/

end E4

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E4Asm` -/

/-!
# E4 (3b): the three recursion steps of `fTables`, with the callee facts as hypotheses

Small contexts (no numerics), so that `ev_run` and its `simp` side goals are fast.
-/

/-! ### `Lax689794Proofs.Fun.E4Tables` -/

/-!
# `tables` as an F-function (recursion over the nice tree), with the closed-form cost

`tables_runs`: for a good nice tree of width `≤ k + 1` whose size / labels are `≤ M`, on a graph word of length `≤ M`,
the function `fTables` computes `tables (adjOfWord x) k nt` within `nt.size · cnode M k` steps, where
`cnode M k = (M+1)^15 · 2^(4000 (k+2)^3)`.
-/

/-! ### isolated numerics -/

/-! ### `Lax689794Proofs.Fun.E4` -/

section

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

namespace Lax689794Proofs.Fun

namespace E4

open ToVal Lib1 Lax689794Proofs.Chars Lax689794Proofs.Trees CT

def ntOk (x : List ℕ) (k : ℕ) (nt : NT) : Prop := nt.Good (adjOfWord x) ∧ nt.toRT.Width (k + 1)

end E4

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E4Assembly` -/

/-!
# E4: the worked assembly with E1 + E2 + E3 + E4 — `tables` in the union table

`asm4Tbl = e1Tbl ∪ e2Tbl 152 ∪ e3Tbl ∪ e4Tbl` (ids `128 … 157`, `160 … 182`, `256 … 332`, `384 … 396`) and
`asm4Δ = layerΔ Lib.Δ 128 asm4Tbl`.  The assembler that also adds E5/E6 takes any table `tbl'` with
`E3.asmTbl ⊑ tbl'` and `e4Tbl ⊑ tbl'` (e.g. `orElseΔ asm4Tbl e5Tbl`) and gets `Ext4 (layerΔ Lib.Δ 128 tbl')` from
`Ext4.of_tbl`; then `E_tables` (and every other E4 theorem) holds in `layerΔ Lib.Δ 128 tbl'`.
-/

/-! ### `Lax689794Proofs.Fun.E6bFind` -/

/-!
# `findSome?` with the cost of the *examined prefix* only

`Lib4.findSome_runs` charges every element of the list.  `extract` searches the tables with `findSome?` and each
successful candidate performs a *recursive extraction*, so charging all successful candidates would multiply the
cost by the table length at every level.  Here: `prefixSome f l` is the list of examined elements (up to and including the
first `some`), and `findSome_first_runs` charges `Cn` per non-hit and `Ch` once, for the hit only.
-/

/-! ### `Lax689794Proofs.Fun.E6bDefs` -/

section

/-!
# the table `e6bTbl` (ids `704 … 767`) — `extract`

`extract adj k nt target` (`Chars/Alg.lean`) searches with `findSome?`; here it is the recursive F-function `fExtract`.

| id | function | arguments |
|---|---|---|
| 704 `fExtract` | `extract (adjOfWord x) k nt target` (an `Option RT`) | `[x, k, nt, target]` |
| 705 `fFgCand` | forget candidate `cq ↦ if forgetC y cq = target then extract c cq else none` | `[(x,k,y,c,target), cq]` |
| 706 `fInCand` | introduce candidate (`realIntro` after a successful recursive extraction) | `[((k+1,v,N),x,k,c,bag,target), cq]` |
| 707 `fJnOuter` | join outer candidate `ca ↦ Tb.findSome? (inner ca)` | `[((x,k,a,b,bag,target), Tb), ca]` |
| 708 `fJnInner` | join inner candidate | `[(ca,x,k,a,b,bag,target), cb]` |
| 709 `fExtractUn` | packed `fExtract` | `[(x, k, nt, target)]` |
| 710 `fExtractFirst` | `match tables … with [] => none | c :: _ => extract … c` (the extraction step of `improveC`) | `[x, k, nt]` |

The tables are computed once per node (`fTables`, E4); `bag`, `nbrs` once per node; the candidates run over the table.
-/

namespace Lax689794Proofs.Fun

namespace E6b

open Lib1

abbrev fExtract : ℕ := 704

abbrev fFgCand : ℕ := 705

abbrev fInCand : ℕ := 706

abbrev fJnOuter : ℕ := 707

abbrev fJnInner : ℕ := 708

abbrev fExtractFirst : ℕ := 710

/-- `snd` applied `n` times -/
def sndN : ℕ → Tm → Tm
  | 0, t => t
  | n + 1, t => .snd (sndN n t)

/-- the `i`-th (not last) component of a right-nested tuple -/
def comp (i : ℕ) (t : Tm) : Tm := .fst (sndN i t)

/-- the option `some (RT.node ∅ [])` -/
def leafTm : Tm := .cons (.lit 1) (.cons (.lit 0) (.lit 0))

/-- forget candidate: environment `[ctx, cq]`, `ctx = (x, k, y, c, target)` -/
def fgCandTm : Tm :=
  .ite (.call fEqV [.call E2.fForgetC [comp 2 (V 0), V 1], sndN 4 (V 0)])
    (.call fExtract [comp 0 (V 0), comp 1 (V 0), comp 3 (V 0), V 1])
    (.lit 0)

/-- introduce candidate: environment `[ctx, cq]`, `ctx = ((k+1, v, N), x, k, c, bag, target)` -/
def inCandTm : Tm :=
  .ite (.call fMem [sndN 5 (V 0), .call E4.fIntroCb [comp 0 (V 0), V 1]])
    (.letE (.call fExtract [comp 1 (V 0), comp 2 (V 0), comp 3 (V 0), V 1])
      (.ite (.isNat (V 0)) (.lit 0)
        (.call E5R.fRealIntro [.lit E3C.fIntroPlans, .fst (comp 0 (V 1)), .fst (.snd (comp 0 (V 1))),
          .snd (.snd (comp 0 (V 1))), comp 4 (V 1), .snd (V 0), sndN 5 (V 1)])))
    (.lit 0)

/-- join inner candidate: environment `[ctxN, cb]`, `ctxN = (ca, x, k, a, b, bag, target)` -/
def jnInnerTm : Tm :=
  .ite (.call fMem [sndN 6 (V 0), .call E4.fJoinInner [.cons (.add (comp 2 (V 0)) (.lit 1)) (comp 0 (V 0)), V 1]])
    (.letE (.call fExtract [comp 1 (V 0), comp 2 (V 0), comp 3 (V 0), comp 0 (V 0)])
      (.ite (.isNat (V 0)) (.lit 0)
        (.letE (.call fExtract [comp 1 (V 1), comp 2 (V 1), comp 4 (V 1), V 2])
          (.ite (.isNat (V 0)) (.lit 0)
            (.call E5D.fRealJoin [.add (comp 2 (V 2)) (.lit 1), comp 5 (V 2), .snd (V 1), .snd (V 0),
              sndN 6 (V 2)])))))
    (.lit 0)

/-- join outer candidate: environment `[ctxO, ca]`, `ctxO = (ctxJ, Tb)`, `ctxJ = (x, k, a, b, bag, target)` -/
def jnOuterTm : Tm :=
  .call Lib4.fFindSome [.lit fJnInner, .cons (V 1) (.fst (V 0)), .snd (V 0)]

/-- `extract`: environment `[x, k, nt, target]` -/
def extractTm : Tm :=
  .ite (.isNat (V 2)) leafTm
    (.ite (.eq (.fst (V 2)) (.lit 1))
      (.letE (.call E4.fTables [V 0, V 1, .snd (.snd (V 2))])
        (.letE (.call E4.fNtBag [.snd (.snd (V 3))])
          (.letE (.call E4.fNbrs [V 2, .fst (.snd (V 4)), V 0])
            (.call Lib4.fFindSome [.lit fInCand,
              .cons (.cons (.add (V 4) (.lit 1)) (.cons (.fst (.snd (V 5))) (V 0)))
                (.cons (V 3) (.cons (V 4) (.cons (.snd (.snd (V 5))) (.cons (V 1) (V 6))))), V 2]))))
      (.ite (.eq (.fst (V 2)) (.lit 2))
        (.letE (.call E4.fTables [V 0, V 1, .snd (.snd (V 2))])
          (.call Lib4.fFindSome [.lit fFgCand,
            .cons (V 1) (.cons (V 2) (.cons (.fst (.snd (V 3))) (.cons (.snd (.snd (V 3))) (V 4)))), V 0]))
        (.letE (.call E4.fTables [V 0, V 1, .fst (.snd (V 2))])
          (.letE (.call E4.fTables [V 1, V 2, .snd (.snd (V 3))])
            (.letE (.call E4.fNtBag [.fst (.snd (V 4))])
              (.call Lib4.fFindSome [.lit fJnOuter,
                .cons (.cons (V 3) (.cons (V 4) (.cons (.fst (.snd (V 5))) (.cons (.snd (.snd (V 5)))
                  (.cons (V 0) (V 6)))))) (V 1), V 2]))))))

def extractUnTm : Tm :=
  .call fExtract [.fst (V 0), .fst (.snd (V 0)), .fst (.snd (.snd (V 0))), .snd (.snd (.snd (V 0)))]

def extractFirstTm : Tm :=
  .letE (.call E4.fTables [V 0, V 1, V 2])
    (.ite (.isNat (V 0)) (.lit 0) (.call fExtract [V 1, V 2, V 3, .fst (V 0)]))

/-- the functions of E6b: ids `704 … 767` -/
def e6bTbl : ℕ → Option Tm := fun f =>
  match f with
  | 704 => some extractTm | 705 => some fgCandTm | 706 => some inCandTm | 707 => some jnOuterTm
  | 708 => some jnInnerTm | 709 => some extractUnTm | 710 => some extractFirstTm
  | _ => none

/-- the E6b layer on top of the library (ids `≥ 128`) -/
def e6bΔ : ℕ → Option Tm := layerΔ Lib.Δ 128 e6bTbl

/-- The hypotheses on a table `Δ'` used by every theorem of E6b: it contains E1–E4 (`Ext4`), the E5 layers
(`E5W.Δ`, which contains `analyze … realJoin`) and the E6b layer. -/
structure Ext6 (Δ' : ℕ → Option Tm) : Prop where
  e4 : E4.Ext4 Δ'
  e5 : E5W.Δ ⊑ Δ'
  e6 : e6bΔ ⊑ Δ'

end E6b

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E6bMerge` -/

/-!
# `realJoin` with the target-sequence length as a separate parameter

**Why this file exists.**  the original (unprimed, now removed) `mergeAR_runs` of `E5D` bounded the cost of one `findPath` call by `fpBound s L`, which contains
`3^(2(L+L)+1+s)`: the length `lw` of the *target run sequence* is bounded by the global size bound `s` (`findPathCost_le`,
hypothesis `lw ≤ s`).  For `realJoin` on the trees built by `extract`, `s` must dominate the size of the *real trees*, which
grows with `|nt|`, so that bound is exponential in `|nt|`.  The run sequences of a characteristic of a boundary of `b` vertices
have length `≤ 2 kmax + 1` (`RB`), a bound independent of the tree.  Here: `fpBound'` with `3^(2(L+L)+1+Ly)`, and the
three statements `mergeAR_runs'`, `mergeKids_runs'`, `mergeReal_runs'`, `realJoin_runs'` re-proved with the extra
hypothesis `RB · Ly` on the target (proofs identical to `E5D`'s; only the `findPath` cost lemma differs).
-/

/-! ### `Lax689794Proofs.Fun.E6bMath1` -/

/-!
# mathematics of the extraction cost analysis, part 1

* `char_wf` : the characteristic of a connected real tree covering the boundary is a well-formed characteristic
  (`Wf B (w+1)`) when the tree has width `w`.  (`extract` calls `realIntro`/`realJoin` on `t.char B` for the *real* trees
  it built, not on table entries, so the size bounds of the tables do not apply to them directly.)
-/

/-! ### `Lax689794Proofs.Fun.E6bMath2` -/

/-!
# mathematics of the extraction cost analysis, part 2

Run sequences of the *un-normalised* results of `introPlans` (the inputs of `norm` and `domCB` in `realIntro`) have entries
`≤ maxEntry t + 1` (a region gets the new vertex) or `≤ b + 1` (a new branch: `M ∪ {v}`), so their run sequences have length
`≤ 2 K + 1`, and the plans themselves have size polynomial in `count t` and `b`.
-/

/-! ### sizes of the plans -/

/-! ### `Lax689794Proofs.Fun.E6bZ` -/

/-!
# the `Z`-calculus

`x ≤ Z^p` bounds: monotone in `p`, closed under `*` (exponents add), `+` (exponent `+1`), `+1`, powers, and multiplication by a
numeral `c ≤ Z`.  Used to bound the polynomial cost functions of E2/E3/E5 (whose arguments are all `≤ Z^p` for the common
ceiling `Z = Zc M k`).
-/

/-! ### the cost functions of E2, E5 -/

/-! ### `Lax689794Proofs.Fun.E6bNum` -/

section

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unusedSimpArgs false

/-!
# the arithmetic of the cost bounds

`Yk k = (k+2)^3`, `Zc M k = (M+1) · 2^(1728 Yk k)`: a *common ceiling*.  Every quantity of the cost analysis is at most
a power of `Zc M k`: `M+1 ≤ Zc`, `2^(1728 Y) ≤ Zc`, `k+2 ≤ Y ≤ 2^Y`, constants `≤ 2^Y` (as `Y ≥ 8`).  The cost functions of
E2/E3/E5 are polynomials in the sizes, so bounding all their arguments by `Zc^a` bounds them by `C · Zc^d`.
-/

namespace Lax689794Proofs.Fun

namespace E6b

open E5R E5D

/-- `(k+2)^3` -/
def Yk (k : ℕ) : ℕ := (k + 2) ^ 3

/-- the common ceiling -/
def Zc (M k : ℕ) : ℕ := (M + 1) * 2 ^ (1728 * Yk k)

/-! ## the parameters of the `realIntro` call -/

/-! ### the basic bounds by powers of `Zc` -/

/-- the exponent of the `realIntro` cost -/
def pRI : ℕ := 40

/-! ## the parameters of the `realJoin` call -/

/-- the exponent of the `realJoin` cost -/
def pRJ : ℕ := 50

end E6b

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E6bRealI` -/

/-!
# `realIntro` on the trees built by `extract`

`realIntro_at`: the F-function `E5R.fRealIntro` computes `realIntro (k+1) v N Bs t0 target` within `Zc^pRI` steps, where
`t0` is a real decomposition returned by the extraction of the child (`PTD adj c k t0`), `Bs = c.bag`.

What is used from the math layer: `PTD adj c k t0` (so `t0.char Bs` is a well-formed characteristic, `char_wf`),
`tables_wf` (the target is well formed), the P1 bounds (`Wf.vsz_le`, `introPlans_length_le`, `introPlans_vsz_le`), the
plan-size and entry bounds of `E6bMath2`, and `ir_aux` (goodness of the un-normalised results, hence of their `norm`).
-/

/-! ### numerical facts about `k` -/

/-! ### the `ExtIP` instance -/

/-! ### the main statement -/

/-! ### `Lax689794Proofs.Fun.E6bRealJ` -/

/-!
# `realJoin` on the trees built by `extract`

`realJoin_at`: `E5D.fRealJoin` computes `realJoin (k+1) a.bag ta tb target` within `Zc^pRJ` steps, where `ta`, `tb` are
real decompositions returned by the extractions of the two children (`PTD`), by `E5D.realJoin_runs'` (the version of
`E5D.realJoin_runs` with the target-sequence length `Ly` as a separate parameter, `E6bMerge`).
-/

/-! ### `Lax689794Proofs.Fun.E6bCand` -/

/-!
# the candidate functions of the searches

Each candidate function (`fFgCand`, `fInCand`, `fJnInner`) is run on one table entry.  *Miss*: the branch condition fails
(cost independent of the recursion, value `none`).  *Hit*: the condition holds; the recursive extraction(s) run (their cost is
a hypothesis) and, for introduce/join, the `realIntro`/`realJoin` call (`E6bRealI`, `E6bRealJ`).
-/

/-! ## introduce candidates -/

/-! ## join candidates (inner) -/

/-! ### `Lax689794Proofs.Fun.E6bAsm` -/

/-!
# the assembly lemmas of `fExtract` (callee facts as hypotheses, small contexts)
-/

/-! ### `Lax689794Proofs.Fun.E6bNum2` -/

section

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unusedSimpArgs false

/-!
# the node costs of `extract`

`Wx M k = Zc M k ^ pX` is the cost bound *per unit of `size²`*: `extract` on a nice tree with `s` nodes costs `≤ s² · Wx M k`.
The non-recursive work of a node is `≤ (its tables) + G`, with `G` from the table lengths (`Nt k = 2^(96 (k+2)^3)`),
the candidate costs (`cFgC`, `cInC`, `cJnC`) and the costs of `realIntro`/`realJoin` (`Zc^pRI`, `Zc^pRJ`).
The three numerical facts `cnode + G ≤ Wx` are the only arithmetic the induction needs.
-/

namespace Lax689794Proofs.Fun

namespace E6b

/-- the exponent of the per-node cost bound -/
def pX : ℕ := 60

/-- the per-node cost bound: `extract` on a nice tree with `s` nodes costs `s² · Wx M k` -/
def Wx (M k : ℕ) : ℕ := Zc M k ^ pX

/-! ### the numerical facts -/

/-! ## the algebra of the recursion `s ↦ s²` -/

end E6b

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E6bMath3` -/

/-!
# the first-hit facts of the extraction (from `extract_all`, `realIntro_spec`, `realJoin_spec`)

The Lean `findSome?` stops at the first candidate for which the branch condition holds *and* the recursive extraction succeeds.
These lemmas say that the second requirement is automatic: whenever the condition holds, the candidate returns `some`.  Hence
in the cost analysis the recursive calls happen for one candidate only (per side).
-/

/-! ### `Lax689794Proofs.Fun.E6bRun` -/

/-!
# `fExtract` computes `extract` — the induction over the nice tree

`extract_runs`: for a good nice tree of width `≤ k+1` (labels and size `≤ M`, `adjOfWord x` symmetric on a set `W` containing
the vertices below `nt`), and every table entry `target`, `fExtract` computes `extract (adjOfWord x) k nt target` within
`nt.size² · Wx M k` steps.

The recursion of the Lean function: one recursive extraction per node (forget/introduce) or per side (join), *for the
first candidate whose branch condition holds*: this candidate always succeeds (`E6bMath3`), so the `findSome?` stops there.
Every other candidate costs `Cn` (condition test only).  Recurrence: `ε(s) ≤ s·cnode + G + ε(s-1)` gives `ε(s) ≤ s²·Wx`.
-/

end SourceModule74

-- Lax689794Proofs.Fun.VMSolveGuard
section SourceModule87

/-! ### `Lax689794Proofs.Fun.VMLoadCode` -/

/-!
# the loaded program — a function-entry table cut off at `N`, and `vm_ram_correct` for it

`vm_ram_correct` (V2) is stated for `mkProg Δ N main k B`, whose entry table `ft f = offset Δ f` is defined for *all*
`f`.  Its `Cst` therefore asks the array `FT` to be correct on the whole range `0 … W`, and `W` is (a multiple of) the
run-time word bound, which is *not* affordable to fill.  The function ids that a run ever calls are all `< N`
(`Δ f = some _`), so nothing is lost by cutting the table: `mkProgF` is `mkProg` with `ft f = 0` for `f ≥ N`, and the
V1/V2 proofs go through verbatim (they only use `Prog.Real` and the stub).  Here the two theorems are re-stated for it.
-/

/-! ### `Lax689794Proofs.Fun.VMLoadStore` -/

/-!
# straight-line stores — the loader of a *fixed* list of constants

`storeSeq a i l` is the command `a[i] := l₀; a[i+1] := l₁; …` (one `store` of two literals per element, a
right-nested `seq`; **never** simplified as a whole: every statement below is proved by induction on the list).
It loads the code arrays `OP`, `OA` and the function table `FT`.
-/

/-! ### `Lax689794Proofs.Fun.VMLoadRead` -/

/-!
# reading the input word into the heap array `HA`

The tape is the raw word `x` (no length prefix; IMP+ has no end-of-input test).  `rdOne` reads one entry `v`, stores it
at `HA[i]`, keeps the running maximum `M`, and bumps `i`; `rdLoop` repeats it while `i < tot`.
-/

/-! ## The header: `n` is the first entry; the reader then knows how many entries the graph part has -/

/-! ## The two input formats -/

/-! ### `Lax689794Proofs.Fun.VMLoadK` -/

section

/-!
# the cost bound `K` and the tag bound `B` as IMP+ expressions

The loader cannot receive `Bv` or `K` from outside: the program is fixed before them.  What it *can* do is compute them
from the input, when they are given by a closed formula.  The interface of `compile_solves` therefore fixes

    `K x = c₀ · 2^(c₁ · kw³) · (|x| + c₂)^c₃`     (`KP.k`),     `B x = (maxEntry x + K x + 2)² + 1`     (`bexp`)

with `kw` the parameter entry of the word (`k` or `l`), and the loader evaluates both by a straight-line command:
`kw³` and the exponent by multiplications, `2^e` by one `shiftl`, the power `(|x|+c₂)^c₃` by `c₃` multiplications.
-/

namespace Lax689794Proofs.Fun.VM.Ram

open Lax808846Proofs.Imp Lax808846Proofs.Compile Lax808846Proofs.Reasoning

set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- The four constants of the cost formula. -/
structure KP where
  c0 : ℕ
  c1 : ℕ
  c2 : ℕ
  c3 : ℕ

/-- The cost bound `c₀ · 2^(c₁ kw³) · (len + c₂)^c₃`. -/
def KP.k (p : KP) (len kw : ℕ) : ℕ := p.c0 * 2 ^ (p.c1 * kw ^ 3) * (len + p.c2) ^ p.c3

/-- The tag bound: strictly above `(M + K + 2)²`, where `M` bounds the input entries. -/
def bexp (M K : ℕ) : ℕ := (M + K + 2) ^ 2 + 1

end Lax689794Proofs.Fun.VM.Ram

end

/-! ### `Lax689794Proofs.Fun.VMLoadSetup` -/

/-!
# the second heap array `HB` and the initial scalars

After reading, `HA[j] = x_j`.  The heap of the input list `x₀ :: x₁ :: … :: xₙ₋₁ :: nil` is laid out *forwards*: cell `j` is
`(x_j, B + j + 1)` for `j + 1 < n` and `(x_{n-1}, 0)` for the last one, root `B` (cell `0`).  `hbLoop` fills `HB[j] := B + j + 1`
for `j < n - 1` (the last cell keeps `HB = 0`, the empty list), and `setupCom` sets `sp hp run` and `STK[0] := B`.
-/

/-! ## The initial scalars -/

/-! ## The heap of the input list -/

/-! ### `Lax689794Proofs.Fun.VMLoadInit` -/

/-!
# the loaded environment represents the initial VM configuration

`Loaded` collects the facts the loader leaves in the environment (scalars, and each array as a named function `arrOf`);
`abs_of_loaded` and `cst_of_loaded` turn them into the two hypotheses of `vm_ram_correctF`:
`Abs ⟨0, [Bv], [], heapOf x Bv⟩ σ` (via `Abs.init`) and `Cst (mkProgF …) W Bi σ` (via `Cst.of_arrays`).
-/

/-! ## The code lists -/

/-! ## The loaded environment -/

/-! ### `Lax689794Proofs.Fun.VMSolveWrite` -/

/-!
# the writer — emit the output list from the final heap

After the VM has halted, `STK[0]` holds a word `w` with `Rep B H' w (listVal out)`.  The writer walks the list:
`while B - 1 < w do write HA[w - B]; w := HB[w - B]` (`B - 1 < w` is `w ≥ B`, i.e. `w` is a pointer, since `1 ≤ B`).
Its cost is linear in `|out|`; the caller must charge `|out|` (a value's tree size is not bounded by the derivation cost).
-/

/-! ### `Lax689794Proofs.Fun.VMSolveDefs` -/

section

/-!
# the whole program `solveCom`, its layout, and the numeric quantities

`solveCom Δ N main fmt p` is the single IMP+ command of `compile_solves`:

    read the word into the heap array · compute `K`, `B` · fill `HB` · initial scalars · load `OP`, `OA`, `FT`
    · `vmLoop` · write the output list.

Numeric quantities (all functions of the input `x` and of the fixed data `Δ N main fmt p`):

* `Kx p fmt x = c₀ · 2^(c₁ kw³) · (|x| + c₂)^c₃` — the cost bound of the functional run (`kw = fmt.kw x`, the entry `k`/`l`);
* `Bx p fmt x = (maxEntry x + Kx + 2)² + 1` — the tag bound of the VM;
* `kappa Δ N main p` — the constant, `1000 ·` (program length + table size + largest operand + largest table entry
  + `c₀ + c₁ + c₂` + size of `kE` + 1);
* the IMP+ value bound `Bimp = 2 Bx + 4 (Kx + |x| + 8) + kappa`, the word bound `Wx`, the array length `Wx + 1`.
-/

namespace Lax689794Proofs.Fun.Load

open Lax808846Proofs.Imp Lax808846Proofs.Compile Lax808846Proofs.Reasoning Lax689794Proofs.Fun.VM Lax689794Proofs.Fun.VM.Ram

set_option genSizeOfSpec false in
/-- The input formats: `g ++ [k]` and `g ++ [k, l] ++ D` (`g = n :: n²` adjacency entries, `D = d :: 3d` entries). -/
inductive Fmt where
  | graphK
  | graphKLD
  deriving DecidableEq

/-- Position of the parameter entry: `k` (last entry) for `graphK`, `l` for `graphKLD`, relative to `n²`. -/
def Fmt.off : Fmt → ℕ
  | .graphK => 1
  | .graphKLD => 2

/-- The parameter entry of the word (`k`, resp. `l`). -/
def Fmt.kw (fmt : Fmt) (x : List ℕ) : ℕ := x.getD (x.getD 0 0 * x.getD 0 0 + fmt.off) 0

/-- The largest entry of a word. -/
def maxEntry (x : List ℕ) : ℕ := x.foldr max 0

/-- The cost bound. -/
def Kx (p : KP) (fmt : Fmt) (x : List ℕ) : ℕ := p.k x.length (fmt.kw x)

/-- The tag bound of the VM. -/
def Bx (p : KP) (fmt : Fmt) (x : List ℕ) : ℕ := bexp (maxEntry x) (Kx p fmt x)

/-! ## The constants of the program -/

/-! ## The program -/

/-! ## Compilability -/

end Lax689794Proofs.Fun.Load

end

/-! ### `Lax689794Proofs.Fun.VMSolvePhases` -/

/-!
# the phases of `solveCom` on the input `x`, with frames

`read_phase`, and the numeric facts about `Bimp` that all phases share.
-/

/-! ## Numeric facts -/

/-! ## The read phase -/

/-! ## Cost and word arithmetic (isolated) -/

/-! ### `Lax689794Proofs.Fun.VMSolveRun` -/

/-!
# `solve_run` — the whole program on one input

From the initial environment `initEnv (fun _ => Wx + 1) x` the command `solveCom` runs, within `Cimp`, with every value
below `Bimp`, to an environment whose output tape is `y`, provided the functional run `Runs Δ (Bx x) main [toVal x] (toVal y) (Kx x)`
exists and `|y| ≤ Kx x`.
-/

/-! ### `Lax689794Proofs.Fun.VMSolve` -/

/-! ### `Lax689794Proofs.Fun.VMSolveGuard` -/

/-!
# `fits_of_guard` — the word-length guard of the concept implies `Layout.FitsWords`

The concept's guard is `∀ v ∈ x, c · 2^(c e³) · (|x| + v + 1)^c ≤ 2^W`.  For the layout `Ly` (its span is
`temps + 2 + #scalars + #arrays · B`) and `Bfun c' e x = c' · 2^(c' e³) · (|x| + maxEntry x + 1)^c'` the fitting condition
`1 < B`, `B ≤ 2^W`, `span B ≤ 2^W` follows once `c ≥ (temps + 2 + #scalars + #arrays) · c'`.
-/

end SourceModule87

-- Lax689794Proofs.Fun.Final
section SourceModule88

/-! ### `Lax689794Proofs.Fun.E6bFinal` -/

section

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

set_option maxRecDepth 100000

set_option maxHeartbeats 1000000

namespace Lax689794Proofs.Fun

namespace E6b

open ToVal Lax689794Proofs.Seq Lax689794Proofs.Chars Lax689794Proofs.Trees CT

open E4 (adjOfWord nOfWord ntOk)

/-- `extract` followed by nothing: the first table entry (`improveC`'s call) -/
def extractFirst (adj : Adj) (k : ℕ) (nt : NT) : Option RT :=
  match tables adj k nt with
  | [] => none
  | c :: _ => extract adj k nt c

/-- the side conditions of the extraction: `ntOk`, a symmetric set `W` above the vertices of `nt` -/
def ExtOk (x : List ℕ) (k : ℕ) (nt : NT) : Prop :=
  ntOk x k nt ∧ ∃ W : Finset ℕ, (adjOfWord x).SymmOn W ∧ nt.under ⊆ W

end E6b

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E6bAssembly` -/

/-!
# the worked assembly with E1 + E2 + E3 + E4 + E5 + E6b — `extract` in the union table

`asm6Tbl = e1Tbl ∪ e2Tbl 152 ∪ e3Tbl ∪ e4Tbl ∪ e5Tbl ∪ e6bTbl` (ids `128 … 157`, `160 … 182`, `256 … 332`, `384 … 396`,
`448 … 535`, `704 … 710`), `asm6Δ = layerΔ Lib.Δ 128 asm6Tbl`.

**How the assembler references the table.**  It needs, for its own table `T` (e.g. the union that also contains E6a's
`640 … 703`), the four inclusions `E3.asmTbl ⊑ T`, `E4.e4Tbl ⊑ T`, `E5Tbl.e5Tbl ⊑ T`, `E6b.e6bTbl ⊑ T`; then
`Ext6.of_tbl … : Ext6 (layerΔ Lib.Δ 128 T)` and every theorem of `E6bFinal` (`embeds_extract`, `E_extract`,
`extractFirst_runs`) applies to `Δ' := layerΔ Lib.Δ 128 T`.  The entry points are `fExtractUn = 709` (packed argument) and
`fExtract = 704`, `fExtractFirst = 710`.
-/

/-! ### `Lax689794Proofs.Fun.E6aDefs` -/

/-!
# the table `e6aTbl` (ids `640 … 703`) — `compress`, `niceOf`, `NT.addEverywhere`, `NT.encode` as F-functions

The functions use only the library (`Lib.Δ`); `e6aΔ = layerΔ Lib.Δ 128 e6aTbl` and every theorem is stated for an arbitrary
`Δ'` with `e6aΔ ⊑ Δ'`.

| id | function | arguments |
|---|---|---|
| 640 `fFlatKids` | `flatKids` | `[X, L]` |
| 641 `fCompress` | `compress` | `[t]` |
| 642 `fCompressC` | `compress` (`map` callee) | `[ctx, t]` |
| 643 `fBagNT` | `NT.bag` | `[nt]` |
| 644 `fIntroMany` | `introMany` | `[l, t]` |
| 645 `fForgetMany` | `forgetMany` | `[l, t]` |
| 646 `fConv` | `conv` | `[X, t]` |
| 647 `fConvNice` | `conv X (niceOf k)` (`map` callee) | `[X, k]` |
| 648 `fJoinFold` | `ts.foldl NT.join t` | `[ts, t]` |
| 649 `fNiceOf` | `niceOf` | `[t]` |
| 650 `fAddEv` | `NT.addEverywhere` | `[v, nt]` |
| 651 `fAddEvP` | `NT.addEverywhere` (tuple argument) | `[(v, nt)]` |
| 652 `fRecs` | `NT.recs` | `[b, nt]` |
| 653 `fTriple` | `[r.1, r.2.1, r.2.2]` (`flatMap` callee) | `[ctx, r]` |
| 654 `fEncode` | `NT.encode` | `[nt]` |
-/

/-! ### `Lax689794Proofs.Fun.E6aCompress` -/

/-!
# `compress` (with `flatKids`)

* `flatKids_runs` : cost `100 (s+1) · sz L` for `sz X ≤ s`;
* `compress_runs` : cost `200 (s+1)² · wt t` (`wt t = 2 size t − 1`) for `sz t ≤ s`;
* `embeds_compress` : `Embeds … fCompress … compress (400 (sz t + sz (compress t) + 1)³)`.
-/

/-! ## sizes -/

/-! ## the potential `wt t = 2 · size t − 1` -/

/-! ## `flatKids` -/

/-! ### `Lax689794Proofs.Fun.E6aNice` -/

/-!
# the building blocks of `niceOf` — `NT.bag`, `introMany`, `forgetMany`, `conv`, the join fold
-/

/-! ### `Lax689794Proofs.Fun.E6aEnc` -/

/-! ### `Lax689794Proofs.Fun.E6aTop` -/

/-!
# `Embeds` for `niceOf`
-/

/-! ### `Lax689794Proofs.Fun.E6aTbl` -/

/-!
# the assembly interface and a worked union table E1 + E2 + E3 + E5 + E6a

**How the assembler references the table.**  `E6a.e6aTbl : ℕ → Option Tm` (ids `640 … 654`, all `≥ 128`).  Let `T` be the
assembled table (`layerΔ Lib.Δ 128 T` the assembled Δ).  If `E6a.e6aTbl ⊑ T` then `E6a.e6aΔ ⊑ layerΔ Lib.Δ 128 T`
(`ext_asm`) and every theorem of E6a (stated for an arbitrary `Δ'` with `hΔ : e6aΔ ⊑ Δ'`) applies to `Δ' := layerΔ Lib.Δ 128 T`.
Disjointness with another table is `e6aTbl_range` (`640 ≤ f < 655`).  The E6a functions call **only** the library
(no E1–E5 function), so no `Ext5/ExtJ/ExtIP`-style hypotheses are needed.

The worked example is `asm6Tbl = asm5Tbl ∪ e6aTbl` (`asm5Tbl` of `E5Inst` = E1 ∪ E2 ∪ E3 ∪ E5).
-/

/-! ### `Lax689794Proofs.Fun.A1Defs` -/

/-!
# the top-level table `a1Tbl` (ids `768 … 799`) and the final union table

| id | function | arguments |
|---|---|---|
| 768 `fImproveC` | `improveC (adjOfWord x) k nt` (an `Option NT`) | `[x, k, nt]` |
| 769 `fLoop` | `loopC (adjOfWord x) k j m t` for `j + m = n` (the round loop; `m = n - j` is decided by `j = n`) | `[x, k, n, j, t]` |
| 770 `fMain` | `outWord x` | `[x]` |

`finalTbl = (E1–E6b) ∪ e6aTbl ∪ a1Tbl`, `finalΔ = layerΔ Lib.Δ 128 finalTbl`.
-/

/-! ## the union table -/

/-! ### `Lax689794Proofs.Fun.A1Imp` -/

/-!
# `improveC` as an F-function

`improveC adj k nt = (extractFirst adj k nt).map (niceOf ∘ compress)` and the run of `fImproveC` on the input
`(x, k, nt)`; cost `cIC M k` for every `M ≥ |x|, sz nt, mx nt`.

Preconditions: `ExtOk x k nt` (Good, width `k + 1`, `adjOfWord x` symmetric on a set containing the vertices of `nt`).
-/

/-! ### `Lax689794Proofs.Fun.A1Loop` -/

/-!
# the round loop

`loopC adj k j m t` runs the `m` rounds `j, j+1, …, j+m-1` from the nice tree `t` (of `range j`);
`decomposeC adj k (j + m) = loopC adj k j m t` when `decomposeC adj k j = some t`.

`loop_runs`: for `j + m = n` the F-function `fLoop` evaluates `[x, k, n, j, t]` to `loopC …`
within `m · cRound M k + 10` steps.  The per-round preconditions come from the math layer:
* `addEverywhere_isNiceTD` (round `j`: `range j ↦ range (j+1)`, width `k ↦ k+1`, needs `j ∉ range j`);
* `good_of_isNiceTD`, `IsNiceTD.2.2` (Width) ⇒ `ntOk`; `symmOn` on `range n` and `under = range (j+1) ⊆ range n` ⇒ `ExtOk`;
* `size_addEverywhere_le`, `sz_nt_le_size`, the invariant `size ≤ (j+2)²` (`improveC_correct`) ⇒ `sz a ≤ M`;
* `mx_nt_le_of_wf` (`Wf` from `IsNiceTD`, vertices `< n`) ⇒ `mx a ≤ n + 3`.
-/

/-! ## the math side -/

/-! ## the run -/

/-! ### `Lax689794Proofs.Fun.A2Stmt` -/

section

/-!
# The shared statement between the assembly A1 and the concept statements A2/A3

`DecompRun` is what the top-level functional program must deliver (A1 proves it); the two concept statements
`niceDecomposition_computable` and `improveDecomposition` are derived from it through the compiler
(`Load.compile_computes`) by A2 and A3 without looking at the program.
-/

namespace Lax689794Proofs.Fun.A2

open Lax689794Proofs.Fun Lax689794Proofs.Fun.Load Lax689794Proofs.Fun.VM.Ram Lax689794.GraphWords ToVal

/-- The output word of the exact algorithm on the input word `g ++ [k]` (P0's `decomposeC` with the
adjacency read off the word). -/
def outWord (x : List ℕ) : List ℕ :=
  match Lax689794Proofs.Chars.decomposeC (E4.adjOfWord x) (Fmt.graphK.kw x) (x.getD 0 0) with
  | none => [0]
  | some t => 1 :: t.encode

/-- The admissible inputs: the word of a graph followed by `k`. -/
def D2 : Set (List ℕ) :=
  {x | ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (g : List ℕ) (k : ℕ), x = g ++ [k] ∧ EncodesGraph g G}

/-- The cost parameters of the top-level run: `K x = C · 2^(C·k³) · (|x|+1)^C`. -/
def pC (C : ℕ) : KP := ⟨C, C, 1, C⟩

/-- **What A1 proves.**  One function table `Δ` (finite: ids `< N`), one entry `main` and one constant `C` such that on every
admissible input the entry evaluates `[toVal x]` to `toVal (outWord x)` within `K x` steps at the tag bound `Bx`,
and the output is no longer than `K x`. -/
def DecompRun : Prop :=
  ∃ (Δ : ℕ → Option Tm) (N main C : ℕ), 1 ≤ C ∧ (∀ f, N ≤ f → Δ f = none) ∧
    ∀ x ∈ D2, Runs Δ (Bx (pC C) Fmt.graphK x) main [toVal x] (toVal (outWord x)) (Kx (pC C) Fmt.graphK x) ∧
      (outWord x).length ≤ Kx (pC C) Fmt.graphK x

end Lax689794Proofs.Fun.A2

end

/-! ### `Lax689794Proofs.Fun.A1Main` -/

/-!
# the entry `fMain`

`fMain [x] = outWord x` : read `n = x[0]`, `k = x[n²+1]`, run the `n` rounds from the empty tree, print `1 :: encode t` or `[0]`.
The correctness of the output (`outWord`) is *by definition* the value of `decomposeC` (the math layer proves that this
is a nice decomposition); this file only proves that the machine computes that value.
-/

/-! ### `Lax689794Proofs.Fun.A1Arith` -/

/-!
# the arithmetic of the total cost

All constants are treated symbolically: `C = 2^E` with `E` an arbitrary natural `≥ 829723`; nothing is ever evaluated.

* `cIC_le`    : `cIC M k ≤ 2^33 · (M+2)^62 · 2^(103680 (k+2)^3)`;
* `cMain_le`  : for `M = 8 (|x|+1)²`, `|x| = n² + 2`: `cMain n |x| M k + 3 ≤ K x` with `K x = C · 2^(C k³) · (|x|+1)^C`.
-/

/-! ### `Lax689794Proofs.Fun.A1Final` -/

/-!
# `decompose_run : A2.DecompRun`

The table `finalΔ` (ids `< 800`, `A1Defs`), the entry `fMain = 770` and `C = 2^E` (`E` an abstract natural `≥ 829723`).
For `x = g ++ [k]` with `g` the word of a graph on `Fin n`: `|x| = n² + 2`, `x[0] = n`, `x[n²+1] = k`, the adjacency read
off the word is the graph's (symmetric on `range n`), and `main_runs` (A1Main) with `M = 8 (|x|+1)²`, `Mv = maxEntry x + 3`
gives the run within `cMain`, which `cMain_le` (A1Arith) bounds by `K x - 3`.
-/

/-! ## the admissible inputs -/

/-! ## the theorem -/

/-! ### `Lax689794Proofs.Fun.A2Corr` -/

/-!
# correctness and arithmetic for `niceDecomposition_computable`

* `outWord_correct`  : the output word of the exact algorithm (`decomposeC`) on `g ++ [k]` is `[0]` when the graph has no tree
  decomposition of width `k` and `1 :: D` with `NiceDecomposition G k D` otherwise (`Wrap/ImproveC.decomposeC_words_final`);
* `kw_graphK`, `fmtLen_graphK` : the format facts about `x = g ++ [k]`;
* `guard_mono`, `time_arith` : the constant chase between the compiler's guard/time (`c₀`, `κ`) and the concept's (`c`).
-/

/-! ### `Lax689794Proofs.Fun.A3Defs` -/

/-!
# the statement `ImproveRun` (the analogue of `A2.DecompRun` for the improvement stage)

The input word of `improveDecomposition` is `x = g ++ [k, l] ++ D` (`g = n :: n²` entries, `D = d :: 3d` entries); it is read off
`x` by the header `n = x[0]`: `k = x[n²+1]`, `l = x[n²+2]`, `D = drop (n²+3) x`.

* `outWord1 x` = `1 :: D` when `l ≤ k` (the decomposition already has width `≤ k`), else `outWord (g ++ [k])`;
* `D1`  : the structurally admissible inputs (a graph word, `k`, `l`, and a word `D` whose length is `1 + 3 · D[0]`);
* `pC1 C` : the cost parameters of the top-level run, `K x = (C + 100) · 2^(C·l³) · (|x|+1)^C`, `l` = the parameter entry.
-/

/-! ### `Lax689794Proofs.Fun.A3Disp` -/

/-!
# the dispatcher term

The table `Δ` delivered by `DecompRun` is abstract (it need not contain the library), so the dispatcher brings its own `take`, `drop`
at fresh ids (`tk`, `dr`), copies of `Lib1.takeTm/dropTm` with the recursive id replaced.

`dispTm tk dr mn` (environment `[x]`):

    n := x[0];  m := n·n + 1;  r := drop m x   (= k :: l :: D);
    if k < l then mn (take (m+1) x) else 1 :: D          (D = tail (tail r))
-/

/-! ### `Lax689794Proofs.Fun.A3Facts` -/

/-!
# the words `x = g ++ [k, l] ++ D`, the output word, and the numeric facts

`facts_*` read `n, k, l, D, g ++ [k]` off `x`; `outWord1_eq` evaluates `outWord1`; `maxEntry_*` and the `Kx`-monotonicity lemmas
compare the two runs (`Bx (pC C) graphK y` of the exact algorithm against `Bx (pC1 C) graphKLD x` of the dispatcher).
-/

/-! ### maximal entries -/

/-! ### `Lax689794Proofs.Fun.A3Run` -/

/-!
# `improveRun_of` — the dispatcher over the exact algorithm's table

`extΔ Δ N main` adds three functions at the fresh ids `N` (dispatcher), `N + 1` (take), `N + 2` (drop) to the table of `DecompRun`
(ids `< N`), and `improveRun_of h : ImproveRun` runs the dispatcher: for `l ≤ k` it answers `1 :: D`, otherwise it calls the
old `main` on the prefix `g ++ [k]` (`take (n² + 2) x`), weakened to the larger tag bound `Bx (pC1 C) graphKLD x`.
-/

/-! ### `Lax689794Proofs.Fun.A2Main` -/

/-!
# `niceDecomposition_computable` from `DecompRun`

`niceDecomposition_computable_of h` is the exact statement of the concept axiom
`Lax689794.Bodlaender.niceDecomposition_computable`, proved from the functional run `h : DecompRun` through the compiler
(`Load.compile_computes`): the program is the compiled one, the constant `c` dominates the compiler's constant `c₀` and
`10 κ (C + 1) + 1`, and the set of admissible inputs handed to the compiler is the singleton `{g ++ [k]}` (the concept's guard
is per input, the compiler's is per set).
-/

/-! ### `Lax689794Proofs.Fun.A3Main` -/

/-!
# `improveDecomposition` from `DecompRun`

* `NiceDecomposition.mono_width` : a nice decomposition of width `l ≤ k` is one of width `k`;
* `improveDecomposition_of h` : the exact statement of the concept axiom `Lax689794.BodlaenderKloks.improveDecomposition`, from
  `improveRun_of h` (the dispatcher) through the compiler `Load.compile_computes` with the format `graphKLD` (parameter entry `l`).

-/

/-! ### `Lax689794Proofs.Fun.Final` -/

/-!
# The two concept statements, proved

`niceDecomposition_computable` (Bodlaender–Kloks, a nice tree decomposition of width at most `k` in time
`c·2^(c·k³)·(|g|+2)^c`) and `improveDecomposition` (Bodlaender–Kloks' improvement step, in time
`c·2^(c·ℓ³)·(|input|+2)^c`), from the exact algorithm.

The algorithm is the vertex-by-vertex wrapper `decomposeC` around Bodlaender–Kloks' dynamic programming over
characteristics of partial decompositions (typical sequences, normal form, introduce/forget/join, extraction of a decomposition
from a table entry).  Its correctness is `Wrap/ImproveC` and `Chars/*`; its running time is obtained by running the
Lean functions themselves on a verified virtual machine for a first-order functional fragment (`Fun/*`), compiled to a word RAM
program by the archive's verified pipeline; the cost analysis is in `Fun/E*` and `Fun/A1*`, the concept-level transfer in `Fun/A2*`, `Fun/A3*`.
-/

end SourceModule88

/-
Source attribution
The treewidth algorithm and its correctness proof are from yuvalyitz/treewidth-lax, commit b6743cf02087f552d8f023581f4718e68c42e444. The word-RAM semantics are from lax-archive/lax-submissions, commit 9394e531cc51cb67a0214bca3f9264dfe97ba5c7, word-ram/. The local streaming header and uniform output bounds extend these sources. Project-local proof tactics have been expanded into ordinary Lean proof steps.


                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/



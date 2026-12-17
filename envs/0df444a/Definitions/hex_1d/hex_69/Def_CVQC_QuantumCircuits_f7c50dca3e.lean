-- Prove2me | Definitions.hex_1d.hex_69.Def_CVQC_QuantumCircuits_f7c50dca3e
-- name    : CVQC_QuantumCircuits_f7c50dca3e
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-17T02:14:03.92802+00:00
-- url     : https://prove2.me/theorems/1d692ea8-b8b5-501c-b7a0-24db0513d5d2
-- title:
--   Brickwork Angle Emission
-- statement:
--   - **Brickwork Angle Emission.** A public row sweep with one programmed neighboring tile. All other rows carry the zero angle of the idle tile.
--   - **Brickwork Tile Emission.** The angles of one scheduled pair of strips. Four columns carry the programmed tile, and four carry the other parity's idle strip.
--   - **Brickwork Fixed Gate Slots.** An absent native gate occupies the same public geometry as an active gate. The code is padded independently at every slot, so changing a secret phase cannot move any following gate.
--   - **Brickwork Tile Bank.** One tile and its actual upper row in the alternating schedule.
--
--   The corresponding formal source files are [Lem_QSampVerif_BrickworkAngleEmission](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_BrickworkAngleEmission.lean), [Lem_QSampVerif_BrickworkTileEmission](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_BrickworkTileEmission.lean), [Lem_QSampVerif_BrickworkFixedGateSlots](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_BrickworkFixedGateSlots.lean), [Lem_QSampVerif_BrickworkTileBank](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_BrickworkTileBank.lean), [Lem_QSampVerif_BrickworkGatePlacements](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_BrickworkGatePlacements.lean), [Lem_QSampVerif_BrickworkPermutationSlots](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_BrickworkPermutationSlots.lean), [Lem_QSampVerif_BrickworkGatePlacementProgram](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_BrickworkGatePlacementProgram.lean), [Lem_QSampVerif_BrickworkNativeSlotEncoding](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_BrickworkNativeSlotEncoding.lean), [Lem_QSampVerif_BrickworkSecretSwapProgram](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_BrickworkSecretSwapProgram.lean), [Lem_QSampVerif_BrickworkGateSlotProgram](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_BrickworkGateSlotProgram.lean), [Lem_QSampVerif_FramedListUpdate](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_FramedListUpdate.lean), [Lem_QSampVerif_BrickworkPermutationExecution](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_BrickworkPermutationExecution.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_BrickworkAngleEmission.lean

/-
MIT License

Copyright (c) 2026 Yi Lee

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Definitions.hex_f3.hex_53.Def_CVQC_GraphState_a477dbf934
import Definitions.hex_0d.hex_28.Def_CVQC_QuantumCircuits_9e0cbfc7d6
import Definitions.hex_62.hex_17.Def_CVQC_QuantumCircuits_6d59aec5c0
import Definitions.hex_fd.hex_eb.Def_CVQC_QuantumCircuits_949a55f791
import Definitions.hex_8e.hex_06.Def_CVQC_QuantumCircuits_f14e465ba9
import Definitions.hex_8c.hex_20.Def_CVQC_StatePreparation_bdff5b77db
import Definitions.hex_fb.hex_b0.Def_CVQC_QuantumCircuits_83948099e6


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_BrickworkAngleEmission


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic HNTest MBQCPadWord

/-- A public row sweep with one programmed neighboring tile. All other
rows carry the zero angle of the idle tile. -/
def paintedBrickworkColumn (rows upper : ℕ) (top bottom : ZMod 8) : List (ZMod 8) :=
  List.ofFn fun row : Fin rows => if row.val = upper then top else if row.val = upper+1 then bottom else 0

/-- The literal ordered angle action at one placed tile is a paint of its
two physical neighboring rows. -/
theorem orderedBrickworkAngles_placed (leading pairs trailing : ℕ) (j : Fin pairs)
    (tile : BrickworkTileInstruction) (col : Fin 4) :
    List.ofFn (orderedBrickworkAngles leading pairs trailing (brickworkPlacedInstruction j tile) col) =
      paintedBrickworkColumn (leading+(pairs*2+trailing)) (leading+2*j.val)
        (tile.angles.1 col) (tile.angles.2 col) := by
  unfold paintedBrickworkColumn
  congr 1
  funext r
  let addr := brickworkRowAddresses leading pairs trailing
  obtain ⟨q,rfl⟩ := addr.surjective r
  have hAt (b : Bool) : (addr (.inl (j,b))).val = leading+2*j.val+b.toNat :=
    brickworkRowAddresses_pair leading pairs trailing j b
  have hMiss (q : (Fin pairs × Bool) ⊕ (Fin leading ⊕ Fin trailing))
      (hne : ∀ b, q ≠ .inl (j,b)) :
      (addr q).val ≠ leading+2*j.val ∧ (addr q).val ≠ leading+2*j.val+1 := by
    constructor
    · intro h
      apply hne false
      apply addr.injective
      exact Fin.ext (h.trans (hAt false).symm)
    · intro h
      apply hne true
      apply addr.injective
      exact Fin.ext (h.trans (hAt true).symm)
  change (match addr.symm (addr q) with
    | .inl (a,b) => if b then (brickworkPlacedInstruction j tile a).angles.2 col
      else (brickworkPlacedInstruction j tile a).angles.1 col
    | .inr _ => 0) = _
  rw [addr.symm_apply_apply]
  rcases q with ⟨a,b⟩ | u
  · by_cases ha : a = j
    · subst a
      cases b <;> simp [brickworkPlacedInstruction,hAt,addr]
    · have h := hMiss (.inl (a,b)) (by
        intro side he
        exact ha (congrArg Prod.fst (Sum.inl.inj he)))
      cases b <;> simp [brickworkPlacedInstruction,ha,h.1,h.2] <;> fin_cases col <;> rfl
  · have h := hMiss (.inr u) (by intro b he; cases he)
    simp [h.1,h.2]

def brickworkAngleCode (a : ZMod 8) : Str := List.ofFn (phaseBits a)

private theorem cvqcPrivate1_delta_hasProgram : HasProgram
    (fun a : Fin 2 → ℕ => if a 1 = a 0 then 0 else if a 1 = a 0+1 then 1 else 2) := by
  let lo := argument (0 : Fin 2)
  let i := argument (1 : Fin 2)
  have hOne : HasProgram (fun a : Fin 2 → ℕ => a 0+1) := add lo (constant 1)
  have hTwo : HasProgram (fun a : Fin 2 → ℕ => a 0+2) := add lo (constant 2)
  let f (a : Fin 2 → ℕ) := if a 1 < a 0 then 2 else if a 1 < a 0+1 then 0 else if a 1 < a 0+2 then 1 else 2
  have hf : HasProgram f :=
    ifLt i lo (constant 2) (ifLt i hOne (constant 0) (ifLt i hTwo (constant 1) (constant 2)))
  convert hf using 1
  funext a
  unfold f
  split_ifs <;> omega

/-- Serialize a whole column of the actual masked-angle table from unary
row coordinates and its two fixed-width angle codes. -/
theorem paintedBrickworkColumn_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ rows upper (top bottom : ZMod 8),
      f (tup [tup [unary upper,brickworkAngleCode top,brickworkAngleCode bottom],unary rows]) =
        mbqcAnglesWord (paintedBrickworkColumn rows upper top bottom) := by
  obtain ⟨index,hIndex,hi⟩ := cvqcPrivate1_delta_hasProgram
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose field hField hF using (fun i : Fin 2 => tupField_polytime i)
  choose info hInfo hI using (fun i : Fin 3 => tupField_polytime i)
  let part (i : Fin 3) := info i ∘ field 0
  have hPart (i : Fin 3) : PolyTimeComputable (part i) := (hInfo i).comp (hField 0)
  let delta (w : Str) := index (tup [part 0 w,field 1 w])
  have hDelta : PolyTimeComputable delta := hIndex.comp ((hPart 0).tup2 (hField 1))
  let idle := StringTransducers.rewriteBits (brickworkAngleCode 0) [] (fun _ => [])
  have hIdle : PolyTimeComputable idle := StringTransducers.rewriteBits_polytime ..
  let table (w : Str) := tup [part 1 w,part 2 w,idle w]
  have hTable : PolyTimeComputable table := by
    apply tuple_polytime [part 1,part 2,idle]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact hPart _
    · exact hPart _
    · exact hIdle
  let emit (w : Str) := selfDelim (lookup (tup [delta w,table w]))
  have hEmit : PolyTimeComputable emit := StringTransducers.selfDelim_polytime.comp (hLookup.comp (hDelta.tup2 hTable))
  obtain ⟨f,hf,hs⟩ := NativeTemplateStream.indexedRows_polytime hEmit
  refine ⟨f,hf,?_⟩
  intro rows upper top bottom
  let header := tup [unary upper,brickworkAngleCode top,brickworkAngleCode bottom]
  have hOne (i : Fin rows) :
      emit (tup [header,unary i.val]) =
        selfDelim (brickworkAngleCode (if i.val = upper then top else if i.val = upper+1 then bottom else 0)) := by
    let w := tup [header,unary i.val]
    have hP (j : Fin 3) : part j w = (![unary upper,brickworkAngleCode top,brickworkAngleCode bottom] : Fin 3 → Str) j := by
      change info j (field 0 w) = _
      rw [show field 0 w = header from hF 0 ![header,unary i.val]]
      exact hI j ![unary upper,brickworkAngleCode top,brickworkAngleCode bottom]
    have hD : delta w = unary (if i.val = upper then 0 else if i.val = upper+1 then 1 else 2) := by
      change index (tup [part 0 w,field 1 w]) = _
      rw [show part 0 w = unary upper from hP 0,show field 1 w = unary i.val from hF 1 ![header,unary i.val]]
      exact hi ![upper,i.val]
    have hT : table w = tup [brickworkAngleCode top,brickworkAngleCode bottom,brickworkAngleCode 0] := by
      change tup [part 1 w,part 2 w,idle w] = _
      rw [show part 1 w = brickworkAngleCode top from hP 1,show part 2 w = brickworkAngleCode bottom from hP 2,
        show idle w = brickworkAngleCode 0 by simp [idle,StringTransducers.rewriteBits]]
    change selfDelim (lookup (tup [delta w,table w])) = _
    rw [hD,hT]
    split_ifs
    · rw [hl [brickworkAngleCode top,brickworkAngleCode bottom,brickworkAngleCode 0] 0 (by simp)]
      rfl
    · rw [hl [brickworkAngleCode top,brickworkAngleCode bottom,brickworkAngleCode 0] 1 (by simp)]
      rfl
    · rw [hl [brickworkAngleCode top,brickworkAngleCode bottom,brickworkAngleCode 0] 2 (by simp)]
      rfl
  change f (tup [header,unary rows]) = _
  rw [hs]
  have hRange : List.range rows = (List.finRange rows).map Fin.val := by
    apply List.ext_getElem
    · simp
    · intro i _ _
      simp only [List.getElem_map,List.getElem_range,List.getElem_finRange]
      rfl
  rw [hRange,List.flatMap_map,List.flatMap_congr (fun i _ => hOne i)]
  simp only [mbqcAnglesWord,paintedBrickworkColumn,tup,List.ofFn_eq_map,List.flatMap_map,brickworkAngleCode]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_BrickworkTileEmission


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic HNTest

def brickworkTileActiveAngles (rows upper : ℕ) (tile : BrickworkTileInstruction) : List (ZMod 8) :=
  (List.ofFn fun col : Fin 4 =>
    paintedBrickworkColumn rows upper (tile.angles.1 col) (tile.angles.2 col)).flatten

/-- The angles of one scheduled pair of strips. Four columns carry the
programmed tile, and four carry the other parity's idle strip. -/
def brickworkTileAngles (rows upper : ℕ) (tile : BrickworkTileInstruction) : List (ZMod 8) :=
  let active := brickworkTileActiveAngles rows upper tile
  let idle : List (ZMod 8) := List.replicate (4*rows) 0
  if upper % 2 = 0 then active++idle else idle++active

private def cvqcPrivate2_stripAngleBank {rows : ℕ} (b : Bool) (hle : b.toNat ≤ rows)
    (g : Fin (brickworkPairs rows b.toNat) → BrickworkTileInstruction) : List (ZMod 8) :=
  let leading := b.toNat
  let width := brickworkRowLayout_width rows leading hle
  (List.ofFn fun col : Fin 4 => List.ofFn fun row : Fin rows =>
    orderedBrickworkAngles leading (brickworkPairs rows leading) (brickworkTrailing rows leading) g col
      (Fin.cast width.symm row)).flatten

private theorem cvqcPrivate2_stripAngleBank_placed {rows : ℕ} (b : Bool) (hle : b.toNat ≤ rows)
    (j : Fin (brickworkPairs rows b.toNat)) (t : BrickworkTileInstruction) :
    cvqcPrivate2_stripAngleBank b hle (brickworkPlacedInstruction j t) =
      brickworkTileActiveAngles rows (b.toNat+2*j.val) t := by
  dsimp only [cvqcPrivate2_stripAngleBank,brickworkTileActiveAngles]
  apply congrArg List.flatten
  apply congrArg (List.ofFn (n := 4))
  funext col
  let width := brickworkRowLayout_width rows b.toNat hle
  have h := orderedBrickworkAngles_placed b.toNat (brickworkPairs rows b.toNat)
    (brickworkTrailing rows b.toNat) j t col
  have hcast (i : Fin rows) :
      orderedBrickworkAngles b.toNat (brickworkPairs rows b.toNat) (brickworkTrailing rows b.toNat)
          (brickworkPlacedInstruction j t) col (Fin.cast width.symm i) =
        if i.val = b.toNat+2*j.val then t.angles.1 col else if i.val = b.toNat+2*j.val+1 then t.angles.2 col else 0 := by
    have hi := congrArg (fun w : List (ZMod 8) => w.getD i.val 0) h
    have hb : i.val < (List.ofFn (orderedBrickworkAngles b.toNat (brickworkPairs rows b.toNat)
        (brickworkTrailing rows b.toNat) (brickworkPlacedInstruction j t) col)).length := by
      rw [List.length_ofFn,width]
      exact i.isLt
    rw [List.getD_eq_getElem _ _ hb,List.getElem_ofFn] at hi
    unfold paintedBrickworkColumn at hi
    rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn,width]; exact i.isLt),List.getElem_ofFn] at hi
    exact hi
  exact congrArg (List.ofFn (n := rows)) (funext hcast)

private theorem cvqcPrivate2_stripAngleBank_idle {rows : ℕ} (b : Bool) (hle : b.toNat ≤ rows) :
    cvqcPrivate2_stripAngleBank b hle (fun _ => .identity) = List.replicate (4*rows) 0 := by
  have h (col : Fin 4) (row : Fin rows) :
      orderedBrickworkAngles b.toNat (brickworkPairs rows b.toNat) (brickworkTrailing rows b.toNat)
        (fun _ => .identity) col (Fin.cast (brickworkRowLayout_width rows b.toNat hle).symm row) = 0 := by
    unfold orderedBrickworkAngles
    split
    · rename_i side _
      cases side <;> fin_cases col <;> rfl
    · rfl
  unfold cvqcPrivate2_stripAngleBank
  simp only [h,List.ofFn_const,List.flatten_replicate_replicate]

private theorem cvqcPrivate2_brickworkAngleColumns_pair {rows : ℕ} (hr : 2 ≤ rows) (s : BrickworkStripPair rows) :
    (brickworkAngleColumns hr [s]).flatMap List.ofFn =
      cvqcPrivate2_stripAngleBank false (by simp) s.even ++ cvqcPrivate2_stripAngleBank true (by simp; omega) s.odd := by
  simp only [brickworkAngleColumns,realCopyBrickworkActions,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.filterMap_append,realCopyStripActions,List.filterMap_cons,RealCopyBrickworkAction.angleColumn,
    List.filterMap_nil,cvqcPrivate2_stripAngleBank,List.ofFn_succ,List.ofFn_zero,List.flatten_cons,List.flatten_nil,
    List.flatMap_append]
  rfl

/-- Sparse row placement gives exactly the original literal angle program
for an emitted tile, before the complete graph's terminal column. -/
theorem brickworkAngleColumns_emitted {rows : ℕ} (hr : 2 ≤ rows) (g : BrickworkPairGate rows)
    (t : BrickworkTileInstruction) :
    (brickworkAngleColumns hr [emitBrickworkTile g t]).flatMap List.ofFn =
      brickworkTileAngles rows g.upper.val t := by
  rw [cvqcPrivate2_brickworkAngleColumns_pair]
  by_cases he : g.upper.val % 2 = 0
  · rw [show (emitBrickworkTile g t).even = brickworkPlacedInstruction (activePair g 0 he) t by
          simp [emitBrickworkTile,he],
        show (emitBrickworkTile g t).odd = fun _ => .identity by simp [emitBrickworkTile,he]]
    have hIdle : cvqcPrivate2_stripAngleBank (rows := rows) true (by change 1 ≤ rows; omega) (fun _ => .identity) =
        List.replicate (4*rows) 0 := cvqcPrivate2_stripAngleBank_idle true _
    rw [cvqcPrivate2_stripAngleBank_placed]
    erw [hIdle]
    have h := activePair_upper g 0 he
    simp only [Bool.toNat_false,Nat.zero_add,brickworkTileAngles,he,if_true] at *
    rw [h]
  · have ho : g.upper.val % 2 = 1 := by omega
    rw [show (emitBrickworkTile g t).even = fun _ => .identity by simp [emitBrickworkTile,he],
        show (emitBrickworkTile g t).odd = brickworkPlacedInstruction (activePair g 1 ho) t by
          simp [emitBrickworkTile,he]]
    have hIdle : cvqcPrivate2_stripAngleBank (rows := rows) false (by simp) (fun _ => .identity) =
        List.replicate (4*rows) 0 := cvqcPrivate2_stripAngleBank_idle false _
    erw [hIdle]
    rw [cvqcPrivate2_stripAngleBank_placed]
    have h := activePair_upper g 1 ho
    simp only [Bool.toNat_true,brickworkTileAngles,he,if_false] at *
    rw [h]

/-- One fully idle strip pair contributes eight all-zero columns. -/
theorem brickworkAngleColumns_idle {rows : ℕ} (hr : 2 ≤ rows) :
    (brickworkAngleColumns hr [BrickworkStripPair.idle rows]).flatMap List.ofFn =
      List.replicate (8*rows) 0 := by
  rw [cvqcPrivate2_brickworkAngleColumns_pair]
  have hEven : cvqcPrivate2_stripAngleBank (rows := rows) false (by simp) (fun _ => .identity) = List.replicate (4*rows) 0 :=
    cvqcPrivate2_stripAngleBank_idle false _
  have hOdd : cvqcPrivate2_stripAngleBank (rows := rows) true (by change 1 ≤ rows; omega) (fun _ => .identity) = List.replicate (4*rows) 0 :=
    cvqcPrivate2_stripAngleBank_idle true _
  change cvqcPrivate2_stripAngleBank (rows := rows) false _ (fun _ => .identity) ++
    cvqcPrivate2_stripAngleBank (rows := rows) true _ (fun _ => .identity) = _
  erw [hEven,hOdd]
  rw [← List.replicate_add]
  congr 1
  omega

private theorem cvqcPrivate2_angleWord_append (a b : List (ZMod 8)) :
    mbqcAnglesWord (a++b) = mbqcAnglesWord a ++ mbqcAnglesWord b := by
  simp only [mbqcAnglesWord,List.map_append,tup,List.flatMap_append]

private theorem cvqcPrivate2_paintedZeroColumn (rows upper : ℕ) :
    paintedBrickworkColumn rows upper 0 0 = List.replicate rows 0 := by
  unfold paintedBrickworkColumn
  simp

/-- Compile the eight columns of a tile at a specified upper row. The
choice of even or odd strip uses the physical row parity. -/
theorem brickworkTileAngles_polytime (tile : BrickworkTileInstruction) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ rows upper,
      f (tup [unary rows,unary upper]) = mbqcAnglesWord (brickworkTileAngles rows upper tile) := by
  obtain ⟨paint,hPaint,hp⟩ := paintedBrickworkColumn_polytime
  obtain ⟨chooseWord,hChoose,hChooseAt⟩ := unaryTupleLookup_polytime
  choose field hField hF using (fun i : Fin 2 => tupField_polytime i)
  let k (s : Str) := StringTransducers.rewriteBits s [] (fun _ => [])
  have hK (s : Str) : PolyTimeComputable (k s) := StringTransducers.rewriteBits_polytime ..
  have hk (s w : Str) : k s w = s := by simp [k,StringTransducers.rewriteBits]
  let col (u l : ZMod 8) (w : Str) :=
    paint (tup [tup [field 1 w,k (brickworkAngleCode u) w,k (brickworkAngleCode l) w],field 0 w])
  have hCol (u l : ZMod 8) : PolyTimeComputable (col u l) := by
    apply hPaint.comp
    apply PolyTimeComputable.tup2 _ (hField 0)
    apply tuple_polytime [field 1,k (brickworkAngleCode u),k (brickworkAngleCode l)]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact hField 1
    · apply hK
    · apply hK
  let active (w : Str) := col (tile.angles.1 0) (tile.angles.2 0) w ++
    (col (tile.angles.1 1) (tile.angles.2 1) w ++
      (col (tile.angles.1 2) (tile.angles.2 2) w ++ col (tile.angles.1 3) (tile.angles.2 3) w))
  have hActive : PolyTimeComputable active := (hCol _ _).append ((hCol _ _).append ((hCol _ _).append (hCol _ _)))
  let idle (w : Str) := col 0 0 w ++ (col 0 0 w ++ (col 0 0 w ++ col 0 0 w))
  have hIdle : PolyTimeComputable idle := (hCol 0 0).append ((hCol 0 0).append ((hCol 0 0).append (hCol 0 0)))
  let parity (w : Str) := unary (((field 1 w).length : ZMod 2).val)
  let advance (s : ZMod 2) (_ : Bool) := s+1
  have hFold (word : Str) (s : ZMod 2) :
      word.foldl advance s = s+(word.length : ZMod 2) := by
    induction word generalizing s with
    | nil => simp
    | cons b tail ih => simp [advance,ih,Nat.cast_succ,add_comm,add_left_comm]
  have hRead : PolyTimeComputable (fun word : Str => unary (word.length : ZMod 2).val) := by
    have hEq (word : Str) : unary (word.foldl advance 0).val = unary (word.length : ZMod 2).val := by
      rw [hFold,zero_add]
    rw [← funext hEq]
    exact FiniteStateReadout.polytime advance (fun r => unary r.val) 0
  have hParity : PolyTimeComputable parity := hRead.comp (hField 1)
  have hTwo : PolyTimeComputable (fun w => tup [active w ++ idle w,idle w ++ active w]) :=
    (hActive.append hIdle).tup2 (hIdle.append hActive)
  refine ⟨fun w => chooseWord (tup [parity w,tup [active w ++ idle w,idle w ++ active w]]),
    hChoose.comp (hParity.tup2 hTwo),?_⟩
  intro rows upper
  let w := tup [unary rows,unary upper]
  have hColEq (u l : ZMod 8) : col u l w = mbqcAnglesWord (paintedBrickworkColumn rows upper u l) := by
    change paint (tup [tup [field 1 w,k (brickworkAngleCode u) w,k (brickworkAngleCode l) w],field 0 w]) = _
    rw [show field 1 w = unary upper from hF 1 ![unary rows,unary upper],
      show field 0 w = unary rows from hF 0 ![unary rows,unary upper],hk,hk]
    exact hp rows upper u l
  have hA : active w = mbqcAnglesWord (brickworkTileActiveAngles rows upper tile) := by
    simp only [active,hColEq,← cvqcPrivate2_angleWord_append,brickworkTileActiveAngles,List.ofFn_succ,List.ofFn_zero,
      List.flatten_cons,List.flatten_nil,List.append_nil]
    rfl
  have hI : idle w = mbqcAnglesWord (List.replicate (4*rows) 0) := by
    simp only [idle,hColEq,cvqcPrivate2_paintedZeroColumn,← cvqcPrivate2_angleWord_append,← List.replicate_add]
    congr 2
    omega
  have hParityEq : parity w = unary (upper%2) := by
    change unary (((field 1 w).length : ZMod 2).val) = _
    rw [show field 1 w = unary upper from hF 1 ![unary rows,unary upper]]
    simp [unary,ZMod.val_natCast]
  change chooseWord (tup [parity w,tup [active w ++ idle w,idle w ++ active w]]) = _
  rw [hParityEq]
  by_cases he : upper%2 = 0
  · rw [he,hChooseAt [active w ++ idle w,idle w ++ active w] 0 (by simp),hA,hI,brickworkTileAngles,if_pos he,
      cvqcPrivate2_angleWord_append]
    rfl
  · have hOdd : upper%2 = 1 := by omega
    rw [hOdd,hChooseAt [active w ++ idle w,idle w ++ active w] 1 (by simp),hA,hI,brickworkTileAngles,if_neg he,
      cvqcPrivate2_angleWord_append]
    rfl

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_BrickworkFixedGateSlots


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

def brickworkGateSlotStrips (n : ℕ) : ℕ := 6*(12*(n+2)+1)

def brickworkGateSlot {n : ℕ} (g : Option (Instr n)) : List (BrickworkStripPair (n+2)) :=
  brickworkFixedStrips [g.toList] (brickworkGateSlotStrips n)

@[simp] theorem brickworkGateSlot_length {n : ℕ} (g : Option (Instr n)) :
    (brickworkGateSlot g).length = brickworkGateSlotStrips n := by
  apply brickworkFixedStrips_length
  apply (brickworkCompiledStrips_length [g.toList]).trans
  cases g <;> simp [numInstr,brickworkGateSlotStrips]

/-- An absent native gate occupies the same public geometry as an active
gate. The code is padded independently at every slot, so changing a
secret phase cannot move any following gate. -/
def brickworkFixedGateSlots {n : ℕ} (gs : List (Option (Instr n))) : List (BrickworkStripPair (n+2)) :=
  gs.flatMap brickworkGateSlot

@[simp] theorem brickworkFixedGateSlots_length {n : ℕ} (gs : List (Option (Instr n))) :
    (brickworkFixedGateSlots gs).length = gs.length * brickworkGateSlotStrips n := by
  induction gs with
  | nil => simp [brickworkFixedGateSlots]
  | cons g rest ih =>
    change (brickworkGateSlot g ++ brickworkFixedGateSlots rest).length = _
    rw [List.length_append,brickworkGateSlot_length,ih,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm]

theorem brickworkFixedGateSlots_run {n : ℕ} (gs : List (Option (Instr n))) (ψ : QState (n+2)) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ (brickworkStripPairProduct (by omega : 2 ≤ n+2) (brickworkFixedGateSlots gs)).mulVec ψ =
      a • runLayered (brickworkPaddedCircuit (gs.map Option.toList)) ψ := by
  induction gs generalizing ψ with
  | nil => exact ⟨1,norm_one,by simp [brickworkStripPairProduct,brickworkFixedGateSlots,brickworkPaddedCircuit,Steane.embedCircuit,runLayered]⟩
  | cons g rest ih =>
    let first := runLayered (brickworkPaddedCircuit [g.toList]) ψ
    obtain ⟨a,ha,hA⟩ := brickworkFixedStrips_apply [g.toList] (brickworkGateSlotStrips n) ψ
    obtain ⟨b,hb,hB⟩ := ih first
    let hr : 2 ≤ n+2 := by omega
    have hProd : brickworkStripPairProduct hr (brickworkFixedGateSlots (g::rest)) =
        brickworkStripPairProduct hr (brickworkFixedGateSlots rest) * brickworkStripPairProduct hr (brickworkGateSlot g) := by
      change brickworkStripPairProduct hr (brickworkGateSlot g ++ brickworkFixedGateSlots rest) = _
      simp only [brickworkStripPairProduct,List.reverse_append,List.map_append,List.prod_append]
    refine ⟨a*b,by rw [norm_mul,ha,hb,mul_one],?_⟩
    have hFirst : (brickworkStripPairProduct hr (brickworkGateSlot g)).mulVec ψ = a • first := hA
    rw [hProd,← Matrix.mulVec_mulVec,hFirst,Matrix.mulVec_smul,hB,smul_smul]
    rfl

def fixedGateSlotCopyPlan {n : ℕ} (gs : List (Option (Instr n))) (color : Option Bool) : MBQCCopyPlan :=
  ⟨⟨n+2,8*(gs.length*brickworkGateSlotStrips n)+1,color⟩,brickworkMBQCAngles (by omega) (brickworkFixedGateSlots gs)⟩

theorem fixedGateSlotCopyPlan_valid {n : ℕ} (gs : List (Option (Instr n))) (color : Option Bool) :
    (fixedGateSlotCopyPlan gs color).Valid := by
  intro _
  change (brickworkMBQCAngles (by omega) (brickworkFixedGateSlots gs)).length = _
  simp only [brickworkMBQCAngles_length,brickworkFixedGateSlots_length]
  rfl

theorem fixedSecretSwapCopyPlan_publicGeometry {n : ℕ} (control a b : Fin n) (hca : control ≠ a) (hcb : control ≠ b)
    (hab : a ≠ b) (enabled : Bool) (color : Option Bool) :
    let p := fixedGateSlotCopyPlan (fixedSecretControlledSwap control a b hca hcb hab enabled) color
    p.shape.rows = n+2 ∧ p.shape.columns = 8*(49*brickworkGateSlotStrips n)+1 := by
  simp only [fixedGateSlotCopyPlan,fixedSecretControlledSwap_length,and_self]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_BrickworkTileBank


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic HNTest

/-- One tile and its actual upper row in the alternating schedule. -/
abbrev BrickworkTilePlacement := ℕ × BrickworkTileInstruction

def BrickworkTileInstruction.index : BrickworkTileInstruction → Fin 7
  | .identity => 0
  | .upperH => 1
  | .lowerH => 2
  | .upperT => 3
  | .lowerT => 4
  | .upperCNOT => 5
  | .lowerCNOT => 6

private def cvqcPrivate4_tileAt : Fin 7 → BrickworkTileInstruction :=
  ![.identity,.upperH,.lowerH,.upperT,.lowerT,.upperCNOT,.lowerCNOT]

private theorem cvqcPrivate4_tileAt_index (t : BrickworkTileInstruction) : cvqcPrivate4_tileAt t.index = t := by
  cases t <;> rfl

def brickworkTilePlacementCode (t : BrickworkTilePlacement) : Str := tup [unary t.1,unary t.2.index.val]

def brickworkTileBankCode (tiles : List BrickworkTilePlacement) : Str :=
  tup (tiles.map brickworkTilePlacementCode)

def brickworkTileBankAngles (rows : ℕ) (tiles : List BrickworkTilePlacement) : List (ZMod 8) :=
  tiles.flatMap fun t => brickworkTileAngles rows t.1 t.2

/-- Only the tile at the addressed row determines the angle codes for
each native two-row gate. -/
def BrickworkPairGate.tilePlacements {rows : ℕ} (g : BrickworkPairGate rows) : List BrickworkTilePlacement :=
  (brickworkNativeTileWord g.instr).map fun t => (g.upper.val,t)

def brickworkCompiledPlacements {n : ℕ} (c : Layered n) : List BrickworkTilePlacement :=
  (brickworkRoutedProgram c).flatMap BrickworkPairGate.tilePlacements

private def cvqcPrivate4_stripAngles {rows : ℕ} (hr : 2 ≤ rows) (ss : List (BrickworkStripPair rows)) : List (ZMod 8) :=
  (brickworkAngleColumns hr ss).flatMap List.ofFn

private theorem cvqcPrivate4_stripAngles_append {rows : ℕ} (hr : 2 ≤ rows) (ss ts : List (BrickworkStripPair rows)) :
    cvqcPrivate4_stripAngles hr (ss++ts) = cvqcPrivate4_stripAngles hr ss ++ cvqcPrivate4_stripAngles hr ts := by
  simp only [cvqcPrivate4_stripAngles,brickworkAngleColumns,realCopyBrickworkActions,List.flatMap_append,List.filterMap_append]

private theorem cvqcPrivate4_localTilesAngles {rows : ℕ} (hr : 2 ≤ rows) (g : BrickworkPairGate rows)
    (ts : List BrickworkTileInstruction) :
    cvqcPrivate4_stripAngles hr (ts.map (emitBrickworkTile g)) =
      brickworkTileBankAngles rows (ts.map fun t => (g.upper.val,t)) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change cvqcPrivate4_stripAngles hr ([emitBrickworkTile g t] ++ ts.map (emitBrickworkTile g)) =
      brickworkTileAngles rows g.upper.val t ++ brickworkTileBankAngles rows (ts.map fun t => (g.upper.val,t))
    rw [cvqcPrivate4_stripAngles_append,ih]
    exact congrArg (· ++ brickworkTileBankAngles rows (ts.map fun t => (g.upper.val,t)))
      (brickworkAngleColumns_emitted hr g t)

/-- For an arbitrary compiled circuit, the flattened per-tile bank is
exactly the angle table of the emitted physical strips. The final column
has zero placeholder angles for all rows. -/
theorem brickworkCompiledPlacements_angles {n : ℕ} (c : Layered n) :
    brickworkMBQCAngles (by omega) (brickworkCompiledStrips c) =
      brickworkTileBankAngles (n+2) (brickworkCompiledPlacements c) ++ List.replicate (n+2) 0 := by
  have hr : 2 ≤ n+2 := by omega
  change cvqcPrivate4_stripAngles hr ((brickworkRoutedProgram c).flatMap fun g =>
    (brickworkNativeTileWord g.instr).map (emitBrickworkTile g)) ++ List.replicate (n+2) 0 = _
  apply congrArg (· ++ List.replicate (n+2) 0)
  unfold brickworkCompiledPlacements
  induction brickworkRoutedProgram c with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.flatMap_cons,cvqcPrivate4_stripAngles_append,brickworkTileBankAngles,List.flatMap_append]
    rw [cvqcPrivate4_localTilesAngles hr g (brickworkNativeTileWord g.instr),ih]
    rfl

private theorem cvqcPrivate4_brickworkIndexedTile_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ rows upper (tile : BrickworkTileInstruction),
      f (tup [unary rows,brickworkTilePlacementCode (upper,tile)]) =
        mbqcAnglesWord (brickworkTileAngles rows upper tile) := by
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose play hPlay hp using (fun j : Fin 7 => brickworkTileAngles_polytime (cvqcPrivate4_tileAt j))
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let upper := field 0 ∘ field 1
  let tag := field 1 ∘ field 1
  let request (w : Str) := tup [field 0 w,upper w]
  have hReq : PolyTimeComputable request := (hField 0).tup2 ((hField 0).comp (hField 1))
  let codes (w : Str) := tup ((List.ofFn play).map fun g => g (request w))
  have hCodes : PolyTimeComputable codes := by
    have h := tuple_polytime ((List.ofFn play).map fun g => g ∘ request) (by
      intro f hf
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hg
      exact (hPlay j).comp hReq)
    simpa only [codes,List.map_map,Function.comp_def] using h
  refine ⟨fun w => lookup (tup [tag w,codes w]),hLookup.comp (((hField 1).comp (hField 1)).tup2 hCodes),?_⟩
  intro rows upperN tile
  let p := brickworkTilePlacementCode (upperN,tile)
  let w := tup [unary rows,p]
  have hP : field 1 w = p := hF 1 ![unary rows,p]
  have hTag : tag w = unary tile.index.val := by
    change field 1 (field 1 w) = _
    rw [hP]
    exact hF 1 ![unary upperN,unary tile.index.val]
  have hReqEq : request w = tup [unary rows,unary upperN] := by
    change tup [field 0 w,field 0 (field 1 w)] = _
    rw [hP,show field 0 w = unary rows from hF 0 ![unary rows,p],
      show field 0 p = unary upperN from hF 0 ![unary upperN,unary tile.index.val]]
  change lookup (tup [tag w,codes w]) = _
  have hCodesEq : codes w = tup (List.ofFn fun j => play j (request w)) := by simp [codes]
  rw [hTag,hCodesEq,hl _ _ (by rw [List.length_ofFn]; exact tile.index.isLt),List.getElem_ofFn,hReqEq,
    hp tile.index,cvqcPrivate4_tileAt_index]

/-- Render the entire sparse tile bank from the fixed row count and the
ordered placement records. -/
theorem brickworkTileBankAngles_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ rows (tiles : List BrickworkTilePlacement),
      f (tup [unary rows,brickworkTileBankCode tiles]) = mbqcAnglesWord (brickworkTileBankAngles rows tiles) := by
  obtain ⟨tile,hTile,ht⟩ := cvqcPrivate4_brickworkIndexedTile_polytime
  obtain ⟨join,hJoin,hj⟩ := TupleSharedHeader.prependHeader_polytime
  obtain ⟨map,hMap,hm⟩ := StackMachineComposition.TupleMap.map_polytime hTile
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  refine ⟨fun w => map (join (selfDelim (field 0 w) ++ field 1 w)),
    hMap.comp (hJoin.comp ((StringTransducers.selfDelim_polytime.comp (hField 0)).append (hField 1))),?_⟩
  intro rows tiles
  change map (join (selfDelim (field 0 (tup [unary rows,brickworkTileBankCode tiles])) ++
    field 1 (tup [unary rows,brickworkTileBankCode tiles]))) = _
  rw [show field 0 (tup [unary rows,brickworkTileBankCode tiles]) = unary rows from hF 0 ![unary rows,brickworkTileBankCode tiles],
    show field 1 (tup [unary rows,brickworkTileBankCode tiles]) = brickworkTileBankCode tiles from
      hF 1 ![unary rows,brickworkTileBankCode tiles],brickworkTileBankCode,hj,hm,List.flatMap_map,List.flatMap_map]
  induction tiles with
  | nil => rfl
  | cons t ts ih =>
    rw [List.flatMap_cons,ht rows t.1 t.2,ih]
    simp only [brickworkTileBankAngles,List.flatMap_cons,mbqcAnglesWord,List.map_append,tup,List.flatMap_append]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_BrickworkGatePlacements


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity

def brickworkCnotTile (t : ℕ × Bool) : BrickworkTilePlacement :=
  (t.1,if t.2 then .upperCNOT else .lowerCNOT)

private def cvqcPrivate5_adjacentGatePlacements {rows : ℕ} : Instr rows → List BrickworkTilePlacement
  | .h i => [(i.val,.upperH)]
  | .s i => [(i.val,.upperT),(i.val,.upperT)]
  | .t i => [(i.val,.upperT)]
  | .x i => [(i.val,.upperH),(i.val,.upperT),(i.val,.upperT),(i.val,.upperT),(i.val,.upperT),(i.val,.upperH)]
  | .cnot i j h => [brickworkCnotTile (brickworkCnotPosition (.cnot i j h))]

private def cvqcPrivate5_hasLowerSpare {rows : ℕ} : Instr rows → Prop
  | .cnot .. => True
  | .h i | .s i | .t i | .x i => i.val+1 < rows

private theorem cvqcPrivate5_adjacentGatePlacements_eq {rows : ℕ} (hr : 2 ≤ rows) (g : Instr rows)
    (h : BrickworkAdjacent g) (hSpare : cvqcPrivate5_hasLowerSpare g) :
    (brickworkPairGate hr g h).tilePlacements = cvqcPrivate5_adjacentGatePlacements g := by
  cases g with
  | h i =>
    have e := brickworkPairGate_h_tile hr i hSpare
    simp only [BrickworkPairGate.tilePlacements,e.1,e.2,cvqcPrivate5_adjacentGatePlacements,List.map_cons,List.map_nil]
  | s i =>
    have e := brickworkPairGate_s_tile hr i hSpare
    simp only [BrickworkPairGate.tilePlacements,e.1,e.2,cvqcPrivate5_adjacentGatePlacements,List.map_cons,List.map_nil]
  | t i =>
    have e := brickworkPairGate_t_tile hr i hSpare
    simp only [BrickworkPairGate.tilePlacements,e.1,e.2,cvqcPrivate5_adjacentGatePlacements,List.map_cons,List.map_nil]
  | x i =>
    have e := brickworkPairGate_x_tile hr i hSpare
    simp only [BrickworkPairGate.tilePlacements,e.1,e.2,cvqcPrivate5_adjacentGatePlacements,List.map_cons,List.map_nil]
  | cnot i j hne =>
    have e := brickworkPairGate_cnot_tile hr i j hne h
    simp only [BrickworkPairGate.tilePlacements,e.1,e.2,cvqcPrivate5_adjacentGatePlacements,List.map_cons,List.map_nil,
      brickworkCnotTile,brickworkCnotPosition,decide_eq_true_eq]

private def cvqcPrivate5_isCnot {n : ℕ} : Instr n → Prop
  | .cnot .. => True
  | _ => False

private theorem cvqcPrivate5_swapInterval_isCnot {n : ℕ} (s d : ℕ) (h : s+d < n) :
    ∀ g ∈ brickworkSwapInterval s d h, cvqcPrivate5_isCnot g := by
  induction d using Nat.strong_induction_on generalizing s with
  | h d ih =>
    cases d with
    | zero => simp [brickworkSwapInterval]
    | succ d =>
      cases d with
      | zero =>
        rw [brickworkSwapInterval]
        simp [brickworkSwap,cvqcPrivate5_isCnot]
      | succ j =>
        rw [brickworkSwapInterval]
        simp only [List.mem_append]
        intro g hg
        rcases hg with (hEdge | hMiddle) | hEdge
        · simp only [brickworkSwap,List.mem_cons,List.not_mem_nil,or_false] at hEdge
          rcases hEdge with rfl | rfl | rfl <;> trivial
        · exact ih (j+1) (by omega) (s+1) (by omega) _ hMiddle
        · simp only [brickworkSwap,List.mem_cons,List.not_mem_nil,or_false] at hEdge
          rcases hEdge with rfl | rfl | rfl <;> trivial

private theorem cvqcPrivate5_routeCnot_isCnot {n : ℕ} (i j : Fin n) (h : i ≠ j) :
    ∀ g ∈ brickworkRouteCNOT i j h, cvqcPrivate5_isCnot g := by
  have hSwap (a b : Fin n) : ∀ g ∈ brickworkWireSwap a b, cvqcPrivate5_isCnot g := by
    unfold brickworkWireSwap
    split
    · exact cvqcPrivate5_swapInterval_isCnot _ _ _
    · exact cvqcPrivate5_swapInterval_isCnot _ _ _
  intro g hg
  simp only [brickworkRouteCNOT,List.mem_append,List.mem_singleton] at hg
  rcases hg with (hA | rfl) | hB
  · exact hSwap _ _ _ hA
  · trivial
  · exact hSwap _ _ _ hB

private theorem cvqcPrivate5_placements_routedCnot {n : ℕ} (i j : Fin n) (h : i ≠ j) :
    (brickworkRouteCNOT i j h).flatMap cvqcPrivate5_adjacentGatePlacements =
      (brickworkRoutedCnotTokens i.val j.val).map brickworkCnotTile := by
  rw [← brickworkRouteCNOT_tokens i j h,List.map_map]
  have hOne (g : Instr n) (hg : g ∈ brickworkRouteCNOT i j h) :
      cvqcPrivate5_adjacentGatePlacements g = [brickworkCnotTile (brickworkCnotPosition g)] := by
    have he := cvqcPrivate5_routeCnot_isCnot i j h g hg
    cases g <;> first | exact he.elim | rfl
  rw [List.flatMap_congr hOne]
  clear hOne
  induction brickworkRouteCNOT i j h with
  | nil => rfl
  | cons g gs ih => simp only [List.flatMap_cons,List.singleton_append,List.map_cons,Function.comp_apply,ih]

/-- The sparse tiles for one private native gate slot, before padding
that slot to the public maximum. -/
def brickworkGatePlacements {n : ℕ} : Option (Instr n) → List BrickworkTilePlacement
  | none => []
  | some (.cnot i j _) => (brickworkRoutedCnotTokens i.val j.val).map brickworkCnotTile
  | some g => cvqcPrivate5_adjacentGatePlacements g

private theorem cvqcPrivate5_brickworkPadded_one {n : ℕ} (g : Option (Instr n)) :
    (brickworkPaddedCircuit [g.toList]).flatten =
      g.toList.map (Steane.embedInstr (Fin.castLEEmb (Nat.le_add_right n 2))) := by
  simp [brickworkPaddedCircuit,Steane.embedCircuit]

private theorem cvqcPrivate5_padding_hasLowerSpare {n : ℕ} (g : Instr n) :
    ∀ a ∈ brickworkRouteInstruction (Steane.embedInstr (Fin.castLEEmb (Nat.le_add_right n 2)) g), cvqcPrivate5_hasLowerSpare a := by
  cases g with
  | cnot i j h =>
    intro a ha
    have hCnot := cvqcPrivate5_routeCnot_isCnot _ _ _ a ha
    cases a <;> first | exact hCnot.elim | trivial
  | h i | s i | t i | x i =>
    intro a ha
    have he := List.mem_singleton.mp ha
    subst a
    change i.val+1 < n+2
    exact Nat.lt_of_lt_of_le (Nat.succ_lt_succ i.isLt) (Nat.le_succ _)

/-- The compiler for one fixed gate slot places precisely the sparse
single-qubit tiles or the routed nearest-row CNOT tiles. -/
theorem brickworkCompiledPlacements_gateSlot {n : ℕ} (g : Option (Instr n)) :
    brickworkCompiledPlacements [g.toList] = brickworkGatePlacements g := by
  let c : Layered n := [g.toList]
  let r := brickworkNearestCircuit (brickworkPaddedCircuit c)
  have hSpare (a : Instr (n+2)) (ha : a ∈ r.flatten) : cvqcPrivate5_hasLowerSpare a := by
    have hFlat : r.flatten =
        (g.toList.map (Steane.embedInstr (Fin.castLEEmb (Nat.le_add_right n 2)))).flatMap brickworkRouteInstruction := by
      rw [show r = brickworkNearestCircuit (brickworkPaddedCircuit [g.toList]) from rfl,
        brickworkNearestCircuit_flatten,cvqcPrivate5_brickworkPadded_one]
    rw [hFlat] at ha
    obtain ⟨b,hb,ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hb
    exact cvqcPrivate5_padding_hasLowerSpare x a ha
  change (brickworkRoutedProgram c).flatMap BrickworkPairGate.tilePlacements = _
  have hEq : (brickworkRoutedProgram c).flatMap BrickworkPairGate.tilePlacements =
      r.flatten.flatMap cvqcPrivate5_adjacentGatePlacements := by
    unfold brickworkRoutedProgram
    rw [List.flatMap_map]
    have hEach (p : {x // x ∈ r.flatten}) :
        (brickworkPairGate (by omega) p.val (by
          obtain ⟨l,hl,h⟩ := List.mem_flatten.mp p.property
          exact brickworkNearestCircuit_adjacency _ l hl p.val h)).tilePlacements =
        cvqcPrivate5_adjacentGatePlacements p.val :=
      cvqcPrivate5_adjacentGatePlacements_eq _ _ _ (hSpare p.val p.property)
    simp only [hEach]
    change ((r.flatten.attach.map fun a => cvqcPrivate5_adjacentGatePlacements a.val)).flatten =
      (r.flatten.map cvqcPrivate5_adjacentGatePlacements).flatten
    rw [List.attach_map_val]
  rw [hEq,show r = brickworkNearestCircuit (brickworkPaddedCircuit [g.toList]) from rfl,
    brickworkNearestCircuit_flatten,cvqcPrivate5_brickworkPadded_one]
  cases g with
  | none => rfl
  | some g =>
    cases g with
    | cnot i j h =>
      simp only [Option.toList_some,List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil,
        Steane.embedInstr,brickworkRouteInstruction,brickworkGatePlacements]
      exact cvqcPrivate5_placements_routedCnot _ _ _
    | h i | s i | t i | x i => rfl

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_BrickworkPermutationSlots


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity

theorem neighboringSlot_inBounds {n : ℕ} (π : Equiv.Perm (Fin n)) (s : ℕ × Bool)
    (hs : s ∈ fixedAdjacentSwitches (List.ofFn π)) : s.1+1 < n := by
  apply fixedAdjacentPositions_inBounds
  rw [← List.length_ofFn (f := π),← fixedAdjacentSwitches_positions]
  exact List.mem_map_of_mem hs

/-- Instantiate one slot of the fixed neighboring permutation network. -/
def expandPermutationSwitch {n : ℕ} (s : ℕ × Bool) (hs : s.1+1 < n) : List (Option (Instr (n+1))) :=
  fixedSecretControlledSwap (Fin.last n) ⟨s.1,by omega⟩ ⟨s.1+1,by omega⟩
    (by intro h; have hv := congrArg Fin.val h; change n = s.1 at hv; omega)
    (by intro h; have hv := congrArg Fin.val h; change n = s.1+1 at hv; omega)
    (by intro h; have hv := congrArg Fin.val h; change s.1 = s.1+1 at hv; omega) s.2

/-- All neighboring switches use the same spare control qubit. Each
switch restores that qubit before the subsequent public slot. -/
def fixedSecretPermutationSlots {n : ℕ} (π : Equiv.Perm (Fin n)) : List (Option (Instr (n+1))) :=
  let switches := fixedAdjacentSwitches (List.ofFn π)
  switches.attach.flatMap fun s => expandPermutationSwitch s.val (neighboringSlot_inBounds π s.val s.property)

theorem fixedSecretPermutationSlots_length {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (fixedSecretPermutationSlots π).length = (fixedAdjacentPositions n).length * 49 := by
  let switches := fixedAdjacentSwitches (List.ofFn π)
  let render (s : {s // s ∈ switches}) := expandPermutationSwitch s.val (neighboringSlot_inBounds π s.val s.property)
  have hRender (xs : List {s // s ∈ switches}) : (xs.flatMap render).length = xs.length * 49 := by
    induction xs with
    | nil => rfl
    | cons s rest ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm]
      simp only [render,expandPermutationSwitch,fixedSecretControlledSwap_length]
  have hPositions : switches.length = (fixedAdjacentPositions n).length := by
    have h := congrArg List.length (fixedAdjacentSwitches_positions (List.ofFn π))
    simpa only [switches,List.length_map,List.length_ofFn] using h
  change (switches.attach.flatMap render).length = _
  rw [hRender,List.length_attach,hPositions]

/-- Common public dimensions for the full private code permutation,
including the reused control and the two brickwork padding rows. -/
theorem fixedSecretPermutationCopyPlan_publicGeometry {n : ℕ} (π : Equiv.Perm (Fin n)) (color : Option Bool) :
    let p := fixedGateSlotCopyPlan (fixedSecretPermutationSlots π) color
    p.shape.rows = n+3 ∧
      p.shape.columns = 8*((fixedAdjacentPositions n).length*49*brickworkGateSlotStrips (n+1))+1 := by
  simp only [fixedGateSlotCopyPlan,fixedSecretPermutationSlots_length,and_self]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_BrickworkGatePlacementProgram


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- The private native slot's opcode and operand fields. An idle slot has
an empty tile word until the public padding is written. -/
def brickworkGateSlotCode {n : ℕ} : Option (Instr n) → Str
  | none => tup [unary 0,unary 0,unary 0]
  | some (.h i) => tup [unary 1,unary i.val,unary 0]
  | some (.s i) => tup [unary 2,unary i.val,unary 0]
  | some (.t i) => tup [unary 3,unary i.val,unary 0]
  | some (.x i) => tup [unary 4,unary i.val,unary 0]
  | some (.cnot i j _) => tup [unary 5,unary i.val,unary j.val]

private theorem cvqcPrivate7_constant_polytime (s : Str) : PolyTimeComputable (fun _ : Str => s) := by
  have he : StringTransducers.rewriteBits s [] (fun _ => []) = fun _ => s := by
    funext w
    simp [StringTransducers.rewriteBits]
  rw [← he]
  exact StringTransducers.rewriteBits_polytime ..

private theorem cvqcPrivate7_fixedTilePlacement_polytime (ts : List BrickworkTileInstruction) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ row,
      f (unary row) = brickworkTileBankCode (ts.map fun t => (row,t)) := by
  induction ts with
  | nil => exact ⟨fun _ => [],cvqcPrivate7_constant_polytime [],fun _ => rfl⟩
  | cons t ts ih =>
    obtain ⟨f,hf,h⟩ := ih
    let emit (w : Str) := selfDelim (tup [w,unary t.index.val])
    have hId : PolyTimeComputable (id : Str → Str) := by
      have he : StringTransducers.rewriteBits [] [] (fun b => [b]) = (id : Str → Str) := by
        funext w
        simp [StringTransducers.rewriteBits]
      rw [← he]
      exact StringTransducers.rewriteBits_polytime ..
    have hEmit : PolyTimeComputable emit :=
      StringTransducers.selfDelim_polytime.comp (hId.tup2 (cvqcPrivate7_constant_polytime _))
    refine ⟨fun w => emit w ++ f w,hEmit.append hf,?_⟩
    intro row
    change emit (unary row) ++ f (unary row) = _
    rw [h]
    rfl

private theorem cvqcPrivate7_routedCnotTileBank_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ i j,
      f (tup [unary i,unary j]) = brickworkTileBankCode ((brickworkRoutedCnotTokens i j).map brickworkCnotTile) := by
  obtain ⟨route,hRoute,hr⟩ := brickworkRoutedCnotTokens_polytime
  choose field hField hF using (fun i : Fin 2 => tupField_polytime i)
  obtain ⟨direction,hDirection,hd⟩ := FiniteStateReadout.bounded_polytime 1
    (fun w => unary (if w.getD 0 false then 5 else 6))
  let token (w : Str) := selfDelim (tup [field 0 w,direction (field 1 w)])
  have hToken : PolyTimeComputable token :=
    StringTransducers.selfDelim_polytime.comp ((hField 0).tup2 (hDirection.comp (hField 1)))
  obtain ⟨map,hMap,hm⟩ := StackMachineComposition.TupleMap.map_polytime hToken
  refine ⟨map ∘ route,hMap.comp hRoute,?_⟩
  intro i j
  change map (route (tup [unary i,unary j])) = _
  rw [hr,hm,List.flatMap_map]
  have hAt (t : ℕ × Bool) : token (brickworkCnotTokenCode t) =
      selfDelim (brickworkTilePlacementCode (brickworkCnotTile t)) := by
    rcases t with ⟨row,b⟩
    change selfDelim (tup [field 0 (tup [unary row,[b]]),direction (field 1 (tup [unary row,[b]]))]) = _
    rw [show field 0 (tup [unary row,[b]]) = unary row from hF 0 ![unary row,[b]],
      show field 1 (tup [unary row,[b]]) = [b] from hF 1 ![unary row,[b]],hd [b] (by simp)]
    cases b <;> rfl
  simp only [brickworkTileBankCode,List.map_map,tup,List.flatMap_map,Function.comp_def,hAt]

private def cvqcPrivate7_localTiles : Fin 5 → List BrickworkTileInstruction :=
  ![[],[.upperH],[.upperT,.upperT],[.upperT],
    [.upperH,.upperT,.upperT,.upperT,.upperT,.upperH]]

/-- Render the active tile records of the actual private option-gate word.
Every gate type uses the same public slot padding in the next phase. -/
theorem brickworkGatePlacements_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (n : ℕ) (g : Option (Instr n)),
      f (brickworkGateSlotCode g) = brickworkTileBankCode (brickworkGatePlacements g) := by
  obtain ⟨pick,hPick,hp⟩ := unaryTupleLookup_polytime
  obtain ⟨cnot,hCnot,hc⟩ := cvqcPrivate7_routedCnotTileBank_polytime
  choose play hPlay hs using (fun i : Fin 5 => cvqcPrivate7_fixedTilePlacement_polytime (cvqcPrivate7_localTiles i))
  choose field hField hF using (fun i : Fin 3 => tupField_polytime i)
  let localCodes (w : Str) := (List.ofFn play).map fun g => g (field 1 w)
  let routed (w : Str) := cnot (tup [field 1 w,field 2 w])
  have hRouted : PolyTimeComputable routed := hCnot.comp ((hField 1).tup2 (hField 2))
  have hLocal : PolyTimeComputable (fun w => tup (localCodes w)) := by
    have h := tuple_polytime ((List.ofFn play).map fun g => g ∘ field 1) (by
      intro f hf
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hg
      exact (hPlay j).comp (hField 1))
    simpa only [localCodes,List.map_map,Function.comp_def] using h
  let casesWord (w : Str) := tup (localCodes w ++ [routed w])
  have hCases : PolyTimeComputable casesWord := by
    have he : casesWord = fun w => tup (localCodes w) ++ selfDelim (routed w) := by
      funext w
      simp [casesWord,tup,List.flatMap_append]
    rw [he]
    exact hLocal.append (StringTransducers.selfDelim_polytime.comp hRouted)
  refine ⟨fun w => pick (tup [field 0 w,casesWord w]),hPick.comp ((hField 0).tup2 hCases),?_⟩
  have hLocalCase (j : Fin 5) (i k : ℕ) :
      pick (tup [field 0 (tup [unary j.val,unary i,unary k]),casesWord (tup [unary j.val,unary i,unary k])]) =
        brickworkTileBankCode ((cvqcPrivate7_localTiles j).map (fun t => (i,t))) := by
    let w := tup [unary j.val,unary i,unary k]
    let xs := localCodes w ++ [routed w]
    have hj : j.val < (localCodes w).length := by simp [localCodes]
    have hx : j.val < xs.length := by simp [xs,localCodes]; omega
    change pick (tup [field 0 w,tup xs]) = _
    rw [show field 0 w = unary j.val from hF 0 ![unary j.val,unary i,unary k],hp xs j.val hx]
    change (localCodes w ++ [routed w])[j.val] = _
    rw [List.getElem_append_left hj]
    change ((List.ofFn play).map (fun g => g (field 1 w)))[j.val] = _
    rw [List.getElem_map,List.getElem_ofFn,show field 1 w = unary i from hF 1 ![unary j.val,unary i,unary k]]
    exact hs j i
  intro n g
  cases g with
  | none => exact hLocalCase 0 0 0
  | some g =>
    cases g with
    | h i => exact hLocalCase 1 i.val 0
    | s i => exact hLocalCase 2 i.val 0
    | t i => exact hLocalCase 3 i.val 0
    | x i => exact hLocalCase 4 i.val 0
    | cnot i j h =>
      let w := tup [unary 5,unary i.val,unary j.val]
      let xs := localCodes w ++ [routed w]
      have hLen : (localCodes w).length = 5 := by simp [localCodes]
      have hBound : 5 < xs.length := by simp [xs,hLen]
      change pick (tup [field 0 w,tup xs]) = _
      rw [show field 0 w = unary 5 from hF 0 ![unary 5,unary i.val,unary j.val],hp xs 5 hBound]
      change (localCodes w ++ [routed w])[5] = _
      have hR : (localCodes w ++ [routed w])[5] = routed w := by
        rw [List.getElem_append_right (by rw [hLen])]
        simp
      rw [hR]
      change cnot (tup [field 1 w,field 2 w]) = _
      rw [show field 1 w = unary i.val from hF 1 ![unary 5,unary i.val,unary j.val],
        show field 2 w = unary j.val from hF 2 ![unary 5,unary i.val,unary j.val],hc]
      rfl

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_BrickworkNativeSlotEncoding


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- Active instructions from a serialized native circuit fill one
brickwork slot each, in their original execution order. -/
theorem brickworkNativeSlots_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (n : ℕ) (c : Layered n),
      f (encCirc c) = tup (c.flatten.map (brickworkGateSlotCode ∘ some)) := by
  obtain ⟨flatten,hFlatten,hf⟩ := CircuitCodeParser.flattenCode_polytime
  obtain ⟨records,hRecords,hr⟩ := SourceGateRecords.normalizedRecords_polytime
  choose field hField hF using (fun i : Fin 3 => tupField_polytime i)
  let inc := StringTransducers.rewriteBits [true] [] (fun b => [b])
  have hInc : PolyTimeComputable inc := StringTransducers.rewriteBits_polytime ..
  let raise (w : Str) := selfDelim (tup [inc (field 0 w),field 1 w,field 2 w])
  have hRaise : PolyTimeComputable raise := by
    apply StringTransducers.selfDelim_polytime.comp
    apply tuple_polytime [inc ∘ field 0,field 1,field 2]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact hInc.comp (hField 0)
    · exact hField 1
    · exact hField 2
  obtain ⟨map,hMap,hm⟩ := StackMachineComposition.TupleMap.map_polytime hRaise
  refine ⟨map ∘ records ∘ flatten,hMap.comp (hRecords.comp hFlatten),?_⟩
  intro n c
  change map (records (flatten (encCirc c))) = _
  rw [hf,CircuitCodeParser.flattenCode,hr,hm,List.flatMap_map]
  have hRecord (op i j : ℕ) : raise (SourceGateRecords.record op i j) =
      selfDelim (tup [unary (op+1),unary i,unary j]) := by
    let w := SourceGateRecords.record op i j
    change selfDelim (tup [inc (field 0 w),field 1 w,field 2 w]) = _
    rw [show field 0 w = unary op from hF 0 ![unary op,unary i,unary j],
      show field 1 w = unary i from hF 1 ![unary op,unary i,unary j],
      show field 2 w = unary j from hF 2 ![unary op,unary i,unary j]]
    simp [inc,StringTransducers.rewriteBits,unary,List.replicate_succ]
  have hOne (g : Instr n) : raise (SourceGateRecords.gateRecord g) = selfDelim (brickworkGateSlotCode (some g)) := by
    cases g <;> exact hRecord _ _ _
  simp only [tup,List.flatMap_map,Function.comp_def,hOne]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_BrickworkSecretSwapProgram


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic NativeControlledGates

private def cvqcPrivate9_embedSlot {n m : ℕ} (e : Fin n ↪ Fin m) : Option (Instr n) → Option (Instr m) :=
  Option.map (Steane.embedInstr e)

private theorem cvqcPrivate9_fixedSlotTemplate_polytime {n : ℕ} (gs : List (Option (Instr n))) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (m : ℕ) (e : Fin n ↪ Fin m),
      f (tup (List.ofFn fun i => unary (e i).val)) = tup ((gs.map (cvqcPrivate9_embedSlot e)).map brickworkGateSlotCode) := by
  choose field hField hF using (fun i : Fin n => tupField_polytime i)
  let fixed (s : Str) := StringTransducers.rewriteBits s [] (fun _ => [])
  have hFixed (s : Str) : PolyTimeComputable (fixed s) := StringTransducers.rewriteBits_polytime ..
  have hf (s w : Str) : fixed s w = s := by simp [fixed,StringTransducers.rewriteBits]
  have hRecord : ∀ g : Option (Instr n), ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (m : ℕ) (e : Fin n ↪ Fin m),
      f (tup (List.ofFn fun i => unary (e i).val)) = selfDelim (brickworkGateSlotCode (cvqcPrivate9_embedSlot e g)) := by
    have hOne (op : ℕ) (i : Fin n) : PolyTimeComputable
        (fun w => selfDelim (tup [fixed (unary op) w,field i w,fixed (unary 0) w])) := by
      apply StringTransducers.selfDelim_polytime.comp
      apply tuple_polytime [fixed (unary op),field i,fixed (unary 0)]
      intro g hg
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
      rcases hg with rfl | rfl | rfl
      · apply hFixed
      · exact hField i
      · apply hFixed
    have hEval (op : ℕ) (i : Fin n) {m : ℕ} (e : Fin n ↪ Fin m) :
        let w := tup (List.ofFn fun i => unary (e i).val)
        selfDelim (tup [fixed (unary op) w,field i w,fixed (unary 0) w]) =
          selfDelim (tup [unary op,unary (e i).val,unary 0]) := by
      intro w
      rw [hf,hf,show field i w = unary (e i).val from hF i (fun i => unary (e i).val)]
    intro g
    cases g with
    | none =>
      refine ⟨fixed (selfDelim (brickworkGateSlotCode (n := n) none)),hFixed _,?_⟩
      intro m e
      rw [hf]
      rfl
    | some g =>
      cases g with
      | h i => exact ⟨_,hOne 1 i,fun m e => hEval 1 i e⟩
      | s i => exact ⟨_,hOne 2 i,fun m e => hEval 2 i e⟩
      | t i => exact ⟨_,hOne 3 i,fun m e => hEval 3 i e⟩
      | x i => exact ⟨_,hOne 4 i,fun m e => hEval 4 i e⟩
      | cnot i j h =>
        let emit (w : Str) := selfDelim (tup [fixed (unary 5) w,field i w,field j w])
        have hEmit : PolyTimeComputable emit := by
          apply StringTransducers.selfDelim_polytime.comp
          apply tuple_polytime [fixed (unary 5),field i,field j]
          intro f hf
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
          rcases hf with rfl | rfl | rfl
          · apply hFixed
          · exact hField i
          · exact hField j
        refine ⟨emit,hEmit,?_⟩
        intro m e
        let w := tup (List.ofFn fun i => unary (e i).val)
        change selfDelim (tup [fixed (unary 5) w,field i w,field j w]) =
          selfDelim (tup [unary 5,unary (e i).val,unary (e j).val])
        rw [hf,show field i w = unary (e i).val from hF i (fun i => unary (e i).val),
          show field j w = unary (e j).val from hF j (fun i => unary (e i).val)]
  induction gs with
  | nil => exact ⟨fixed [],hFixed [],fun m e => hf [] _⟩
  | cons g gs ih =>
    obtain ⟨head,hHead,hh⟩ := hRecord g
    obtain ⟨tail,hTail,ht⟩ := ih
    refine ⟨fun w => head w ++ tail w,hHead.append hTail,?_⟩
    intro m e
    change head (tup (List.ofFn fun i => unary (e i).val)) ++ tail (tup (List.ofFn fun i => unary (e i).val)) = _
    rw [hh,ht]
    rfl

def threeWireSwap (b : Bool) : List (Option (Instr 3)) :=
  fixedSecretControlledSwap 2 0 1 (by decide) (by decide) (by decide) b

private theorem cvqcPrivate9_nativeCCZ_embed {n m : ℕ} (e : Fin n ↪ Fin m) (i j k : Fin n) (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) :
    (nativeCCZWord i j k hij hik hjk).map (Steane.embedInstr e) =
      nativeCCZWord (e i) (e j) (e k) (e.injective.ne hij) (e.injective.ne hik) (e.injective.ne hjk) := by
  have h := congrArg List.flatten (nativeLayeredWord_embed e [RealInstr.ccz i j k])
  have hDistinct : i ≠ j ∧ i ≠ k ∧ j ≠ k := ⟨hij,hik,hjk⟩
  have hImage : e i ≠ e j ∧ e i ≠ e k ∧ e j ≠ e k :=
    ⟨e.injective.ne hij,e.injective.ne hik,e.injective.ne hjk⟩
  have hFlat {n : ℕ} (w : List (Instr n)) : (w.map fun g => [g]).flatten = w := by
    simpa only [List.flatMap] using List.flatMap_singleton' w
  have hFlattenMap (w : List (Instr n)) :
      (w.map fun g => [Steane.embedInstr e g]).flatten = w.map (Steane.embedInstr e) := by
    have h := hFlat (w.map (Steane.embedInstr e))
    simpa only [List.map_map,Function.comp_def] using h
  simpa only [nativeLayeredWord,singletonLayers,List.flatten_cons,List.flatten_nil,List.append_nil,List.map_cons,
    RealInstr.embed,nativeGateWord,dif_pos hDistinct,dif_pos hImage,List.flatMap_cons,List.flatMap_nil,
    Steane.embedCircuit,List.map_map,Function.comp_def,List.map_singleton,List.map_nil,hFlat,hFlattenMap] using h.symm

theorem threeWireSwap_embed {n : ℕ} (e : Fin 3 ↪ Fin n) (b : Bool) :
    (threeWireSwap b).map (cvqcPrivate9_embedSlot e) =
      fixedSecretControlledSwap (e 2) (e 0) (e 1) (e.injective.ne (by decide))
        (e.injective.ne (by decide)) (e.injective.ne (by decide)) b := by
  cases b <;>
    simp only [threeWireSwap,fixedSecretControlledSwap,secretControlPhaseSlots,controlledSwap,toffoli,
      List.map_append,List.map_cons,List.map_nil,List.map_replicate,List.map_map,Function.comp_def,cvqcPrivate9_embedSlot,
      Option.map_none,Option.map_some,Bool.false_eq_true,if_false,if_true]
  all_goals
    have h := congrArg (List.map some) (cvqcPrivate9_nativeCCZ_embed e (2 : Fin 3) 1 0 (by decide) (by decide) (by decide))
    rw [List.map_map,Function.comp_def] at h
    rw [h]
    rfl

/-- The actual 49-slot controlled-swap template with a private enable
bit, instantiated at any three distinct physical addresses. -/
theorem brickworkSecretSwapSlots_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (n : ℕ) (e : Fin 3 ↪ Fin n) (b : Bool),
      f (tup [tup (List.ofFn fun i => unary (e i).val),[b]]) =
        tup ((fixedSecretControlledSwap (e 2) (e 0) (e 1) (e.injective.ne (by decide))
          (e.injective.ne (by decide)) (e.injective.ne (by decide)) b).map brickworkGateSlotCode) := by
  obtain ⟨disabled,hDisabled,hd⟩ := cvqcPrivate9_fixedSlotTemplate_polytime (threeWireSwap false)
  obtain ⟨enabled,hEnabled,he⟩ := cvqcPrivate9_fixedSlotTemplate_polytime (threeWireSwap true)
  obtain ⟨select,hSelect,hs⟩ := FiniteStateReadout.bounded_polytime 1 (fun w => unary (w.getD 0 false).toNat)
  obtain ⟨pick,hPick,hp⟩ := unaryTupleLookup_polytime
  choose field hField hF using (fun i : Fin 2 => tupField_polytime i)
  refine ⟨fun w => pick (tup [select (field 1 w),tup [disabled (field 0 w),enabled (field 0 w)]]),
    hPick.comp ((hSelect.comp (hField 1)).tup2 ((hDisabled.comp (hField 0)).tup2 (hEnabled.comp (hField 0)))),?_⟩
  intro n e b
  let address := tup (List.ofFn fun i => unary (e i).val)
  let w := tup [address,[b]]
  change pick (tup [select (field 1 w),tup [disabled (field 0 w),enabled (field 0 w)]]) = _
  rw [show field 1 w = [b] from hF 1 ![address,[b]],show field 0 w = address from hF 0 ![address,[b]],
    hs [b] (by simp)]
  cases b
  · rw [show unary ([false].getD 0 false).toNat = unary 0 from rfl,
      hp [disabled address,enabled address] 0 (by simp)]
    rw [show [disabled address,enabled address][0] = disabled address from rfl,hd,threeWireSwap_embed]
  · rw [show unary ([true].getD 0 false).toNat = unary 1 from rfl,
      hp [disabled address,enabled address] 1 (by simp)]
    rw [show [disabled address,enabled address][1] = enabled address from rfl,he,threeWireSwap_embed]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_BrickworkGateSlotProgram


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic HNTest

private def cvqcPrivate10_brickworkRawAngles {rows : ℕ} (hr : 2 ≤ rows) (strips : List (BrickworkStripPair rows)) : List (ZMod 8) :=
  (brickworkAngleColumns hr strips).flatMap List.ofFn

private theorem cvqcPrivate10_brickworkRawAngles_append {rows : ℕ} (hr : 2 ≤ rows) (a b : List (BrickworkStripPair rows)) :
    cvqcPrivate10_brickworkRawAngles hr (a++b) = cvqcPrivate10_brickworkRawAngles hr a ++ cvqcPrivate10_brickworkRawAngles hr b := by
  simp only [cvqcPrivate10_brickworkRawAngles,brickworkAngleColumns,realCopyBrickworkActions,List.flatMap_append,List.filterMap_append]

private theorem cvqcPrivate10_brickworkRawAngles_blank {rows : ℕ} (hr : 2 ≤ rows) (l : ℕ) :
    cvqcPrivate10_brickworkRawAngles hr (List.replicate l (BrickworkStripPair.idle rows)) = List.replicate (l*(8*rows)) 0 := by
  induction l with
  | zero => simp only [List.replicate_zero,Nat.zero_mul]; rfl
  | succ l ih =>
    rw [List.replicate_succ,show BrickworkStripPair.idle rows :: List.replicate l (BrickworkStripPair.idle rows) =
      [BrickworkStripPair.idle rows] ++ List.replicate l (BrickworkStripPair.idle rows) from rfl,
      cvqcPrivate10_brickworkRawAngles_append,ih,show cvqcPrivate10_brickworkRawAngles hr [BrickworkStripPair.idle rows] =
        List.replicate (8*rows) 0 from brickworkAngleColumns_idle hr,← List.replicate_add]
    congr 1
    exact (Nat.add_comm _ _).trans (Nat.succ_mul l (8*rows)).symm

private theorem cvqcPrivate10_mbqcAnglesWord_append (a b : List (ZMod 8)) :
    mbqcAnglesWord (a++b) = mbqcAnglesWord a ++ mbqcAnglesWord b := by
  simp only [mbqcAnglesWord,List.map_append,tup,List.flatMap_append]

/-- A single gate slot has the same logical tiles as the unpadded
compiler, followed by the precise number of fully idle strip pairs. -/
theorem brickworkGateSlot_rawAngles {n : ℕ} (g : Option (Instr n)) :
    cvqcPrivate10_brickworkRawAngles (by omega) (brickworkGateSlot g) =
      brickworkTileBankAngles (n+2) (brickworkGatePlacements g) ++
        List.replicate ((brickworkGateSlotStrips n-(brickworkGatePlacements g).length)*(8*(n+2))) 0 := by
  have hAngles := brickworkCompiledPlacements_angles [g.toList]
  have hRaw : cvqcPrivate10_brickworkRawAngles (by omega) (brickworkCompiledStrips [g.toList]) =
      brickworkTileBankAngles (n+2) (brickworkGatePlacements g) := by
    change cvqcPrivate10_brickworkRawAngles (by omega) (brickworkCompiledStrips [g.toList]) ++ List.replicate (n+2) 0 =
      brickworkTileBankAngles (n+2) (brickworkCompiledPlacements [g.toList]) ++ List.replicate (n+2) 0 at hAngles
    rw [brickworkCompiledPlacements_gateSlot] at hAngles
    exact List.append_cancel_right hAngles
  have hSize : (brickworkCompiledStrips [g.toList]).length = (brickworkGatePlacements g).length := by
    rw [← brickworkCompiledPlacements_gateSlot]
    simp [brickworkCompiledStrips,brickworkCompiledPlacements,BrickworkPairGate.tilePlacements,List.length_flatMap]
  rw [brickworkGateSlot,brickworkFixedStrips,cvqcPrivate10_brickworkRawAngles_append,cvqcPrivate10_brickworkRawAngles_blank,hRaw,hSize]

private theorem cvqcPrivate10_zeroAngleWord_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ n, f (unary n) = mbqcAnglesWord (List.replicate n 0) := by
  let code := selfDelim (brickworkAngleCode 0)
  let f := StringTransducers.rewriteBits [] [] (fun _ => code)
  refine ⟨f,StringTransducers.rewriteBits_polytime ..,?_⟩
  intro n
  simp only [f,StringTransducers.rewriteBits,unary,List.nil_append,List.append_nil,
    mbqcAnglesWord,List.map_replicate,tup]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.replicate_succ,List.flatMap_cons,List.flatMap_cons,ih]
    rfl

private theorem cvqcPrivate10_placementCount_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ ts, f (brickworkTileBankCode ts) = unary ts.length := by
  let one := StringTransducers.rewriteBits [true] [] (fun _ => [])
  have hOne : PolyTimeComputable one := StringTransducers.rewriteBits_polytime ..
  obtain ⟨f,hf,h⟩ := StackMachineComposition.TupleMap.map_polytime hOne
  refine ⟨f,hf,?_⟩
  intro ts
  rw [brickworkTileBankCode,h,List.flatMap_map]
  have hOneEq (w : Str) : one w = [true] := by simp [one,StringTransducers.rewriteBits]
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.flatMap_cons,hOneEq,ih]
    rfl

private theorem cvqcPrivate10_slotInactiveAngles_program :
    HasProgram (fun a : Fin 2 → ℕ => (brickworkGateSlotStrips (a 0)-a 1)*(8*(a 0+2))) := by
  let n := argument (0 : Fin 2)
  let width := add n (constant 2)
  have hSlots : HasProgram (fun a : Fin 2 → ℕ => brickworkGateSlotStrips (a 0)) :=
    mul (constant 6) (add (mul (constant 12) width) (constant 1))
  exact mul (sub hSlots (argument 1)) (mul (constant 8) width)

/-- Compile the angle bank of a single native gate, including unused
positions inside its fixed public slot. -/
theorem brickworkGateSlotAngleWord_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ n (g : Option (Instr n)),
      f (tup [unary n,brickworkGateSlotCode g]) =
        mbqcAnglesWord (cvqcPrivate10_brickworkRawAngles (by omega) (brickworkGateSlot g)) := by
  obtain ⟨placements,hPlacements,hp⟩ := brickworkGatePlacements_polytime
  obtain ⟨active,hActive,ha⟩ := brickworkTileBankAngles_polytime
  obtain ⟨count,hCount,hc⟩ := cvqcPrivate10_placementCount_polytime
  obtain ⟨inactive,hInactive,hi⟩ := cvqcPrivate10_slotInactiveAngles_program
  obtain ⟨zero,hZero,hz⟩ := cvqcPrivate10_zeroAngleWord_polytime
  choose field hField hF using (fun i : Fin 2 => tupField_polytime i)
  let width := StringTransducers.rewriteBits [true,true] [] (fun b => [b])
  have hWidth : PolyTimeComputable width := StringTransducers.rewriteBits_polytime ..
  let tiles := placements ∘ field 1
  have hTiles : PolyTimeComputable tiles := hPlacements.comp (hField 1)
  let live (w : Str) := active (tup [width (field 0 w),tiles w])
  have hLive : PolyTimeComputable live := hActive.comp ((hWidth.comp (hField 0)).tup2 hTiles)
  let tail (w : Str) := zero (inactive (tup [field 0 w,count (tiles w)]))
  have hTail : PolyTimeComputable tail := hZero.comp (hInactive.comp ((hField 0).tup2 (hCount.comp hTiles)))
  refine ⟨fun w => live w ++ tail w,hLive.append hTail,?_⟩
  intro n g
  let w := tup [unary n,brickworkGateSlotCode g]
  have hn : field 0 w = unary n := hF 0 ![unary n,brickworkGateSlotCode g]
  have hT : tiles w = brickworkTileBankCode (brickworkGatePlacements g) := by
    change placements (field 1 w) = _
    rw [show field 1 w = brickworkGateSlotCode g from hF 1 ![unary n,brickworkGateSlotCode g],hp]
  have hWide : width (field 0 w) = unary (n+2) := by
    rw [hn]
    simp [width,StringTransducers.rewriteBits,unary,List.replicate_succ]
  have hAct : live w = mbqcAnglesWord (brickworkTileBankAngles (n+2) (brickworkGatePlacements g)) := by
    change active (tup [width (field 0 w),tiles w]) = _
    rw [hWide,hT,ha]
  have hPad : tail w =
      mbqcAnglesWord (List.replicate ((brickworkGateSlotStrips n-(brickworkGatePlacements g).length)*(8*(n+2))) 0) := by
    change zero (inactive (tup [field 0 w,count (tiles w)])) = _
    rw [hn,hT,hc]
    rw [show inactive (tup [unary n,unary (brickworkGatePlacements g).length]) =
      unary ((brickworkGateSlotStrips n-(brickworkGatePlacements g).length)*(8*(n+2))) from
      hi ![n,(brickworkGatePlacements g).length],hz]
  change live w ++ tail w = _
  rw [hAct,hPad,brickworkGateSlot_rawAngles,cvqcPrivate10_mbqcAnglesWord_append]

/-- Generate the full fixed-slot angle bank in the same encoding used
by the private MBQC plans. The terminal column is appended once. -/
theorem brickworkFixedGateSlotsAngleWord_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (n : ℕ) (gs : List (Option (Instr n))),
      f (tup [unary n,tup (gs.map brickworkGateSlotCode)]) =
        mbqcAnglesWord (brickworkMBQCAngles (by omega) (brickworkFixedGateSlots gs)) := by
  obtain ⟨gate,hGate,hg⟩ := brickworkGateSlotAngleWord_polytime
  obtain ⟨join,hJoin,hj⟩ := TupleSharedHeader.prependHeader_polytime
  obtain ⟨map,hMap,hm⟩ := StackMachineComposition.TupleMap.map_polytime hGate
  obtain ⟨zero,hZero,hz⟩ := cvqcPrivate10_zeroAngleWord_polytime
  choose field hField hF using (fun i : Fin 2 => tupField_polytime i)
  let width := StringTransducers.rewriteBits [true,true] [] (fun b => [b])
  have hWidth : PolyTimeComputable width := StringTransducers.rewriteBits_polytime ..
  let tokens (w : Str) := join (selfDelim (field 0 w) ++ field 1 w)
  have hTokens : PolyTimeComputable tokens :=
    hJoin.comp ((StringTransducers.selfDelim_polytime.comp (hField 0)).append (hField 1))
  refine ⟨fun w => map (tokens w) ++ zero (width (field 0 w)),
    (hMap.comp hTokens).append (hZero.comp (hWidth.comp (hField 0))),?_⟩
  intro n gs
  let t := tup (gs.map brickworkGateSlotCode)
  let w := tup [unary n,t]
  have hW : field 0 w = unary n := hF 0 ![unary n,t]
  have hT : field 1 w = t := hF 1 ![unary n,t]
  have hPlans : map (tokens w) =
      mbqcAnglesWord (cvqcPrivate10_brickworkRawAngles (by omega) (brickworkFixedGateSlots gs)) := by
    change map (join (selfDelim (field 0 w) ++ field 1 w)) = _
    rw [hW,hT,show t = tup (gs.map brickworkGateSlotCode) from rfl,hj,hm,List.flatMap_map,List.flatMap_map]
    clear hW hT w t
    induction gs with
    | nil => rfl
    | cons g gs ih =>
      rw [List.flatMap_cons,hg n g,ih]
      change _ = mbqcAnglesWord (cvqcPrivate10_brickworkRawAngles (by omega) (brickworkGateSlot g ++ brickworkFixedGateSlots gs))
      rw [cvqcPrivate10_brickworkRawAngles_append,cvqcPrivate10_mbqcAnglesWord_append]
  have hTerminal : width (field 0 w) = unary (n+2) := by
    rw [hW]
    simp [width,StringTransducers.rewriteBits,unary,List.replicate_succ]
  change map (tokens w) ++ zero (width (field 0 w)) = _
  rw [hPlans,hTerminal,hz,← cvqcPrivate10_mbqcAnglesWord_append]
  rfl

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_FramedListUpdate


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- Replace one existing field of a framed list in polynomial time. The
output has the same number of fields, including when the new field is empty
or has a different length. -/
theorem framedListSet_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (items : List Str) (i : ℕ) (value : Str), i < items.length →
      f (tup [tup items,unary i,value]) = tup (items.set i value) := by
  obtain ⟨slice,hSlice,hs⟩ := framedListSlice_polytime
  obtain ⟨count,hCount,hc⟩ := NativeProgramEncoding.count_rows_polytime
  obtain ⟨diff,hDiff,hd⟩ := sub (argument (0 : Fin 2)) (argument 1)
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  let zero := StringTransducers.rewriteBits [] [] (fun _ => [])
  have hZero : PolyTimeComputable zero := StringTransducers.rewriteBits_polytime ..
  let before (w : Str) := slice (tup [tup [field 0 w,zero w],field 1 w])
  have hBefore : PolyTimeComputable before := hSlice.comp (((hField 0).tup2 hZero).tup2 (hField 1))
  let next := (fun w => true :: w) ∘ field 1
  have hNext : PolyTimeComputable next := (StringTransducers.prepend_polytime [true]).comp (hField 1)
  let rest (w : Str) := diff (tup [count (field 0 w),next w])
  have hRest : PolyTimeComputable rest := hDiff.comp ((hCount.comp (hField 0)).tup2 hNext)
  let after (w : Str) := slice (tup [tup [field 0 w,next w],rest w])
  have hAfter : PolyTimeComputable after := hSlice.comp (((hField 0).tup2 hNext).tup2 hRest)
  let middle := selfDelim ∘ field 2
  have hMiddle : PolyTimeComputable middle := StringTransducers.selfDelim_polytime.comp (hField 2)
  refine ⟨fun w => before w ++ middle w ++ after w,(hBefore.append hMiddle).append hAfter,?_⟩
  intro items i value hi
  let w := tup [tup items,unary i,value]
  have h0 : field 0 w = tup items := hF 0 ![tup items,unary i,value]
  have h1 : field 1 w = unary i := hF 1 ![tup items,unary i,value]
  have h2 : field 2 w = value := hF 2 ![tup items,unary i,value]
  have hi' : i+1 ≤ items.length := hi
  have hz : zero w = unary 0 := by simp [zero,unary,StringTransducers.rewriteBits]
  have hNext' : next w = unary (i+1) := by
    change true :: field 1 w = _
    rw [h1]
    rfl
  have hBefore' : before w = tup (items.take i) := by
    change slice (tup [tup [field 0 w,zero w],field 1 w]) = _
    rw [h0,h1,hz,hs items 0 i (by simpa only [Nat.zero_add] using hi.le),List.drop_zero]
  have hRest' : rest w = unary (items.length-(i+1)) := by
    change diff (tup [count (field 0 w),next w]) = _
    rw [h0,hNext',hc]
    exact hd ![items.length,i+1]
  have hAfter' : after w = tup (items.drop (i+1)) := by
    change slice (tup [tup [field 0 w,next w],rest w]) = _
    rw [h0,hNext',hRest',hs items (i+1) (items.length-(i+1)) (by omega)]
    rw [← List.length_drop,List.take_length]
  have hMiddle' : middle w = selfDelim value := congrArg selfDelim h2
  change before w ++ middle w ++ after w = _
  rw [hBefore',hMiddle',hAfter',List.set_eq_take_cons_drop value hi]
  simp only [tup,List.flatMap_append,List.flatMap_cons,List.append_assoc]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_BrickworkPermutationExecution


set_option autoImplicit false
set_option maxHeartbeats 2100000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity

private theorem cvqcPrivate12_adjacentSwitch_eq_set {α : Type*} (xs : List α) (i : ℕ) (h : i+1 < xs.length) :
    adjacentSwitch i xs = (xs.set i xs[i+1]).set (i+1) (xs[i]'(by omega)) := by
  induction i generalizing xs with
  | zero =>
    cases xs with
    | nil => simp at h
    | cons a xs =>
      cases xs with
      | nil => simp at h
      | cons b xs => rfl
  | succ i ih =>
    cases xs with
    | nil => simp at h
    | cons a xs =>
      have ht : i+1 < xs.length := by simp only [List.length_cons] at h; omega
      change a :: adjacentSwitch i xs = a :: (xs.set i xs[i+1]).set (i+1) (xs[i]'(by omega))
      rw [ih xs ht]

private def cvqcPrivate12_neighboringBasis {n : ℕ} (s : ℕ × Bool) (h : s.1+1 < n) (x : Qubits (n+1)) : Qubits (n+1) :=
  secretSwapBasis (Fin.castSucc ⟨s.1,by omega⟩) (Fin.castSucc ⟨s.1+1,h⟩) s.2 x

private theorem cvqcPrivate12_neighboringBasis_involutive {n : ℕ} (s : ℕ × Bool) (h : s.1+1 < n) (x : Qubits (n+1)) :
    cvqcPrivate12_neighboringBasis s h (cvqcPrivate12_neighboringBasis s h x) = x := by
  let a : Fin (n+1) := Fin.castSucc ⟨s.1,by omega⟩
  let b : Fin (n+1) := Fin.castSucc ⟨s.1+1,h⟩
  have hab : a ≠ b := by intro he; have hv := congrArg Fin.val he; change s.1 = s.1+1 at hv; omega
  have hSwap (y : Qubits (n+1)) : secretSwapBasis a b true y = y ∘ Equiv.swap a b := by
    funext j
    by_cases ha : j = a
    · subst j
      simp [secretSwapBasis,Function.update_of_ne hab]
    · by_cases hb : j = b
      · subst j
        simp [secretSwapBasis]
      · simp [secretSwapBasis,Function.update_of_ne ha,Function.update_of_ne hb,Equiv.swap_apply_of_ne_of_ne ha hb]
  change secretSwapBasis a b s.2 (secretSwapBasis a b s.2 x) = x
  cases hb : s.2
  · rfl
  · rw [hSwap,hSwap]
    exact funext fun j => congrArg x (Equiv.swap_apply_self a b j)

private theorem cvqcPrivate12_neighboringBasis_last {n : ℕ} (s : ℕ × Bool) (h : s.1+1 < n) (x : Qubits (n+1)) :
    cvqcPrivate12_neighboringBasis s h x (Fin.last n) = x (Fin.last n) := by
  have ha : Fin.last n ≠ (⟨s.1,by omega⟩ : Fin n).castSucc := (Fin.castSucc_lt_last _).ne.symm
  have hb : Fin.last n ≠ (⟨s.1+1,h⟩ : Fin n).castSucc := (Fin.castSucc_lt_last _).ne.symm
  unfold cvqcPrivate12_neighboringBasis secretSwapBasis
  cases he : s.2
  · rfl
  · rw [if_pos rfl,Function.update_of_ne hb,Function.update_of_ne ha]

private theorem cvqcPrivate12_neighboringBasis_rows {n : ℕ} (s : ℕ × Bool) (h : s.1+1 < n) (x : Qubits (n+1)) :
    List.ofFn (cvqcPrivate12_neighboringBasis s h x ∘ Fin.castSucc) =
      if s.2 then adjacentSwitch s.1 (List.ofFn (x ∘ Fin.castSucc)) else List.ofFn (x ∘ Fin.castSucc) := by
  cases he : s.2
  · simp [cvqcPrivate12_neighboringBasis,secretSwapBasis,he]
  · simp only [if_true]
    rw [cvqcPrivate12_adjacentSwitch_eq_set _ _ (by simpa only [List.length_ofFn] using h)]
    apply List.ext_getElem
    · simp only [List.length_ofFn,List.length_set]
    · intro j hj _
      simp only [List.getElem_set,List.getElem_ofFn,cvqcPrivate12_neighboringBasis,secretSwapBasis,he,if_true,Function.comp_apply]
      have hj' : j < n := by simpa only [List.length_ofFn] using hj
      let target := (⟨j,hj'⟩ : Fin n).castSucc
      let a := (⟨s.1,by omega⟩ : Fin n).castSucc
      let b := (⟨s.1+1,h⟩ : Fin n).castSucc
      change Function.update (Function.update x a (x b)) b (x a) target = _
      by_cases hc : s.1+1 = j
      · have hb : target = b := Fin.ext hc.symm
        simp [hb,hc]
        rfl
      · have hb : target ≠ b := fun e => hc (congrArg Fin.val e).symm
        rw [Function.update_of_ne hb,if_neg hc]
        by_cases hd : s.1 = j
        · have ha : target = a := Fin.ext hd.symm
          simp [ha,hd]
          exact congrArg x (Fin.ext (by change s.1+1 = j+1; omega))
        · have ha : target ≠ a := fun e => hd (congrArg Fin.val e).symm
          rw [Function.update_of_ne ha,if_neg hd]

/-- The literal fixed quantum permutation moves data position `i` to
`π i` and restores its shared plus control. The data may be coherent. -/
theorem runFixedSecretPermutationSlots {n : ℕ} (π : Equiv.Perm (Fin n)) (ψ : QState (n+1))
    (hPlus : ∀ x bit, ψ (Function.update x (Fin.last n) bit) = ψ x) (x : Qubits (n+1)) :
    runLayer ((fixedSecretPermutationSlots π).filterMap id) ψ x =
      ψ (Fin.lastCases (x (Fin.last n)) (fun i => x ((π i).castSucc))) := by
  let S := {s // s ∈ fixedAdjacentSwitches (List.ofFn π)}
  let specs : List S := (fixedAdjacentSwitches (List.ofFn π)).attach
  let legal (s : S) := neighboringSlot_inBounds π s.val s.property
  let move (x : Qubits (n+1)) (s : S) := cvqcPrivate12_neighboringBasis s.val (legal s) x
  let word (s : S) := (expandPermutationSwitch s.val (legal s)).filterMap id
  have hMove (s : S) (φ : QState (n+1)) (hf : ∀ y bit, φ (Function.update y (Fin.last n) bit) = φ y)
      (y : Qubits (n+1)) : runLayer (word s) φ y = φ (move y s) :=
    runFixedSecretControlledSwap _ _ _ _ _ _ _ _ hf y
  have hRest (s : S) (φ : QState (n+1)) (hf : ∀ y bit, φ (Function.update y (Fin.last n) bit) = φ y)
      (y : Qubits (n+1)) (bit : Bool) : runLayer (word s) φ (Function.update y (Fin.last n) bit) = runLayer (word s) φ y := by
    rw [hMove s φ hf,hMove s φ hf]
    show φ (cvqcPrivate12_neighboringBasis s.val (legal s) (Function.update y (Fin.last n) bit)) = _
    unfold cvqcPrivate12_neighboringBasis
    rw [secretSwapBasis_update_control _ _ _ (Fin.castSucc_lt_last _).ne.symm (Fin.castSucc_lt_last _).ne.symm,hf]
    rfl
  have hRun (ss : List S) (φ : QState (n+1)) (hf : ∀ y bit, φ (Function.update y (Fin.last n) bit) = φ y)
      (y : Qubits (n+1)) : runLayer (ss.flatMap word) φ (ss.foldl move y) = φ y := by
    induction ss generalizing φ y with
    | nil => rfl
    | cons s ss ih =>
      rw [List.flatMap_cons,List.foldl_cons,show runLayer (word s ++ ss.flatMap word) φ =
        runLayer (ss.flatMap word) (runLayer (word s) φ) from List.foldl_append ..,ih _ (hRest s φ hf),hMove s φ hf]
      exact congrArg φ (cvqcPrivate12_neighboringBasis_involutive s.val (legal s) y)
  have hRows (ss : List S) (y : Qubits (n+1)) :
      List.ofFn (ss.foldl move y ∘ Fin.castSucc) = runAdjacentSwitches (ss.map Subtype.val) (List.ofFn (y ∘ Fin.castSucc)) := by
    induction ss generalizing y with
    | nil => rfl
    | cons s ss ih =>
      simp only [List.foldl_cons,List.map_cons,runAdjacentSwitches]
      rw [ih,cvqcPrivate12_neighboringBasis_rows]
      rfl
  have hControl (ss : List S) (y : Qubits (n+1)) : (ss.foldl move y) (Fin.last n) = y (Fin.last n) := by
    induction ss generalizing y with
    | nil => rfl
    | cons s ss ih => exact (ih (move y s)).trans (cvqcPrivate12_neighboringBasis_last s.val (legal s) y)
  let y : Qubits (n+1) := Fin.lastCases (x (Fin.last n)) (fun i => x ((π i).castSucc))
  have hData : List.ofFn (specs.foldl move y ∘ Fin.castSucc) = List.ofFn (x ∘ Fin.castSucc) := by
    have hSpecs : specs.map Subtype.val = fixedAdjacentSwitches (List.ofFn π) := by
      simpa only [specs,id_eq,List.map_id] using (List.attach_map_val (l := fixedAdjacentSwitches (List.ofFn π)) (f := id))
    rw [hRows,hSpecs]
    have hSource : List.ofFn (y ∘ Fin.castSucc) = (List.finRange n).map (y ∘ Fin.castSucc) := List.ofFn_eq_map
    rw [hSource,← runAdjacentSwitches_map,runFixedAdjacentPermutation,List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    simp only [Function.comp_apply,y,Fin.lastCases_castSucc,Equiv.apply_symm_apply]
  have hy : specs.foldl move y = x := by
    funext j
    induction j using Fin.lastCases with
    | last => rw [hControl]; exact Fin.lastCases_last
    | cast i => exact congrFun (List.ofFn_injective hData) i
  have hWord : (fixedSecretPermutationSlots π).filterMap id = specs.flatMap word := by
    unfold fixedSecretPermutationSlots
    simp only [List.filterMap_flatMap,word,specs]
    rfl
  rw [hWord]
  exact (congrArg (runLayer (specs.flatMap word) ψ) hy.symm).trans (hRun specs ψ hPlus y)

/-- The inverse basis action of the real private permutation on one
embedded bank. All wires outside the bank are left untouched. -/
noncomputable def permutedBankBasis {n m : ℕ} (e : Fin (n+1) ↪ Fin m) (π : Equiv.Perm (Fin n)) (x : Qubits m) : Qubits m :=
  Steane.replaceBits e x (Fin.lastCases (x (e (Fin.last n))) (fun i => x (e (π i).castSucc)))

private theorem cvqcPrivate12_permutedBankBasis_update_control {n m : ℕ} (e : Fin (n+1) ↪ Fin m)
    (π : Equiv.Perm (Fin n)) (x : Qubits m) (bit : Bool) :
    permutedBankBasis e π (Function.update x (e (Fin.last n)) bit) =
      Function.update (permutedBankBasis e π x) (e (Fin.last n)) bit := by
  funext j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i,rfl⟩ := hj
    unfold permutedBankBasis
    rw [Steane.replaceBits_inside]
    induction i using Fin.lastCases with
    | last => rw [Fin.lastCases_last,Function.update_self,Function.update_self]
    | cast i =>
      rw [Fin.lastCases_castSucc,Function.update_of_ne (e.injective.ne (Fin.castSucc_lt_last _).ne),
        Function.update_of_ne (e.injective.ne (Fin.castSucc_lt_last _).ne),Steane.replaceBits_inside,Fin.lastCases_castSucc]
  · have hOff : j ≠ e (Fin.last n) := fun h => hj ⟨Fin.last n,h.symm⟩
    simp only [permutedBankBasis,Function.update_of_ne hOff,Steane.replaceBits_outside _ _ _ _ hj]

private theorem cvqcPrivate12_replaceBits_update {n m : ℕ} (e : Fin n ↪ Fin m) (x : Qubits m) (y : Qubits n)
    (i : Fin n) (bit : Bool) : Steane.replaceBits e x (Function.update y i bit) =
      Function.update (Steane.replaceBits e x y) (e i) bit := by
  funext j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨k,rfl⟩ := hj
    by_cases h : k = i
    · subst k; rw [Steane.replaceBits_inside,Function.update_self,Function.update_self]
    · rw [Steane.replaceBits_inside,Function.update_of_ne h,Function.update_of_ne (e.injective.ne h),Steane.replaceBits_inside]
  · rw [Steane.replaceBits_outside _ _ _ _ hj,Function.update_of_ne (fun h => hj ⟨i,h.symm⟩),Steane.replaceBits_outside _ _ _ _ hj]

/-- An actual placed private permutation acts on its bank, even with
arbitrarily entangled data and a common control shared by many blocks. -/
theorem runEmbeddedFixedSecretPermutationSlots {n m : ℕ} (e : Fin (n+1) ↪ Fin m)
    (π : Equiv.Perm (Fin n)) (ψ : QState m) (hPlus : ∀ x bit, ψ (Function.update x (e (Fin.last n)) bit) = ψ x) :
    let placed := ((fixedSecretPermutationSlots π).filterMap id).map (Steane.embedInstr e)
    (∀ x, runLayer placed ψ x = ψ (permutedBankBasis e π x)) ∧
    (∀ x bit, runLayer placed ψ (Function.update x (e (Fin.last n)) bit) = runLayer placed ψ x) := by
  let instrs := (fixedSecretPermutationSlots π).filterMap id
  have hCore (x : Qubits m) : runLayer (instrs.map (Steane.embedInstr e)) ψ x = ψ (permutedBankBasis e π x) := by
    change runLayered (Steane.embedCircuit e [instrs]) ψ x = _
    rw [Steane.runEmbedded_apply]
    have hFiber (y : Qubits (n+1)) (bit : Bool) :
        ψ (Steane.replaceBits e x (Function.update y (Fin.last n) bit)) = ψ (Steane.replaceBits e x y) := by
      rw [cvqcPrivate12_replaceBits_update,hPlus]
    exact runFixedSecretPermutationSlots π (fun y => ψ (Steane.replaceBits e x y)) hFiber (x ∘ e)
  exact ⟨hCore,fun x bit => by rw [hCore,hCore,cvqcPrivate12_permutedBankBasis_update_control,hPlus]⟩

end QSampVerif

end



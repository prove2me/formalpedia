-- Prove2me | Definitions.hex_40.hex_a2.Def_FbddLow_BitValidator
-- name    : FbddLow_BitValidator
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-17T04:03:49.452317+00:00
-- url     : https://prove2.me/theorems/40a2f1bb-dc0b-5109-b3a6-aa1a392feaff
-- title:
--   DAG live-set validation directly on bitmaps
-- statement:
--   For live arrays of the expected size whose Boolean vectors all have width n, the raw scan checks each operation's live-set conditions: output nodes have an all-false live vector; test nodes have earlier children, contain the tested variable, and have child sets included in the current set after clearing that variable. The scan itself does not establish the array-size and bitmap-width premises. Its subset/erase traces are explicit, while array getD lookups and finite-index comparisons retain the source's unit-cost treatment. Counts are abstract trace charges, not standard bit-machine complexity.
-- source:
--   Original P10 low-degree sparse-FBDD formalization, building on https://prove2.me/theorems/20163dc8-d2cd-579a-b18b-60bef95cdf78 and https://prove2.me/theorems/88f574f3-76c7-5e41-b67c-09c52c6a92a6 .

import Definitions.hex_cc.hex_a5.Def_FbddLow_BitSubset

@[expose] public section

namespace FbddLow

/-- A width-correct array lookup remains the same when live sets are decoded
pointwise. -/
theorem decodedLive_getD {n s : ℕ} (live : Array BitWord)
    (hs : live.size = s) (j : Fin s) :
    (live.map (decodeFinsetBits (n := n))).getD j.val ∅ =
      decodeFinsetBits (live.getD j.val #[]) := by
  have hj : j.val < live.size := by simp [hs]
  simp [Array.getD_eq_getD_getElem?, hj]

theorem decodeFinsetBits_all_false {n : ℕ} :
    decodeFinsetBits (n := n) (Array.replicate n false) = ∅ := by
  ext i
  simp [decodeFinsetBits, Array.getD_eq_getD_getElem?]

theorem decodedFinset_member_bit {n : ℕ} (bits : BitWord) (i : Fin n) :
    decide (i ∈ decodeFinsetBits (n := n) bits) = bits.getD i.val false := by
  simp [decodeFinsetBits]

/-- Validate a single DAG node on raw live-set bits. The set inclusion and
set deletion checks are executable bit scans; the fixed charge still treats
array lookup and finite-index comparison as unit operations. -/
def decodedArraysValidAtBitTrace {n s : ℕ}
    (ops : Array (SparseBDD.Op n s)) (live : Array BitWord) (j : Fin s) :
    Bool × ℕ :=
  let current := live.getD j.val #[]
  match ops.getD j.val (.out false) with
  | .out _ =>
      let check := rawSubsetWithCopyTrace current (Array.replicate n false)
      (check.1, n + check.2 + 4)
  | .test i l r =>
      let left := live.getD l.val #[]
      let right := live.getD r.val #[]
      let mask := encodeFinBits i
      let lc := rawSubsetEraseTrace left current mask
      let rc := rawSubsetEraseTrace right current mask
      (decide (l < j) && decide (r < j) && current.getD i.val false && lc.1 && rc.1,
        n + lc.2 + rc.2 + 10)

theorem decodedArraysValidAtBitTrace_matches {n s : ℕ}
    (ops : Array (SparseBDD.Op n s)) (live : Array BitWord)
    (hs : live.size = s)
    (hw : ∀ j : Fin s, (live.getD j.val #[]).size = n)
    (j : Fin s) :
    (decodedArraysValidAtBitTrace ops live j).1 =
      decodedArraysValidAtB ops (live.map (decodeFinsetBits (n := n))) j := by
  have hj := decodedLive_getD (n := n) live hs j
  cases he : ops.getD j.val (.out false) with
  | out b =>
      have hz : (Array.replicate n false).size = n := by simp
      have hc := rawSubsetWithCopyTrace_matches_decoded
        (live.getD j.val #[]) (Array.replicate n false) (hw j) hz
      have hempty : finsetSubsetB
          (decodeFinsetBits (n := n) (live.getD j.val #[]))
          (decodeFinsetBits (Array.replicate n false)) =
          decide (decodeFinsetBits (n := n) (live.getD j.val #[]) = ∅) := by
        apply Bool.eq_iff_iff.mpr
        simp [finsetSubsetB_eq_true, decodeFinsetBits_all_false]
      simp only [decodedArraysValidAtBitTrace, decodedArraysValidAtB, he]
      rw [hc, hempty, hj]
  | test i l r =>
      have hl := decodedLive_getD (n := n) live hs l
      have hr := decodedLive_getD (n := n) live hs r
      have hleft := rawSubsetEraseTrace_matches_decoded
        (live.getD l.val #[]) (live.getD j.val #[]) i (hw l) (hw j)
      have hright := rawSubsetEraseTrace_matches_decoded
        (live.getD r.val #[]) (live.getD j.val #[]) i (hw r) (hw j)
      simp only [decodedArraysValidAtBitTrace, decodedArraysValidAtB, he]
      rw [hleft, hright, hj, hl, hr, decodedFinset_member_bit]



/-- Scan a supplied list of nodes; node tests use raw live-set bits. -/
def decodedArraysValidBitListTrace {n s : ℕ}
    (ops : Array (SparseBDD.Op n s)) (live : Array BitWord) :
    List (Fin s) → Bool × ℕ
  | [] => (true, 1)
  | j :: js =>
      let here := decodedArraysValidAtBitTrace ops live j
      let tail := decodedArraysValidBitListTrace ops live js
      (here.1 && tail.1, 1 + here.2 + tail.2)

theorem decodedArraysValidBitListTrace_matches {n s : ℕ}
    (ops : Array (SparseBDD.Op n s)) (live : Array BitWord)
    (hs : live.size = s)
    (hw : ∀ j : Fin s, (live.getD j.val #[]).size = n)
    (js : List (Fin s)) :
    (decodedArraysValidBitListTrace ops live js).1 =
      js.all (fun j => decodedArraysValidAtB ops (live.map (decodeFinsetBits (n := n))) j) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
      simp [decodedArraysValidBitListTrace,
        decodedArraysValidAtBitTrace_matches ops live hs hw, ih]



/-- Validate every node, assuming the node-index list has already been formed.
The counted model still charges array lookups as unit operations. -/
def decodedArraysValidBitTrace {n s : ℕ}
    (ops : Array (SparseBDD.Op n s)) (live : Array BitWord) : Bool × ℕ :=
  decodedArraysValidBitListTrace ops live (List.finRange s)

theorem decodedArraysValidBitTrace_matches {n s : ℕ}
    (ops : Array (SparseBDD.Op n s)) (live : Array BitWord)
    (hs : live.size = s)
    (hw : ∀ j : Fin s, (live.getD j.val #[]).size = n) :
    (decodedArraysValidBitTrace ops live).1 =
      decodedArraysValidB ops (live.map (decodeFinsetBits (n := n))) := by
  simp [decodedArraysValidBitTrace, decodedArraysValidB,
    decodedArraysValidBitListTrace_matches ops live hs hw]



/-- A successful width check supplies the precondition required by the
raw-bit node validator. -/
theorem liveVectorsWidthOk_getD {n s : ℕ} (live : Array BitWord)
    (hs : live.size = s) (hwidth : liveVectorsWidthOk (n := n) live = true)
    (j : Fin s) : (live.getD j.val #[]).size = n := by
  have hj : j.val < live.size := by simp [hs]
  have hall : ∀ i (hi : i < live.size), live[i].size = n := by
    simpa [liveVectorsWidthOk] using hwidth
  simpa [Array.getD_eq_getD_getElem?, hj] using hall j.val hj

theorem decodedArraysValidBitTrace_matches_checked {n s : ℕ}
    (ops : Array (SparseBDD.Op n s)) (live : Array BitWord)
    (hs : live.size = s) (hwidth : liveVectorsWidthOk (n := n) live = true) :
    (decodedArraysValidBitTrace ops live).1 =
      decodedArraysValidB ops (live.map (decodeFinsetBits (n := n))) :=
  decodedArraysValidBitTrace_matches ops live hs
    (liveVectorsWidthOk_getD live hs hwidth)










end FbddLow



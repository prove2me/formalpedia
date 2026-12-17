-- Prove2me | Definitions.hex_cc.hex_a5.Def_FbddLow_BitSubset
-- name    : FbddLow_BitSubset
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-17T04:02:23.492108+00:00
-- url     : https://prove2.me/theorems/cca5ead1-05ce-5eb7-8121-ed3e5371d013
-- title:
--   Subset and erase checks on characteristic bit vectors
-- statement:
--   Defines an equal-length Boolean-list scan for pointwise inclusion (a true left bit requires a true right bit), rejecting unequal lengths. For same-width characteristic vectors this agrees with finite-set inclusion; a companion operation clears the mask's true positions and checks child inclusion in the resulting parent bitmap, corresponding to deletion of the selected coordinate. Trace counts are the explicit recursive Boolean/list charges and conversions, not standard bit-machine complexity.
-- source:
--   Original P10 low-degree sparse-FBDD formalization, building on https://prove2.me/theorems/20163dc8-d2cd-579a-b18b-60bef95cdf78 and https://prove2.me/theorems/88f574f3-76c7-5e41-b67c-09c52c6a92a6 .

import Definitions.hex_1a.hex_88.Def_FbddLow_BitEncoding

@[expose] public section

namespace FbddLow

/-- Check inclusion on equally sized characteristic bit lists. Malformed
unequal lists are rejected. Each recursive case charges the bit reads, local
Boolean operations, and output constructor. -/
def subsetBitsTrace : List Bool → List Bool → Bool × ℕ
  | [], [] => (true, 1)
  | [], _ :: _ => (false, 1)
  | _ :: _, [] => (false, 1)
  | a :: as, b :: bs =>
      let tail := subsetBitsTrace as bs
      ((!a || b) && tail.1, 5 + tail.2)



theorem subsetBitsTrace_correct (xs ys : List Bool)
    (hlen : xs.length = ys.length) :
    (subsetBitsTrace xs ys).1 = true ↔
      ∀ i : ℕ, xs[i]? = some true → ys[i]? = some true := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => simp [subsetBitsTrace]
      | cons y ys => simp at hlen
  | cons x xs ih =>
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
          have ht : xs.length = ys.length := by simpa using hlen
          have htail := ih ys ht
          simp only [subsetBitsTrace, Bool.and_eq_true, Bool.or_eq_true, htail]
          constructor
          · rintro ⟨hhead, hrest⟩ i hi
            cases i with
            | zero =>
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hi ⊢
                subst x
                simpa using hhead
            | succ i =>
                simp only [List.getElem?_cons_succ] at hi ⊢
                exact hrest i hi
          · intro hall
            constructor
            · have hzero := hall 0
              cases x <;> cases y <;> simp_all
            · intro i hi
              have h := hall (i + 1)
              simpa using h hi

theorem encodedFinsetBit {n : ℕ} (A : Finset (Fin n)) (i : Fin n) :
    (encodeFinsetBits A).toList[i.val]? = some (decide (i ∈ A)) := by
  simp [encodeFinsetBits, i.isLt]

/-- A raw n-bit inclusion scan computes the same validity predicate as the
finite-set scan, without charging a set-membership operation as one step. -/
theorem subsetBitsTrace_matches_finset {n : ℕ} (A B : Finset (Fin n)) :
    (subsetBitsTrace (encodeFinsetBits A).toList (encodeFinsetBits B).toList).1 =
      finsetSubsetB A B := by
  apply Bool.eq_iff_iff.mpr
  rw [finsetSubsetB_eq_true]
  have hlen : (encodeFinsetBits A).toList.length =
      (encodeFinsetBits B).toList.length := by simp [encodeFinsetBits]
  rw [subsetBitsTrace_correct _ _ hlen]
  constructor
  · intro h i hi
    have ha : (encodeFinsetBits A).toList[i.val]? = some true := by
      simpa [hi] using encodedFinsetBit A i
    have hb := h i.val ha
    have hiB : decide (i ∈ B) = true := by
      simpa [encodedFinsetBit B i] using hb
    exact of_decide_eq_true hiB
  · intro h i hi
    by_cases hil : i < n
    · let j : Fin n := ⟨i, hil⟩
      have hA : j ∈ A := by
        have hi' : (encodeFinsetBits A).toList[j.val]? = some true := by
          simpa [j] using hi
        rw [encodedFinsetBit A j] at hi'
        exact of_decide_eq_true (Option.some.inj hi')
      have hB := h hA
      simpa [j, hB] using encodedFinsetBit B j
    · have ho : (encodeFinsetBits A).toList[i]? = none := by
        apply List.getElem?_eq_none
        simpa [encodeFinsetBits] using hil
      rw [ho] at hi
      contradiction

/-- A width-correct raw characteristic vector survives decoding and re-encoding. -/
theorem encodeDecodeFinsetBits {n : ℕ} (bits : BitWord) (h : bits.size = n) :
    encodeFinsetBits (decodeFinsetBits (n := n) bits) = bits := by
  have hs : (encodeFinsetBits (decodeFinsetBits (n := n) bits)).size = bits.size := by
    simp [encodeFinsetBits_size, h]
  apply arrayExtGetD hs false
  intro i hi
  have hin : i < n := by simpa [encodeFinsetBits_size] using hi
  simp [encodeFinsetBits, decodeFinsetBits, Array.getD_eq_getD_getElem?, hin, h]

/-- On raw n-bit input, the bit scan is extensionally the same as decoding
both sets and invoking the existing subset validator. -/
theorem rawSubsetBitsTrace_matches_decoded {n : ℕ} (a b : BitWord)
    (ha : a.size = n) (hb : b.size = n) :
    (subsetBitsTrace a.toList b.toList).1 =
      finsetSubsetB (decodeFinsetBits (n := n) a) (decodeFinsetBits b) := by
  have h := subsetBitsTrace_matches_finset
    (decodeFinsetBits (n := n) a) (decodeFinsetBits b)
  simpa only [encodeDecodeFinsetBits a ha, encodeDecodeFinsetBits b hb] using h



/-- Include both array-to-list traversals in the raw-input bit scan cost. -/
def rawSubsetWithCopyTrace (a b : BitWord) : Bool × ℕ :=
  let run := subsetBitsTrace a.toList b.toList
  (run.1, a.size + b.size + run.2)

theorem rawSubsetWithCopyTrace_matches_decoded {n : ℕ} (a b : BitWord)
    (ha : a.size = n) (hb : b.size = n) :
    (rawSubsetWithCopyTrace a b).1 =
      finsetSubsetB (decodeFinsetBits (n := n) a) (decodeFinsetBits b) := by
  exact rawSubsetBitsTrace_matches_decoded a b ha hb



/-- Clear each bit selected by a same-width Boolean mask. -/
def clearMaskBitsTrace : List Bool → List Bool → List Bool × ℕ
  | [], _ => ([], 1)
  | _, [] => ([], 1)
  | a :: as, mask :: ms =>
      let tail := clearMaskBitsTrace as ms
      ((a && !mask) :: tail.1, 3 + tail.2)

theorem clearMaskBitsTrace_value (xs mask : List Bool) :
    (clearMaskBitsTrace xs mask).1 = List.zipWith (fun a b => a && !b) xs mask := by
  induction xs generalizing mask with
  | nil => cases mask <;> rfl
  | cons a as ih =>
      cases mask with
      | nil => rfl
      | cons m ms => simp [clearMaskBitsTrace, ih]



theorem clearMaskBitsTrace_encode_erase {n : ℕ}
    (A : Finset (Fin n)) (i : Fin n) :
    (clearMaskBitsTrace (encodeFinsetBits A).toList (encodeFinBits i).toList).1 =
      (encodeFinsetBits (A.erase i)).toList := by
  rw [clearMaskBitsTrace_value]
  apply List.ext_getElem
  · simp [encodeFinsetBits, encodeFinBits]
  · intro k hk1 hk2
    simp [encodeFinsetBits, encodeFinBits, Finset.mem_erase]
    exact Bool.and_comm _ _

/-- Check whether a child live set is contained in the parent live set with
the current node's tested variable removed, directly on the bit payloads. -/
def rawSubsetEraseTrace (child parent mask : BitWord) : Bool × ℕ :=
  let cleared := clearMaskBitsTrace parent.toList mask.toList
  let subset := subsetBitsTrace child.toList cleared.1
  (subset.1, child.size + parent.size + mask.size + cleared.2 + subset.2)

theorem rawSubsetEraseTrace_matches_decoded {n : ℕ} (child parent : BitWord)
    (i : Fin n) (hc : child.size = n) (hp : parent.size = n) :
    (rawSubsetEraseTrace child parent (encodeFinBits i)).1 =
      finsetSubsetB (decodeFinsetBits (n := n) child)
        ((decodeFinsetBits parent).erase i) := by
  have hclear := clearMaskBitsTrace_encode_erase (decodeFinsetBits (n := n) parent) i
  simp only [encodeDecodeFinsetBits parent hp] at hclear
  have hsubset := subsetBitsTrace_matches_finset
    (decodeFinsetBits (n := n) child) ((decodeFinsetBits parent).erase i)
  simp only [encodeDecodeFinsetBits child hc] at hsubset
  change (subsetBitsTrace child.toList
    (clearMaskBitsTrace parent.toList (encodeFinBits i).toList).1).1 = _
  rw [hclear]
  exact hsubset

















end FbddLow



-- Prove2me | solution 1 for AnholcerEtAl2026.complete_graph_spectrum
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-02T18:12:22.2269+00:00
-- url     : https://prove2.me/submissions/95e1e3bd-df94-496c-a4f9-7af9e5d80d3d

import Definitions.hex_77.hex_8f.Def_AnholcerEtAl2026_Defs
import Theorems.hex_6d.hex_ed.Thm_AnholcerEtAl2026_universal_iff_exact
import Theorems.hex_b8.hex_51.Thm_AnholcerEtAl2026_complete_graph_size_bounds
import Theorems.hex_1a.hex_17.Thm_AnholcerEtAl2026_forbidden_lengths
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Induction
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.TFAE
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Ring

namespace AnholcerEtAl2026

open Finset

variable {n : ℕ}

/-- Extend the backward scan by a letter of chronological weight `k`. The flag records whether
an occurrence of `j` is retained. The arc state consists of the lift `u` and the defect `d`. -/
def arcScanUpdate (i j x : Fin n) (k : ℕ) (retained : Bool) (s : ℤ × ℤ) : ℤ × ℤ :=
  if x = i then (max (s.1 - 1) 0, s.2 - k)
  else if x = j then
    if retained then (s.1 + 1, s.2 + k) else s
  else (s.1, s.2 + s.1)

/-- A backward fold also keeps the length read and the number of target letters read. -/
structure ArcScanState where
  length : ℕ
  targetCount : ℕ
  arc : ℤ × ℤ

def arcScanStep (h : ℕ) (i j : Fin n) (s : ArcScanState) (x : Fin n) : ArcScanState :=
  ⟨s.length + 1, s.targetCount + (if x = j then 1 else 0),
    arcScanUpdate i j x (s.length + 1) (decide (h ≤ s.targetCount)) s.arc⟩

/-- Fold over letters supplied in backward order. -/
def arcScanFold (h : ℕ) (i j : Fin n) (backward : List (Fin n)) : ArcScanState :=
  backward.foldl (arcScanStep h i j) ⟨0, 0, (0, 0)⟩

/-- The backward scan of a word supplied in chronological order. -/
def arcScan (w : List (Fin n)) (h : ℕ) (i j : Fin n) : ℤ × ℤ :=
  (arcScanFold h i j w.reverse).arc

@[simp] theorem arcScan_nil (h : ℕ) (i j : Fin n) : arcScan [] h i j = (0, 0) := rfl

theorem arcScanFold_append_singleton (h : ℕ) (i j x : Fin n) (backward : List (Fin n)) :
    arcScanFold h i j (backward ++ [x]) = arcScanStep h i j (arcScanFold h i j backward) x := by
  rw [arcScanFold, List.foldl_append]
  rfl

private theorem arcScanFold_reverse_counts (w : List (Fin n)) (h : ℕ) (i j : Fin n) :
    (arcScanFold h i j w.reverse).length = w.length ∧
      (arcScanFold h i j w.reverse).targetCount = w.count j := by
  induction w with
  | nil => exact ⟨rfl, rfl⟩
  | cons x w ih =>
    rw [List.reverse_cons, arcScanFold_append_singleton]
    simp only [arcScanStep, List.length_cons, List.count_cons, beq_iff_eq, ih.1, ih.2, and_self]

theorem arcScan_cons (x : Fin n) (w : List (Fin n)) (h : ℕ) (i j : Fin n) :
    arcScan (x :: w) h i j =
      arcScanUpdate i j x (w.length + 1) (decide (h ≤ w.count j)) (arcScan w h i j) := by
  have hs := arcScanFold_reverse_counts w h i j
  simp only [arcScan, List.reverse_cons, arcScanFold_append_singleton, arcScanStep, hs.1, hs.2]

private theorem scan_card_turns_eq_count (w : List (Fin n)) (a : Fin n) :
    (turnsOf w a).card = w.count a := by
  have h := (List.nodup_finRange w.length).card_eq_countP (P := fun t => w.get t = a)
  rw [List.toFinset_finRange] at h
  have hm : (List.finRange w.length).map w.get = w := by
    simp [List.finRange, List.map_ofFn, Function.comp_def, List.ofFn_getElem]
  rw [turnsOf, h]
  calc
    _ = ((List.finRange w.length).map w.get).count a := by
      rw [List.count_eq_countP, List.countP_map]
      simp only [Function.comp_def, Bool.beq_eq_decide_eq]
    _ = _ := congrArg (List.count a) hm

private theorem laterTurns_cons_succ (x j : Fin n) (w : List (Fin n)) (t : Fin w.length) :
    ((turnsOf (x :: w) j).filter (fun s => t.succ < s)).card =
      ((turnsOf w j).filter (fun s => t < s)).card := by
  conv_rhs => rw [← Finset.card_map (Fin.succEmb w.length)]
  apply congrArg Finset.card
  ext s
  refine Fin.cases ?_ (fun k => ?_) s
  · simp [Finset.mem_map, Fin.succEmb, Fin.succ_ne_zero]
  · simp [turnsOf, Fin.succEmb, Fin.succ_lt_succ_iff]

private theorem laterTurns_cons_zero (x j : Fin n) (w : List (Fin n)) :
    ((turnsOf (x :: w) j).filter (fun s => 0 < s)).card = (turnsOf w j).card := by
  conv_rhs => rw [← Finset.card_map (Fin.succEmb w.length)]
  apply congrArg Finset.card
  ext s
  refine Fin.cases ?_ (fun k => ?_) s
  · simp [Finset.mem_map, Fin.succEmb, Fin.succ_ne_zero]
  · simp [turnsOf, Fin.succEmb, Fin.succ_pos]

private theorem mem_lastTurns_cons_succ (x j : Fin n) (w : List (Fin n)) (h : ℕ)
    (t : Fin w.length) : t.succ ∈ lastTurns (x :: w) h j ↔ t ∈ lastTurns w h j := by
  simp only [lastTurns, Finset.mem_filter]
  exact and_congr (by simp [turnsOf]) (Iff.of_eq (congrArg (· < h) (laterTurns_cons_succ x j w t)))

private theorem zero_mem_lastTurns_cons (x j : Fin n) (w : List (Fin n)) (h : ℕ) :
    (0 : Fin (x :: w).length) ∈ lastTurns (x :: w) h j ↔ x = j ∧ w.count j < h := by
  simp only [lastTurns, Finset.mem_filter, laterTurns_cons_zero, scan_card_turns_eq_count]
  simp [turnsOf]

private theorem eps_cons_succ (x i j : Fin n) (w : List (Fin n)) (h : ℕ) (t : Fin w.length) :
    eps (x :: w) h i j t.succ = eps w h i j t := by
  simp [eps, mem_lastTurns_cons_succ x j w h t, turnsOf]

private theorem eps_cons_zero (x i j : Fin n) (w : List (Fin n)) (h : ℕ) :
    eps (x :: w) h i j 0 =
      (if x = i then -1 else if x = j ∧ h ≤ w.count j then 1 else 0) := by
  simp only [eps, zero_mem_lastTurns_cons, List.get_cons_zero]
  by_cases hx : x = j <;> simp [turnsOf, hx]

private theorem walk_zero (w : List (Fin n)) (h : ℕ) (i j : Fin n) : walk w h i j 0 = 0 := by
  simp [walk]

private theorem walk_cons_succ (x i j : Fin n) (w : List (Fin n)) (h b : ℕ) :
    walk (x :: w) h i j (b + 1) = eps (x :: w) h i j 0 + walk w h i j b := by
  simp only [walk, sum_filter]
  change (∑ a : Fin (w.length + 1), if a.val < b + 1 then eps (x :: w) h i j a else 0) = _
  rw [Fin.sum_univ_succ]
  simp [eps_cons_succ]

/-- The largest gain of the walk after boundary `b`, relative to the walk at `b`. -/
private def boundaryGain (w : List (Fin n)) (h : ℕ) (i j : Fin n) (b : ℕ) (hb : b ≤ w.length) : ℤ :=
  (Icc b w.length).sup' (nonempty_Icc.mpr hb) (fun y => walk w h i j y - walk w h i j b)

private theorem boundaryGain_nonneg (w : List (Fin n)) (h : ℕ) (i j : Fin n) (b : ℕ)
    (hb : b ≤ w.length) : 0 ≤ boundaryGain w h i j b hb := by
  have hle := le_sup' (fun y => walk w h i j y - walk w h i j b) (mem_Icc.mpr ⟨le_rfl, hb⟩)
  simpa only [boundaryGain, sub_self] using hle

private theorem boundaryGain_cons_succ (x i j : Fin n) (w : List (Fin n)) (h b : ℕ)
    (hb : b ≤ w.length) :
    boundaryGain (x :: w) h i j (b + 1) (by simpa using hb) = boundaryGain w h i j b hb := by
  unfold boundaryGain
  apply le_antisymm
  · apply sup'_le
    intro y hy
    have hy := mem_Icc.mp hy
    have hy' : y - 1 ∈ Icc b w.length := mem_Icc.mpr (by simp at hy; omega)
    have hyEq : y = (y - 1) + 1 := by omega
    conv_lhs => rw [hyEq]
    rw [walk_cons_succ, walk_cons_succ, add_sub_add_left_eq_sub]
    exact le_sup' (fun z => walk w h i j z - walk w h i j b) hy'
  · apply sup'_le
    intro y hy
    have hy := mem_Icc.mp hy
    have hy' : y + 1 ∈ Icc (b + 1) (x :: w).length := mem_Icc.mpr (by simp; omega)
    calc
      _ = walk (x :: w) h i j (y + 1) - walk (x :: w) h i j (b + 1) := by
        rw [walk_cons_succ, walk_cons_succ, add_sub_add_left_eq_sub]
      _ ≤ _ := le_sup' (fun z => walk (x :: w) h i j z - walk (x :: w) h i j (b + 1)) hy'

private theorem boundaryGain_cons_zero (x i j : Fin n) (w : List (Fin n)) (h : ℕ) :
    boundaryGain (x :: w) h i j 0 (Nat.zero_le _) =
      max (boundaryGain w h i j 0 (Nat.zero_le _) + eps (x :: w) h i j 0) 0 := by
  unfold boundaryGain
  simp only [walk_zero, sub_zero]
  change (Icc 0 (x :: w).length).sup' _ (walk (x :: w) h i j) =
    max ((Icc 0 w.length).sup' _ (walk w h i j) + eps (x :: w) h i j 0) 0
  apply le_antisymm
  · apply sup'_le
    intro y hy
    cases y with
    | zero => rw [walk_zero]; exact le_max_right _ _
    | succ y =>
      have hy' : y ∈ Icc 0 w.length := by simpa using hy
      have hle := le_sup' (walk w h i j) hy'
      rw [walk_cons_succ]
      exact le_max_of_le_left (by omega)
  · apply max_le
    · obtain ⟨y, hy, hyEq⟩ := exists_mem_eq_sup' (nonempty_Icc.mpr (Nat.zero_le w.length)) (walk w h i j)
      have hy' : y + 1 ∈ Icc 0 (x :: w).length := by simpa using hy
      have hle := le_sup' (walk (x :: w) h i j) hy'
      rw [walk_cons_succ] at hle
      omega
    · have hzero : 0 ∈ Icc 0 (x :: w).length := mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩
      simpa only [walk_zero] using le_sup' (walk (x :: w) h i j) hzero

private theorem liftGain_eq_boundaryGain (w : List (Fin n)) (h : ℕ) (i j : Fin n)
    (t : Fin w.length) : liftGain w h i j t = boundaryGain w h i j (t.val + 1) t.isLt := by
  unfold liftGain boundaryGain
  obtain ⟨y, hy, hmax⟩ := exists_mem_eq_sup' (nonempty_Icc.mpr t.isLt) (walk w h i j)
  apply le_antisymm
  · rw [hmax]
    exact le_sup' (fun z => walk w h i j z - walk w h i j (t.val + 1)) hy
  · apply sup'_le
    intro z hz
    exact sub_le_sub_right (le_sup' _ hz) _

private theorem liftGain_cons_zero (x i j : Fin n) (w : List (Fin n)) (h : ℕ) :
    liftGain (x :: w) h i j 0 = boundaryGain w h i j 0 (Nat.zero_le _) := by
  rw [liftGain_eq_boundaryGain]
  exact boundaryGain_cons_succ x i j w h 0 (Nat.zero_le _)

private theorem liftGain_cons_succ (x i j : Fin n) (w : List (Fin n)) (h : ℕ) (t : Fin w.length) :
    liftGain (x :: w) h i j t.succ = liftGain w h i j t := by
  rw [liftGain_eq_boundaryGain, liftGain_eq_boundaryGain]
  exact boundaryGain_cons_succ x i j w h (t.val + 1) t.isLt

private def chronoDefect (w : List (Fin n)) (h : ℕ) (i j : Fin n) : ℤ :=
  ∑ t : Fin w.length, eps w h i j t * (cval w t : ℤ)

private theorem chronoDefect_cons (x i j : Fin n) (w : List (Fin n)) (h : ℕ) :
    chronoDefect (x :: w) h i j =
      eps (x :: w) h i j 0 * ((w.length + 1 : ℕ) : ℤ) + chronoDefect w h i j := by
  unfold chronoDefect
  change (∑ t : Fin (w.length + 1), eps (x :: w) h i j t * (cval (x :: w) t : ℤ)) = _
  rw [Fin.sum_univ_succ]
  simp [eps_cons_succ, cval, Nat.add_sub_add_right]

private theorem lam_cons (x i j : Fin n) (w : List (Fin n)) (h : ℕ) :
    Lam (x :: w) h i j =
      (if x ≠ i ∧ x ≠ j then boundaryGain w h i j 0 (Nat.zero_le _) else 0) + Lam w h i j := by
  simp only [Lam, sum_filter]
  change (∑ t : Fin (w.length + 1),
    if (x :: w).get t ≠ i ∧ (x :: w).get t ≠ j then liftGain (x :: w) h i j t else 0) = _
  rw [Fin.sum_univ_succ]
  simp only [List.get_cons_zero, liftGain_cons_zero, liftGain_cons_succ]
  rfl

private theorem chronoDefect_eq_formula (w : List (Fin n)) (h : ℕ) {i j : Fin n} (hij : i ≠ j) :
    chronoDefect w h i j = (F w j : ℤ) - F w i - (∑ t ∈ lastTurns w h j, cval w t : ℕ) := by
  let R := turnsOf w j \ lastTurns w h j
  have hD : lastTurns w h j ⊆ turnsOf w j := filter_subset _ _
  have hR := sum_sdiff (f := fun t => (cval w t : ℤ)) hD
  simp only [F, Nat.cast_sum]
  calc
    _ = (∑ t ∈ R, (cval w t : ℤ)) - ∑ t ∈ turnsOf w i, (cval w t : ℤ) := by
      have hfilter : R = univ.filter (fun t => w.get t = j ∧ t ∉ lastTurns w h j) := by
        ext t
        simp [R, turnsOf]
      rw [hfilter, turnsOf, sum_filter, sum_filter, ← sum_sub_distrib]
      apply sum_congr rfl
      intro t _
      by_cases hi : w.get t = i
      · have hnj : w.get t ≠ j := fun hj => hij (hi.symm.trans hj)
        have hnot : ¬ (w.get t = j ∧ t ∉ lastTurns w h j) := fun ht => hnj ht.1
        simp only [eps, if_pos hi, if_neg hnot, neg_one_mul, zero_sub]
      · simp only [eps, hi, if_false, sub_zero, turnsOf, mem_filter, mem_univ, true_and]
        split <;> simp
    _ = _ := by
      change (∑ t ∈ R, (cval w t : ℤ)) + _ = _ at hR
      omega

private theorem arcScan_eq_spec (w : List (Fin n)) (h : ℕ) (i j : Fin n) :
    arcScan w h i j =
      (boundaryGain w h i j 0 (Nat.zero_le _), chronoDefect w h i j + Lam w h i j) := by
  induction w with
  | nil =>
    apply Prod.ext
    · simp [arcScan_nil, boundaryGain, walk_zero]
    · simp [arcScan_nil, chronoDefect, Lam]
  | cons x w ih =>
    rw [arcScan_cons, ih, boundaryGain_cons_zero, chronoDefect_cons, lam_cons, eps_cons_zero]
    have hu := boundaryGain_nonneg w h i j 0 (Nat.zero_le _)
    by_cases hi : x = i
    · apply Prod.ext <;> simp [arcScanUpdate, hi] <;> omega
    · by_cases hj : x = j
      · by_cases hh : h ≤ w.count j
        · have hret : x = j ∧ h ≤ w.count j := ⟨hj, hh⟩
          apply Prod.ext <;>
            simp only [arcScanUpdate, if_neg hi, if_pos hj, decide_eq_true hh, if_true, if_pos hret] <;>
              omega
        · have hret : ¬ (x = j ∧ h ≤ w.count j) := fun hx => hh hx.2
          apply Prod.ext <;>
            simp only [arcScanUpdate, if_neg hi, if_pos hj, decide_eq_false hh, Bool.false_eq_true,
              if_neg hret, if_false] <;> omega
      · apply Prod.ext <;> simp [arcScanUpdate, hi, hj] <;> omega

/-- The running lift is nonnegative at every suffix. -/
theorem arcScan_lift_nonneg (w : List (Fin n)) (h : ℕ) (i j : Fin n) :
    0 ≤ (arcScan w h i j).1 := by
  rw [arcScan_eq_spec]
  exact boundaryGain_nonneg w h i j 0 (Nat.zero_le _)

/-- The defect coordinate evaluates the chronological baseline and all lift gains. -/
theorem arcScan_defect_eq_formula (w : List (Fin n)) (h : ℕ) {i j : Fin n} (hij : i ≠ j) :
    (arcScan w h i j).2 = (F w j : ℤ) - F w i - (∑ t ∈ lastTurns w h j, cval w t : ℕ) + Lam w h i j := by
  rw [arcScan_eq_spec]
  exact congrArg (· + Lam w h i j) (chronoDefect_eq_formula w h hij)

private theorem scan_lastTurns_one (w : List (Fin n)) (j : Fin n) (hw : (turnsOf w j).Nonempty) :
    lastTurns w 1 j = {(turnsOf w j).max' hw} := by
  ext t
  simp only [lastTurns, mem_filter, mem_singleton, Nat.lt_one_iff, card_eq_zero]
  constructor
  · rintro ⟨ht, hlast⟩
    apply le_antisymm (le_max' _ _ ht)
    by_contra! hlt
    have hm : (turnsOf w j).max' hw ∈ (turnsOf w j).filter (t < ·) :=
      mem_filter.mpr ⟨max'_mem _ _, hlt⟩
    rw [hlast] at hm
    exact notMem_empty _ hm
  · rintro rfl
    refine ⟨max'_mem _ _, eq_empty_iff_forall_notMem.mpr ?_⟩
    intro s hs
    exact (mem_filter.mp hs).2.not_ge (le_max' _ _ (mem_filter.mp hs).1)

/-- At a nonempty target the EFX scan is the signed difference in `universal_iff_exact`. -/
theorem arcScan_efx_eq (w : List (Fin n)) {i j : Fin n} (hij : i ≠ j)
    (hw : (turnsOf w j).Nonempty) :
    (arcScan w 1 i j).2 = (F w j : ℤ) - F w i + Lam w 1 i j - cval w ((turnsOf w j).max' hw) := by
  rw [arcScan_defect_eq_formula w 1 hij, scan_lastTurns_one w j hw, sum_singleton]
  omega

private theorem scan_F_cons (x i : Fin n) (w : List (Fin n)) :
    F (x :: w) i = (if x = i then w.length + 1 else 0) + F w i := by
  simp only [F, turnsOf, sum_filter]
  change (∑ t : Fin (w.length + 1), if (x :: w).get t = i then cval (x :: w) t else 0) = _
  rw [Fin.sum_univ_succ]
  simp [cval, Nat.add_sub_add_right]

/-- With an absent target, the scan records zero lift and the negative own baseline. -/
theorem arcScan_absent_eq (w : List (Fin n)) (h : ℕ) (i j : Fin n) (hj : j ∉ w) :
    arcScan w h i j = (0, -(F w i : ℤ)) := by
  induction w with
  | nil => simp [F, turnsOf]
  | cons x w ih =>
    have hx : x ≠ j := fun h => hj (h ▸ List.mem_cons_self)
    have ht : j ∉ w := fun ht => hj (List.mem_cons_of_mem _ ht)
    rw [arcScan_cons, ih ht, scan_F_cons]
    by_cases hi : x = i
    · simp [arcScanUpdate, hi]
      omega
    · simp [arcScanUpdate, hi, hx]

theorem arcScan_absent (w : List (Fin n)) (h : ℕ) (i j : Fin n) (hj : j ∉ w) :
    (arcScan w h i j).1 = 0 ∧ (arcScan w h i j).2 ≤ 0 := by
  rw [arcScan_absent_eq w h i j hj]
  simp

private theorem scan_not_mem_of_empty_turns (w : List (Fin n)) (j : Fin n)
    (hw : ¬ (turnsOf w j).Nonempty) : j ∉ w := by
  intro hj
  obtain ⟨t, ht⟩ := List.mem_iff_get.mp hj
  exact hw ⟨t, mem_filter.mpr ⟨mem_univ _, ht⟩⟩

/-- Universality is equivalent to the nonpositivity of every scanned EFX defect. -/
theorem universal_iff_arcScan (G : SimpleGraph (Fin n)) (w : List (Fin n)) :
    Universal G w ↔ ∀ i j, G.Adj i j → (arcScan w 1 i j).2 ≤ 0 := by
  rw [universal_iff_exact G w]
  constructor
  · intro H i j hij
    by_cases hw : (turnsOf w j).Nonempty
    · rw [arcScan_efx_eq w hij.ne hw, sub_nonpos]
      exact H i j hij hw
    · exact (arcScan_absent w 1 i j (scan_not_mem_of_empty_turns w j hw)).2
  · intro H i j hij hw
    simpa only [arcScan_efx_eq w hij.ne hw, sub_nonpos] using H i j hij

end AnholcerEtAl2026

namespace AnholcerEtAl2026

/-- Each label is either among the first `s` labels or is the next new label. -/
def CanonicalFrom {n : ℕ} : ℕ → List (Fin n) → Prop
  | _, [] => True
  | s, x :: xs => x.val ≤ s ∧ CanonicalFrom (max s (x.val + 1)) xs

private theorem eraseDups_append_singleton {n : ℕ} (p : List (Fin n)) (x : Fin n) :
    (p ++ [x]).eraseDups = if x ∈ p then p.eraseDups else p.eraseDups ++ [x] := by
  rw [List.eraseDups_append, List.cons_removeAll]
  by_cases hx : x ∈ p <;> simp [List.eraseDups_cons, hx]

private theorem eraseDups_nodup {n : ℕ} (xs : List (Fin n)) : xs.eraseDups.Nodup := by
  induction xs using List.reverseRecOn with
  | nil => simp
  | append_singleton p x ih =>
    rw [eraseDups_append_singleton]
    split
    · exact ih
    · rename_i hx
      exact List.Nodup.append ih (List.nodup_singleton x)
        (List.disjoint_singleton.mpr (by simpa using hx))

private theorem eraseDups_prefix {n : ℕ} (p xs : List (Fin n)) :
    p.eraseDups <+: (p ++ xs).eraseDups := by
  rw [List.eraseDups_append]
  exact List.prefix_append _ _

private theorem canonical_map_of_prefix {n : ℕ} (e : Equiv.Perm (Fin n)) (labels : List (Fin n))
    (he : ∀ x, (e x).val = labels.idxOf x) (p xs : List (Fin n))
    (hp : (p ++ xs).eraseDups <+: labels) : CanonicalFrom p.eraseDups.length (xs.map e) := by
  induction xs generalizing p with
  | nil => trivial
  | cons x xs ih =>
    rw [show p ++ x :: xs = (p ++ [x]) ++ xs by simp] at hp
    have hprefix := (eraseDups_prefix (p ++ [x]) xs).trans hp
    have hxidx : (e x).val = ((p ++ [x]).eraseDups).idxOf x :=
      (he x).trans (hprefix.idxOf_eq_of_mem (by simp)).symm
    have hstep : (e x).val ≤ p.eraseDups.length ∧
        max p.eraseDups.length ((e x).val + 1) = (p ++ [x]).eraseDups.length := by
      by_cases hx : x ∈ p
      · have hlt := List.idxOf_lt_length_of_mem (List.mem_eraseDups.mpr hx)
        rw [eraseDups_append_singleton, if_pos hx] at hxidx ⊢
        omega
      · rw [eraseDups_append_singleton, if_neg hx] at hxidx ⊢
        rw [List.idxOf_append_of_notMem (by simpa using hx)] at hxidx
        simp at hxidx
        simp [hxidx]
    exact ⟨hstep.1, hstep.2.symm ▸ ih (p ++ [x]) hp⟩

/-- Relabel a word so that its reverse introduces labels in increasing order. -/
theorem exists_canonical_relabel {n : ℕ} (w : List (Fin n)) :
    ∃ e : Equiv.Perm (Fin n), CanonicalFrom 0 ((w.map e).reverse) := by
  let labels := (w.reverse ++ List.finRange n).eraseDups
  have hmem (x : Fin n) : x ∈ labels := by simp [labels]
  have hlen : labels.length = n := by
    have hperm : labels.Perm (List.finRange n) :=
      (List.perm_ext_iff_of_nodup (eraseDups_nodup _) (List.nodup_finRange n)).mpr
        fun x => by simp
    simpa using hperm.length_eq
  let rank (x : Fin n) : Fin n :=
    ⟨labels.idxOf x, lt_of_lt_of_eq (List.idxOf_lt_length_of_mem (hmem x)) hlen⟩
  have hinj : Function.Injective rank := fun x y h =>
    (List.idxOf_inj (hmem x)).mp (congrArg Fin.val h)
  let e := Equiv.ofBijective rank ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  refine ⟨e, ?_⟩
  have hp : (([] : List (Fin n)) ++ w.reverse).eraseDups <+: labels :=
    eraseDups_prefix w.reverse (List.finRange n)
  simpa using canonical_map_of_prefix e labels (fun _ => rfl) [] w.reverse hp

end AnholcerEtAl2026

namespace AnholcerEtAl2026

variable {n : ℕ}

/-- A lower bound on the doubled final defect from the scan state and remaining counts.
The flag `e` is one when the target has yet to be seen. -/
def arcPotential (k p q o e : ℕ) (state : ℤ × ℤ) : ℤ :=
  2 * state.2 + (2 * (k : ℤ) + q + e + 1) * ((q : ℤ) - e) +
    2 * o * (state.1 + q - e) - p * (2 * ((k : ℤ) + p + q + o) - p + 1)

private theorem endpoint_counts_le_length (rest : List (Fin n)) {i j : Fin n}
    (hij : i ≠ j) : rest.count i + rest.count j ≤ rest.length := by
  induction rest with
  | nil => simp
  | cons x rest ih =>
    by_cases hi : x = i
    · subst x
      simp only [List.count_cons_self, List.count_cons_of_ne hij, List.length_cons]
      omega
    · by_cases hj : x = j
      · subst x
        simp only [List.count_cons_self, List.count_cons_of_ne hij.symm, List.length_cons]
        omega
      · simp only [List.count_cons_of_ne hi, List.count_cons_of_ne hj, List.length_cons]
        omega

/-- Scanning the rightmost unread letter cannot decrease the arc potential. -/
theorem arcPotential_step (rest w : List (Fin n)) {i j : Fin n} (x : Fin n)
    (hij : i ≠ j) (hj : j ∈ (rest ++ [x]) ++ w) :
    arcPotential w.length ((rest ++ [x]).count i) ((rest ++ [x]).count j)
        ((rest ++ [x]).length - (rest ++ [x]).count i - (rest ++ [x]).count j)
        (if j ∈ w then 0 else 1) (arcScan w 1 i j) ≤
      arcPotential (x :: w).length (rest.count i) (rest.count j)
        (rest.length - rest.count i - rest.count j)
        (if j ∈ x :: w then 0 else 1) (arcScan (x :: w) 1 i j) := by
  have hkeep : 1 ≤ w.count j ↔ j ∈ w := by
    rw [← List.count_pos_iff]
    omega
  rw [arcScan_cons]
  by_cases hxi : x = i
  · subst x
    have ho : rest.length + 1 - (rest.count i + 1) - rest.count j =
        rest.length - rest.count i - rest.count j := by omega
    have hq : (if j ∈ w then 0 else 1) ≤ rest.count j := by
      by_cases hw : j ∈ w
      · simp [hw]
      · have hrest : j ∈ rest := by simpa [hij.symm, hw] using hj
        simpa [hw] using List.count_pos_iff.mpr hrest
    have hq' : (0 : ℤ) ≤ (rest.count j : ℤ) - ((if j ∈ w then 0 else 1 : ℕ) : ℤ) := by
      exact sub_nonneg.mpr (by exact_mod_cast hq)
    simp only [List.count_append, List.count_cons_self, List.count_nil, List.count_cons_of_ne hij,
      add_zero, zero_add, List.length_append, List.length_cons, List.length_nil, ho,
      List.mem_cons, hij.symm, false_or, arcScanUpdate, if_true, arcPotential, Nat.cast_add,
      Nat.cast_one]
    apply sub_nonneg.mp
    calc
      _ = 2 * ((rest.count j : ℤ) + ((rest.count j : ℤ) -
          ((if j ∈ w then 0 else 1 : ℕ) : ℤ)) +
          (rest.length - rest.count i - rest.count j : ℕ) *
            (max ((arcScan w 1 i j).1 - 1) 0 - ((arcScan w 1 i j).1 - 1))) := by ring
      _ ≥ 0 := by
        exact mul_nonneg (by decide) (add_nonneg (add_nonneg (Int.natCast_nonneg _) hq')
          (mul_nonneg (Int.natCast_nonneg _) (sub_nonneg.mpr (le_max_left _ _))))
  · by_cases hxj : x = j
    · subst x
      have ho : rest.length + 1 - rest.count i - (rest.count j + 1) =
          rest.length - rest.count i - rest.count j := by omega
      apply le_of_eq
      by_cases hw : j ∈ w <;>
        simp only [List.count_append, List.count_cons_self, List.count_nil,
          List.count_cons_of_ne hxi, add_zero, zero_add, List.length_append, List.length_cons,
          List.length_nil, ho, List.mem_cons, true_or, arcScanUpdate, hxi, hkeep, hw,
          if_true, if_false, decide_true, decide_false, Bool.false_eq_true,
          arcPotential, Nat.cast_add, Nat.cast_one, Nat.cast_zero] <;> ring
    · have hcounts := endpoint_counts_le_length rest hij
      have ho : rest.length + 1 - rest.count i - rest.count j =
          (rest.length - rest.count i - rest.count j) + 1 := by omega
      apply le_of_eq
      simp only [List.count_append, List.count_cons_of_ne hxi, List.count_cons_of_ne hxj,
        List.count_nil, add_zero, zero_add, List.length_append, List.length_cons, List.length_nil, ho,
        List.mem_cons, Ne.symm hxj, false_or, arcScanUpdate, hxi, hxj, if_false,
        arcPotential, Nat.cast_add, Nat.cast_one]
      ring

/-- The potential at a suffix is a lower bound on the doubled defect of the completed word. -/
theorem arcPotential_le_defect (rest w : List (Fin n)) {i j : Fin n}
    (hij : i ≠ j) (hj : j ∈ rest ++ w) :
    arcPotential w.length (rest.count i) (rest.count j)
        (rest.length - rest.count i - rest.count j)
        (if j ∈ w then 0 else 1) (arcScan w 1 i j) ≤
      2 * (arcScan (rest ++ w) 1 i j).2 := by
  induction rest using List.reverseRecOn generalizing w with
  | nil =>
    have hw : j ∈ w := hj
    simp [arcPotential, hw]
  | append_singleton rest x ih =>
    have hj' : j ∈ rest ++ (x :: w) := by simpa [List.append_assoc] using hj
    simpa only [List.append_assoc, List.singleton_append] using
      (arcPotential_step rest w x hij hj).trans (ih (x :: w) hj')

/-- A lower bound on the sum of the two final defects. The flags `ei` and `ej` record
unseen endpoints. Each such endpoint can lower the combined lift by at most one. -/
def pairPotential (k p q o ei ej : ℕ) (forward backward : ℤ × ℤ) : ℤ :=
  let m : ℤ := (k : ℤ) + p + q + o
  forward.2 + backward.2 + o * max 0 (forward.1 + backward.1 - ei - ej) -
    ei * (m - p + 1) - ej * (m - q + 1)

private theorem pairPotential_swap (k p q o ei ej : ℕ) (forward backward : ℤ × ℤ) :
    pairPotential k p q o ei ej forward backward =
      pairPotential k q p o ej ei backward forward := by
  unfold pairPotential
  rw [show backward.1 + forward.1 - ej - ei = forward.1 + backward.1 - ei - ej by ring]
  ring

private theorem pairPotential_step_left (rest w : List (Fin n)) {i j : Fin n} (hij : i ≠ j) :
    pairPotential w.length ((rest ++ [i]).count i) ((rest ++ [i]).count j)
        ((rest ++ [i]).length - (rest ++ [i]).count i - (rest ++ [i]).count j)
        (if i ∈ w then 0 else 1) (if j ∈ w then 0 else 1)
        (arcScan w 1 i j) (arcScan w 1 j i) ≤
      pairPotential (i :: w).length (rest.count i) (rest.count j)
        (rest.length - rest.count i - rest.count j)
        (if i ∈ i :: w then 0 else 1) (if j ∈ i :: w then 0 else 1)
        (arcScan (i :: w) 1 i j) (arcScan (i :: w) 1 j i) := by
  have hkeep : 1 ≤ w.count i ↔ i ∈ w := by
    rw [← List.count_pos_iff]
    omega
  have ho : rest.length + 1 - (rest.count i + 1) - rest.count j =
      rest.length - rest.count i - rest.count j := by omega
  let o : ℤ := (rest.length - rest.count i - rest.count j : ℕ)
  let e : ℤ := (if j ∈ w then 0 else 1 : ℕ)
  let u := (arcScan w 1 i j).1
  let v := (arcScan w 1 j i).1
  have hmul : o * max 0 (u + v - 1 - e) ≤ o * max 0 (max (u - 1) 0 + v - e) := by
    apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg _)
    exact max_le_max_left 0 (by have := le_max_left (u - 1) (0 : ℤ); omega)
  have hmul' : o * max 0 (u + v - e) ≤ o * max 0 (max (u - 1) 0 + (v + 1) - e) := by
    apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg _)
    exact max_le_max_left 0 (by have := le_max_left (u - 1) (0 : ℤ); omega)
  rw [arcScan_cons i w 1 i j, arcScan_cons i w 1 j i]
  by_cases hw : i ∈ w <;>
    simp only [List.count_append, List.count_cons_self, List.count_cons_of_ne hij,
      List.count_nil, add_zero, zero_add, List.length_append, List.length_cons, List.length_nil,
      ho, List.mem_cons, true_or, hij.symm, false_or, arcScanUpdate, hij, hkeep, hw,
      if_true, if_false, decide_true, decide_false, Bool.false_eq_true,
      pairPotential, Nat.cast_add, Nat.cast_zero, Nat.cast_one, sub_zero]
  · apply sub_nonneg.mp
    calc
      _ = o * max 0 (max (u - 1) 0 + (v + 1) - e) - o * max 0 (u + v - e) := by ring
      _ ≥ 0 := sub_nonneg.mpr hmul'
  · apply sub_nonneg.mp
    calc
      _ = (o * max 0 (max (u - 1) 0 + v - e) - o * max 0 (u + v - 1 - e)) +
          ((rest.count j : ℤ) + o) := by ring
      _ ≥ 0 := add_nonneg (sub_nonneg.mpr hmul)
        (add_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))

/-- Scanning the rightmost unread letter cannot decrease the pair potential. -/
theorem pairPotential_step (rest w : List (Fin n)) {i j : Fin n} (x : Fin n) (hij : i ≠ j) :
    pairPotential w.length ((rest ++ [x]).count i) ((rest ++ [x]).count j)
        ((rest ++ [x]).length - (rest ++ [x]).count i - (rest ++ [x]).count j)
        (if i ∈ w then 0 else 1) (if j ∈ w then 0 else 1)
        (arcScan w 1 i j) (arcScan w 1 j i) ≤
      pairPotential (x :: w).length (rest.count i) (rest.count j)
        (rest.length - rest.count i - rest.count j)
        (if i ∈ x :: w then 0 else 1) (if j ∈ x :: w then 0 else 1)
        (arcScan (x :: w) 1 i j) (arcScan (x :: w) 1 j i) := by
  by_cases hxi : x = i
  · subst x
    exact pairPotential_step_left rest w hij
  · by_cases hxj : x = j
    · subst x
      rw [pairPotential_swap, pairPotential_swap (j :: w).length]
      simpa only [Nat.sub_sub, Nat.add_comm] using pairPotential_step_left rest w hij.symm
    · have hcounts := endpoint_counts_le_length rest hij
      have ho : rest.length + 1 - rest.count i - rest.count j =
          (rest.length - rest.count i - rest.count j) + 1 := by omega
      let u := (arcScan w 1 i j).1
      let v := (arcScan w 1 j i).1
      let ei : ℤ := (if i ∈ w then 0 else 1 : ℕ)
      let ej : ℤ := (if j ∈ w then 0 else 1 : ℕ)
      have hu := arcScan_lift_nonneg w 1 i j
      have hv := arcScan_lift_nonneg w 1 j i
      have hmax : max 0 (u + v - ei - ej) ≤ u + v :=
        max_le (add_nonneg hu hv) (by
          exact sub_le_self (u + v - ei) (Int.natCast_nonneg _) |>.trans
            (sub_le_self (u + v) (Int.natCast_nonneg _)))
      rw [arcScan_cons x w 1 i j, arcScan_cons x w 1 j i]
      simp only [List.count_append, List.count_cons_of_ne hxi, List.count_cons_of_ne hxj,
        List.count_nil, add_zero, List.length_append, List.length_cons, List.length_nil, ho,
        List.mem_cons, Ne.symm hxi, Ne.symm hxj, false_or, arcScanUpdate, hxi, hxj, if_false,
        pairPotential, Nat.cast_add, Nat.cast_one]
      apply sub_nonneg.mp
      calc
        _ = u + v - max 0 (u + v - ei - ej) := by ring
        _ ≥ 0 := sub_nonneg.mpr hmax

/-- The pair potential at a suffix bounds the sum of the two completed scan defects. -/
theorem pairPotential_le_defect (rest w : List (Fin n)) {i j : Fin n} (hij : i ≠ j) :
    pairPotential w.length (rest.count i) (rest.count j)
        (rest.length - rest.count i - rest.count j)
        (if i ∈ w then 0 else 1) (if j ∈ w then 0 else 1)
        (arcScan w 1 i j) (arcScan w 1 j i) ≤
      (arcScan (rest ++ w) 1 i j).2 + (arcScan (rest ++ w) 1 j i).2 := by
  induction rest using List.reverseRecOn generalizing w with
  | nil =>
    simp only [List.count_nil, List.length_nil, Nat.sub_zero, List.nil_append, pairPotential,
      Nat.cast_zero, add_zero, sub_zero, zero_mul]
    exact (sub_le_self _ (mul_nonneg (Int.natCast_nonneg _) (by omega))).trans
      (sub_le_self _ (mul_nonneg (Int.natCast_nonneg _) (by omega)))
  | append_singleton rest x ih =>
    simpa only [List.append_assoc, List.singleton_append] using
      (pairPotential_step rest w x hij).trans (ih (x :: w))

end AnholcerEtAl2026

namespace AnholcerEtAl2026

private structure SearchPair (n : ℕ) where
  left : Fin n
  right : Fin n
  forward : ℤ × ℤ := (0, 0)
  backward : ℤ × ℤ := (0, 0)

private def searchPairs (n : ℕ) : List (SearchPair n) :=
  (List.finRange n).flatMap fun i =>
    ((List.finRange n).filter (i < ·)).map fun j => ⟨i, j, (0, 0), (0, 0)⟩

private def SearchPair.add {n : ℕ} (k s : ℕ) (x : Fin n) (p : SearchPair n) : SearchPair n :=
  { p with
    forward := arcScanUpdate p.left p.right x k (decide (p.right.val < s)) p.forward
    backward := arcScanUpdate p.right p.left x k (decide (p.left.val < s)) p.backward }

private def SeenMatches {n : ℕ} (s : ℕ) (w : List (Fin n)) : Prop :=
  ∀ x : Fin n, x.val < s ↔ x ∈ w

private theorem seenMatches_cons {n : ℕ} {s : ℕ} {w : List (Fin n)} {x : Fin n}
    (h : SeenMatches s w) (hx : x.val ≤ s) : SeenMatches (max s (x.val+1)) (x :: w) := by
  intro y
  rw [List.mem_cons, ← h y]
  constructor
  · intro hy
    by_cases hy' : y.val < s
    · exact Or.inr hy'
    · exact Or.inl (Fin.ext (by omega))
  · rintro (rfl | hy) <;> omega

private def PairMatches {n : ℕ} (w : List (Fin n)) (p : SearchPair n) : Prop :=
  p.left < p.right ∧ p.forward = arcScan w 1 p.left p.right ∧
    p.backward = arcScan w 1 p.right p.left

private theorem initial_matches (n : ℕ) : ∀ p ∈ searchPairs n, PairMatches [] p := by
  intro p hp
  simp only [searchPairs, List.mem_flatMap, List.mem_map, List.mem_filter] at hp
  obtain ⟨i, _, j, ⟨_, hij⟩, rfl⟩ := hp
  exact ⟨of_decide_eq_true hij, rfl, rfl⟩

private theorem add_matches {n s : ℕ} {w : List (Fin n)} (hseen : SeenMatches s w) {p : SearchPair n}
    (hp : PairMatches w p) (x : Fin n) : PairMatches (x :: w) (p.add (w.length+1) s x) := by
  have hi (a : Fin n) : (a.val < s) = (1 ≤ w.count a) := by
    apply propext
    rw [hseen a, ← List.count_pos_iff]
    omega
  exact ⟨hp.1, by simp [SearchPair.add, arcScan_cons, hi, hp.2.1],
    by simp [SearchPair.add, arcScan_cons, hi, hp.2.2]⟩

private def CanRead {n : ℕ} : ℕ → List (Fin n) → Prop
  | _, [] => True
  | s, a :: u => a.val ≤ s ∧ CanRead (max s (a.val+1)) u

private theorem canonical_canRead {n s : ℕ} (u : List (Fin n))
    (h : CanonicalFrom s u) : CanRead s u := by
  induction u generalizing s with
  | nil => trivial
  | cons a u ih => exact ⟨h.1, ih h.2⟩

private theorem arcScan_map {n : ℕ} (e : Equiv.Perm (Fin n)) (w : List (Fin n))
    (i j : Fin n) : arcScan (w.map e) 1 (e i) (e j) = arcScan w 1 i j := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have hc : (w.map e).count (e j) = w.count j := List.count_map_of_injective w e e.injective j
    simp [List.map_cons, arcScan_cons, arcScanUpdate, hc, ih]

private def SearchPair.countAdmissible {n : ℕ} (m k s : ℕ) (r : Fin n → ℕ)
    (p : SearchPair n) : Bool :=
  let a := r p.left
  let b := r p.right
  let o := m-k-a-b
  let ei := if p.left.val < s then 0 else 1
  let ej := if p.right.val < s then 0 else 1
  decide (pairPotential k a b o ei ej p.forward p.backward ≤ 0 ∧
    arcPotential k a b o ej p.forward ≤ 0 ∧ arcPotential k b a o ei p.backward ≤ 0)

private def reduceCount {n : ℕ} (r : Fin n → ℕ) (x : Fin n) : Fin n → ℕ :=
  fun a => r a - if a = x then 1 else 0

private def checkCount {n : ℕ} (m : ℕ) : ℕ → ℕ → ℕ → (Fin n → ℕ) → List (SearchPair n) → Bool
  | 0, k, s, r, pairs => !(pairs.all (SearchPair.countAdmissible m k s r))
  | f+1, k, s, r, pairs =>
    !(pairs.all (SearchPair.countAdmissible m k s r)) ||
      (List.finRange (min n (s+1))).all fun x =>
        let a : Fin n := ⟨x.val, lt_of_lt_of_le x.isLt (Nat.min_le_left _ _)⟩
        r a == 0 || checkCount m f (k+1) (max s (x.val+1)) (reduceCount r a)
          (pairs.map (SearchPair.add (k+1) s a))

private theorem count_pair_passes {n m s : ℕ}
    (u w : List (Fin n)) (p : SearchPair n) (hseen : SeenMatches s w)
    (hh : PairMatches w p) (hm : (u.reverse ++ w).length = m)
    (hall : ∀ a : Fin n, a ∈ u.reverse ++ w)
    (hfin : ∀ a b : Fin n, a ≠ b → (arcScan (u.reverse ++ w) 1 a b).2 ≤ 0) :
    p.countAdmissible m w.length s (u.count ·) = true := by
  have hpair := pairPotential_le_defect u.reverse w hh.1.ne
  have h1 := arcPotential_le_defect u.reverse w hh.1.ne (hall p.right)
  have h2 := arcPotential_le_defect u.reverse w hh.1.ne.symm (hall p.left)
  simp only [List.count_reverse, List.length_reverse] at hpair h1 h2
  have hm' : m - w.length = u.length := by
    simp only [List.length_append, List.length_reverse] at hm
    omega
  simp only [SearchPair.countAdmissible, hm', hh.2.1, hh.2.2, hseen p.left, hseen p.right, decide_eq_true_eq]
  have hf := hfin p.left p.right hh.1.ne
  have hb := hfin p.right p.left hh.1.ne.symm
  rw [Nat.sub_right_comm u.length (u.count p.right) (u.count p.left)] at h2
  exact ⟨hpair.trans (add_nonpos hf hb), h1.trans (mul_nonpos_of_nonneg_of_nonpos (by decide) hf),
    h2.trans (mul_nonpos_of_nonneg_of_nonpos (by decide) hb)⟩

private theorem checkCount_complete {n : ℕ} (m : ℕ)
    (u w : List (Fin n)) (s : ℕ) (pairs : List (SearchPair n))
    (hseen : SeenMatches s w) (hread : CanRead s u)
    (hmatch : ∀ p ∈ pairs, PairMatches w p)
    (hm : (u.reverse ++ w).length = m)
    (hall : ∀ a : Fin n, a ∈ u.reverse ++ w)
    (hfin : ∀ a b : Fin n, a ≠ b → (arcScan (u.reverse ++ w) 1 a b).2 ≤ 0) :
    checkCount m u.length w.length s (u.count ·) pairs = false := by
  induction u generalizing w s pairs with
  | nil =>
    have hpass := List.all_eq_true.mpr fun p hp => count_pair_passes [] w p hseen
      (hmatch p hp) hm hall hfin
    simp only [checkCount, List.length_nil, hpass, Bool.not_true]
  | cons a u ih =>
    have hpass := List.all_eq_true.mpr fun p hp => count_pair_passes (a :: u) w p hseen
      (hmatch p hp) hm hall hfin
    obtain ⟨ha, hu⟩ := hread
    have hlen : (u.reverse ++ a :: w) = (a :: u).reverse ++ w := by simp
    have hmatches : ∀ p ∈ pairs.map (SearchPair.add (w.length+1) s a), PairMatches (a :: w) p := by
      intro p hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      exact add_matches hseen (hmatch q hq) a
    have hstep : reduceCount ((a :: u).count ·) a = (u.count ·) := by
      funext x
      by_cases hx : x = a
      · subst x; simp [reduceCount]
      · rw [reduceCount, if_neg hx, List.count_cons_of_ne (Ne.symm hx), Nat.sub_zero]
    let x : Fin (min n (s+1)) := ⟨a.val, by have := a.isLt; omega⟩
    have hchild := ih (a::w) (max s (a.val+1)) (pairs.map (SearchPair.add (w.length+1) s a))
      (seenMatches_cons hseen ha) hu hmatches (by simpa only [hlen] using hm)
      (by simpa only [hlen] using hall) (by simpa only [hlen] using hfin)
    simp only [List.length_cons, checkCount, hpass, Bool.not_true, Bool.false_or]
    cases h : (List.finRange (min n (s+1))).all _ with
    | false => rfl
    | true =>
      have hh := List.all_eq_true.mp h x (List.mem_finRange x)
      change ((a :: u).count a == 0 || checkCount m u.length (w.length+1) (max s (a.val+1))
        (reduceCount ((a :: u).count ·) a) (pairs.map (SearchPair.add (w.length+1) s a))) = true at hh
      simp only [List.length_cons] at hchild
      simpa [hstep, hchild] using hh

private def compositions : (n m : ℕ) → List (Fin n → ℕ)
  | 0, m => if m == 0 then [Fin.elim0] else []
  | n+1, m => (List.range m).flatMap fun h => (compositions n (m-h-1)).map (Fin.cons (h+1))

private theorem mem_compositions {n m : ℕ} (r : Fin n → ℕ)
    (hpos : ∀ a, 0 < r a) (hm : ∑ a, r a = m) : r ∈ compositions n m := by
  induction n generalizing m with
  | zero =>
    have hm' : m = 0 := by simpa using hm.symm
    rw [hm']
    simp only [compositions, beq_self_eq_true, if_true, List.mem_singleton]
    exact funext fun a => Fin.elim0 a
  | succ n ih =>
    have hp := hpos 0
    rw [Fin.sum_univ_succ] at hm
    have htail : (∑ a : Fin n, Fin.tail r a) = m-(r 0-1)-1 := by
      unfold Fin.tail
      omega
    have hval : r 0-1+1 = r 0 := by omega
    change r ∈ (List.range m).flatMap _
    apply List.mem_flatMap.mpr
    refine ⟨r 0-1, List.mem_range.mpr (by omega), List.mem_map.mpr ?_⟩
    refine ⟨Fin.tail r, ih _ (fun a => hpos a.succ) htail, ?_⟩
    rw [hval, Fin.cons_self_tail]

private theorem sum_counts {n : ℕ} (w : List (Fin n)) : ∑ a, w.count a = w.length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.count_cons, List.length_cons, Finset.sum_add_distrib, ih]
    have h : (∑ b : Fin n, if a == b then 1 else 0) = 1 := by
      simp [beq_iff_eq]
    omega

def spectrumCheckLength (n m : ℕ) : Bool :=
  (compositions n m).all fun r => checkCount m m 0 0 r (searchPairs n)

theorem spectrumCheckLength_excludes {n m : ℕ}
    (hcheck : spectrumCheckLength n m = true) (w : List (Fin n)) (hm : w.length = m)
    (hall : ∀ a : Fin n, a ∈ w) (hw : Universal ⊤ w) : False := by
  obtain ⟨e, he⟩ := exists_canonical_relabel w
  have hs : SeenMatches (n := n) 0 [] := by intro x; simp
  let u := (w.map e).reverse
  have hu : u.length = m := by simp [u, hm]
  have hword : u.reverse ++ [] = w.map e := by simp [u]
  have hmem (a : Fin n) : a ∈ u.reverse ++ [] := by
    rw [hword, List.mem_map]
    exact ⟨e.symm a, hall _, e.apply_symm_apply _⟩
  have hfin : ∀ a b : Fin n, a ≠ b → (arcScan (u.reverse ++ []) 1 a b).2 ≤ 0 := by
    intro a b hab
    obtain ⟨i, rfl⟩ := e.surjective a
    obtain ⟨j, rfl⟩ := e.surjective b
    rw [hword, arcScan_map]
    exact (universal_iff_arcScan _ _).mp hw i j (by simpa using hab)
  have hpos (a : Fin n) : 0 < u.count a := List.count_pos_iff.mpr (by simpa using hmem a)
  have hr := mem_compositions (u.count ·) hpos ((sum_counts u).trans hu)
  have htrue := List.all_eq_true.mp hcheck _ hr
  have hfalse := checkCount_complete m u [] 0 (searchPairs n) hs (canonical_canRead _ he)
    (initial_matches n) (by simpa using hu) hmem hfin
  simp only [hu, List.length_nil] at hfalse
  change checkCount m m 0 0 (u.count ·) (searchPairs n) = true at htrue
  rw [htrue] at hfalse
  contradiction

end AnholcerEtAl2026

namespace AnholcerEtAl2026
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem countCheck_3_12 : spectrumCheckLength 3 12 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem countCheck_3_13 : spectrumCheckLength 3 13 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem countCheck_3_14 : spectrumCheckLength 3 14 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem countCheck_3_15 : spectrumCheckLength 3 15 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem countCheck_3_16 : spectrumCheckLength 3 16 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem countCheck_3_17 : spectrumCheckLength 3 17 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem countCheck_3_18 : spectrumCheckLength 3 18 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem countCheck_3_19 : spectrumCheckLength 3 19 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem countCheck_3_20 : spectrumCheckLength 3 20 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem countCheck_3_21 : spectrumCheckLength 3 21 = true := by decide +kernel

end AnholcerEtAl2026

namespace AnholcerEtAl2026
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem countCheck_4_12 : spectrumCheckLength 4 12 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem countCheck_4_13 : spectrumCheckLength 4 13 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem countCheck_4_14 : spectrumCheckLength 4 14 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem countCheck_4_15 : spectrumCheckLength 4 15 = true := by decide +kernel

end AnholcerEtAl2026

namespace AnholcerEtAl2026
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem countCheck_5_16 : spectrumCheckLength 5 16 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem countCheck_5_17 : spectrumCheckLength 5 17 = true := by decide +kernel

end AnholcerEtAl2026

namespace AnholcerEtAl2026

open Finset

private theorem spectrum_taken_mem {n m : ℕ} (σ : Fin n → Equiv.Perm (Fin m))
    (f : Fin m → Fin n) (t : Fin m) : taken σ f t ∈ rem σ f t := by
  have best_mem (a : Fin n) (S : Finset (Fin m)) (h : S.Nonempty) (g : Fin m) :
      best σ a S g ∈ S := by
    rw [best, dif_pos h]
    obtain ⟨x, hx, he⟩ := mem_map.mp (max'_mem (S.map (σ a).toEmbedding) (by simpa using h))
    rw [← he]
    simpa using hx
  have card_rem (k : ℕ) : (rem σ f k).card = m - k := by
    induction k with
    | zero => simp [rem]
    | succ k ih =>
      by_cases hk : k < m
      · have h : (rem σ f k).Nonempty := card_pos.mp (by omega)
        rw [rem, dif_pos hk, sdiff_singleton_eq_erase, card_erase_of_mem (best_mem _ _ h _), ih]
        omega
      · rw [rem, dif_neg hk, ih]
        omega
  exact best_mem _ _ (card_pos.mp (by rw [card_rem]; exact Nat.sub_pos_of_lt t.isLt)) _

private theorem spectrum_taken_rank_lt {n m : ℕ} (σ : Fin n → Equiv.Perm (Fin m))
    (f : Fin m → Fin n) {s t : Fin m} (hst : s < t) :
    σ (f s) (taken σ f t) < σ (f s) (taken σ f s) := by
  have hrem : Antitone (rem σ f) := by
    apply antitone_nat_of_succ_le
    intro k
    rw [rem]
    split_ifs <;> simp
  have ht := hrem (show (s : ℕ) + 1 ≤ t from hst) (spectrum_taken_mem σ f t)
  rw [rem, dif_pos s.isLt, mem_sdiff, mem_singleton] at ht
  have hne : taken σ f t ≠ taken σ f s := ht.2
  have h := ht.1
  change taken σ f t ∈ rem σ f s at h
  apply lt_of_le_of_ne _ ((σ (f s)).injective.ne hne)
  change σ (f s) (taken σ f t) ≤ σ (f s) (best σ (f s) (rem σ f s) s)
  rw [best, dif_pos (show (rem σ f s).Nonempty from ⟨_, h⟩), Equiv.apply_symm_apply]
  exact le_max' ((rem σ f s).map (σ (f s)).toEmbedding) (σ (f s) (taken σ f t))
    (mem_map.mpr ⟨_, h, rfl⟩)

private theorem spectrum_taken_injective {n m : ℕ} (σ : Fin n → Equiv.Perm (Fin m))
    (f : Fin m → Fin n) : Function.Injective (taken σ f) := by
  intro s t h
  rcases lt_trichotomy s t with hst | rfl | hts
  · exact ((spectrum_taken_rank_lt σ f hst).ne (congrArg (σ (f s)) h.symm)).elim
  · rfl
  · exact ((spectrum_taken_rank_lt σ f hts).ne (congrArg (σ (f t)) h)).elim

private theorem spectrum_cval_le {n : ℕ} (w : List (Fin n))
    (σ : Fin n → Equiv.Perm (Fin w.length)) (s : Fin w.length) :
    cval w s ≤ val σ (w.get s) (taken σ (turnFn w) s) := by
  let r := σ (w.get s) ∘ taken σ (turnFn w)
  have hcard : (Ioi s).card ≤ (Iio (r s)).card := by
    apply card_le_card_of_injOn r _ ((σ (w.get s)).injective.comp
      (spectrum_taken_injective σ (turnFn w))).injOn
    intro t ht
    exact mem_Iio.mpr (spectrum_taken_rank_lt σ (turnFn w) (mem_Ioi.mp ht))
  rw [Fin.card_Ioi, Fin.card_Iio] at hcard
  change w.length - (s : ℕ) ≤ (r s : ℕ) + 1
  omega

private theorem spectrum_floor_le {n : ℕ} (w : List (Fin n))
    (σ : Fin n → Equiv.Perm (Fin w.length)) (a : Fin n) :
    F w a ≤ worth σ a (bundle σ (turnFn w) a) := by
  change ∑ t ∈ turnsOf w a, cval w t ≤
    ∑ g ∈ (turnsOf w a).image (taken σ (turnFn w)), val σ a g
  rw [sum_image (fun _ _ _ _ h => spectrum_taken_injective σ (turnFn w) h)]
  apply sum_le_sum
  intro t ht
  have ha : w.get t = a := (mem_filter.mp ht).2
  rw [← ha]
  exact spectrum_cval_le w σ t

private theorem spectrum_universal_small_bundles {n : ℕ} {G : SimpleGraph (Fin n)}
    {w : List (Fin n)} (hcard : ∀ a, (turnsOf w a).card ≤ 2)
    (hvalue : ∀ σ : Fin n → Equiv.Perm (Fin w.length), ∀ i j, G.Adj i j →
      (turnsOf w j).card = 2 → ∀ t ∈ turnsOf w j,
      val σ i (taken σ (turnFn w) t) ≤ worth σ i (bundle σ (turnFn w) i)) : Universal G w := by
  intro σ i j hij g hg
  let B := (turnsOf w j).image (taken σ (turnFn w))
  change g ∈ B at hg
  change worth σ i (B \ {g}) ≤ _
  have hB : B.card = (turnsOf w j).card :=
    card_image_of_injective _ (spectrum_taken_injective σ (turnFn w))
  have hd : (B \ {g}).card = B.card - 1 := by
    rw [sdiff_singleton_eq_erase, card_erase_of_mem hg]
  have hj := hcard j
  by_cases h : (B \ {g}).Nonempty
  · have hpos := h.card_pos
    have htwo : (turnsOf w j).card = 2 := by omega
    obtain ⟨x, hx⟩ := card_eq_one.mp (show (B \ {g}).card = 1 by omega)
    have hxB : x ∈ B := sdiff_subset (t := {g}) (by rw [hx]; exact mem_singleton_self _)
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hxB
    simpa [hx, worth] using hvalue σ i j hij htwo t ht
  · simp [not_nonempty_iff_eq_empty.mp h, worth]

private theorem spectrum_universal_of_floor {n : ℕ} {w : List (Fin n)}
    (hcard : ∀ a, (turnsOf w a).card ≤ 2) (hF : ∀ a, w.length ≤ F w a) :
    Universal ⊤ w := by
  apply spectrum_universal_small_bundles hcard
  intro σ i j _ _ t _
  exact (Nat.succ_le_of_lt (σ i (taken σ (turnFn w) t)).isLt).trans
    ((hF i).trans (spectrum_floor_le w σ i))

private theorem spectrum_mem_turns_ofFn {n m : ℕ} (f : Fin m → Fin n)
    (a : Fin n) (t : Fin (List.ofFn f).length) :
    t ∈ turnsOf (List.ofFn f) a ↔ f (Fin.cast List.length_ofFn t) = a := by
  simp only [turnsOf, mem_filter, mem_univ, true_and, List.get_ofFn]

/-- Complete graphs on one or two agents have universal orders of every length. -/
theorem complete_graph_spectrum_small
    (dichotomy : ∀ {n : ℕ} (G : SimpleGraph (Fin n)),
      [spectrum G = Set.univ, (spectrum G).Infinite,
        ∃ f : ℕ → Fin n, ∀ m, Universal G (List.ofFn fun t : Fin m => f t),
        (∃ v, ∀ u, ¬ G.Adj v u) ∨ HasK2Component G].TFAE)
    {n : ℕ} (hn : 1 ≤ n) (hn' : n ≤ 2) : spectrum (⊤ : SimpleGraph (Fin n)) = Set.univ := by
  let G : SimpleGraph (Fin n) := ⊤
  have hG : (∃ v, ∀ u, ¬ G.Adj v u) ∨ HasK2Component G := by
    have hs : n = 1 ∨ n = 2 := by omega
    rcases hs with rfl | rfl
    · exact Or.inl ⟨0, fun u hu => hu.ne (Subsingleton.elim _ _)⟩
    · refine Or.inr ⟨0, 1, by decide, ?_, ?_⟩
      · intro u hu
        have h := hu.ne
        apply Fin.ext
        have hval : (u : ℕ) ≠ 0 := fun h' => h (Fin.ext h'.symm)
        change (u : ℕ) = 1
        omega
      · intro u hu
        have h := hu.ne
        apply Fin.ext
        have hval : (u : ℕ) ≠ 1 := fun h' => h (Fin.ext h'.symm)
        change (u : ℕ) = 0
        omega
  obtain ⟨f, hf⟩ := ((dichotomy G).out 3 2).mp hG
  apply Set.eq_univ_of_forall
  intro m
  exact ⟨List.ofFn fun t : Fin m => f t, List.length_ofFn, hf m⟩

/-- Proposition 4.1 for the complete graph. -/
theorem complete_graph_spectrum_short {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ n + 1) :
    m ∈ spectrum (⊤ : SimpleGraph (Fin n)) := by
  by_cases h : m ≤ n
  · let f := Fin.castLE h
    refine ⟨List.ofFn f, List.length_ofFn, ?_⟩
    have hcard (a : Fin n) : (turnsOf (List.ofFn f) a).card ≤ 1 := by
      apply card_le_one.mpr
      intro s hs t ht
      apply Fin.ext
      exact congrArg (fun x : Fin n => x.val) (((spectrum_mem_turns_ofFn f a s).mp hs).trans
        ((spectrum_mem_turns_ofFn f a t).mp ht).symm)
    apply spectrum_universal_small_bundles (fun a => (hcard a).trans (by decide))
    intro σ i j hij hj
    have := hcard j
    omega
  · have hm' : m = n + 1 := by omega
    subst m
    let f (t : Fin (n + 1)) : Fin n := ⟨min t.val (n - 1), by omega⟩
    let w := List.ofFn f
    have hw : w.length = n + 1 := List.length_ofFn
    let p (a : Fin n) : Fin w.length := ⟨a.val, by have := a.isLt; omega⟩
    let q : Fin w.length := ⟨n, by omega⟩
    let last : Fin n := ⟨n - 1, by omega⟩
    have hget (t : Fin w.length) (a : Fin n) :
        t ∈ turnsOf w a ↔ min t.val (n - 1) = a.val :=
      (spectrum_mem_turns_ofFn f a t).trans Fin.ext_iff
    have hturns (a : Fin n) : turnsOf w a = if a = last then {p a, q} else {p a} := by
      ext t
      rw [hget]
      have ha := a.isLt
      have ht := t.isLt
      have hlast : a = last ↔ a.val = n - 1 := Fin.ext_iff
      by_cases h : a = last
      · have he := hlast.mp h
        simp only [h, if_true, mem_insert, mem_singleton, Fin.ext_iff, p, q]
        omega
      · have he := hlast.not.mp h
        simp only [h, if_false, mem_singleton, Fin.ext_iff, p]
        omega
    refine ⟨w, hw, ?_⟩
    apply spectrum_universal_small_bundles (G := ⊤)
    · intro a
      rw [hturns]
      split
      · exact (card_insert_le _ _).trans (by simp)
      · simp
    · intro σ i j hij hj t ht
      have hjlast : j = last := by
        by_contra hne
        simp [hturns, hne] at hj
      have hip : p i ∈ turnsOf w i := (hget _ _).mpr (by
        have := i.isLt
        change min i.val (n - 1) = i.val
        omega)
      have hij' : i.val ≠ n - 1 := fun h' => hij.ne (hjlast ▸ Fin.ext h')
      have hpt : p i < t := by
        have ht' := (hget _ _).mp ht
        rw [hjlast] at ht'
        change min t.val (n - 1) = n - 1 at ht'
        change i.val < t.val
        have := i.isLt
        omega
      have hown : w.get (p i) = i := (mem_filter.mp hip).2
      have hr := spectrum_taken_rank_lt σ (turnFn w) hpt
      change σ (w.get (p i)) (taken σ (turnFn w) t) <
        σ (w.get (p i)) (taken σ (turnFn w) (p i)) at hr
      rw [hown] at hr
      exact (show val σ i (taken σ (turnFn w) t) ≤ val σ i (taken σ (turnFn w) (p i)) from
        Nat.succ_le_succ hr.le).trans (single_le_sum (fun g _ => Nat.zero_le (val σ i g))
          (mem_image_of_mem _ hip))

/-- The snake gives the length `2 * n` in Proposition 4.2. -/
theorem complete_graph_spectrum_snake (n : ℕ) :
    2 * n ∈ spectrum (⊤ : SimpleGraph (Fin n)) := by
  let w := snake n
  have hw : w.length = 2 * n := List.length_ofFn
  let p (a : Fin n) : Fin w.length := ⟨a.val, by have := a.isLt; omega⟩
  let q (a : Fin n) : Fin w.length := ⟨2 * n - 1 - a.val, by have := a.isLt; omega⟩
  have hturns (a : Fin n) : turnsOf w a = {p a, q a} := by
    ext t
    rw [show t ∈ turnsOf w a ↔ (if t.val < n then t.val else 2 * n - 1 - t.val) = a.val from
      (spectrum_mem_turns_ofFn _ a t).trans Fin.ext_iff]
    simp only [mem_insert, mem_singleton, Fin.ext_iff, p, q]
    have ha := a.isLt
    have ht := t.isLt
    split_ifs <;> omega
  refine ⟨w, hw, spectrum_universal_of_floor ?_ ?_⟩
  · intro a
    rw [hturns]
    exact (card_insert_le _ _).trans (by simp)
  · intro a
    have ha := a.isLt
    have hpq : p a ≠ q a := by
      rw [Ne, Fin.ext_iff]
      change a.val ≠ 2 * n - 1 - a.val
      omega
    rw [F, hturns, sum_insert (by simpa using hpq), sum_singleton]
    change w.length ≤ w.length - a.val + (w.length - (2 * n - 1 - a.val))
    omega

/-- The modified snake gives the length `2 * n - 1` in Proposition 4.2. -/
theorem complete_graph_spectrum_snake' {n : ℕ} (hn : 1 ≤ n) :
    2 * n - 1 ∈ spectrum (⊤ : SimpleGraph (Fin n)) := by
  let w := snake' n hn
  have hw : w.length = 2 * n - 1 := List.length_ofFn
  let last : Fin n := ⟨n - 1, by omega⟩
  let p (a : Fin n) : Fin w.length := ⟨if a = last then 0 else a.val + 1, by
    have ha := a.isLt
    split_ifs with h
    · omega
    · have he : a.val ≠ n - 1 := fun he => h (Fin.ext he)
      omega⟩
  let q (a : Fin n) : Fin w.length := ⟨2 * n - 2 - a.val, by omega⟩
  have hturns (a : Fin n) : turnsOf w a = if a = last then {p a} else {p a, q a} := by
    ext t
    rw [show t ∈ turnsOf w a ↔
        (if t.val = 0 then n - 1 else if t.val ≤ n - 1 then t.val - 1 else 2 * n - 2 - t.val) = a.val from
      (spectrum_mem_turns_ofFn _ a t).trans Fin.ext_iff]
    have ha := a.isLt
    have ht := t.isLt
    by_cases h : a = last
    · have he : a.val = n - 1 := congrArg Fin.val h
      simp only [h, if_true, mem_singleton, Fin.ext_iff, p]
      split_ifs <;> omega
    · have he : a.val ≠ n - 1 := fun he => h (Fin.ext he)
      simp only [h, if_false, mem_insert, mem_singleton, Fin.ext_iff, p, q]
      split_ifs <;> omega
  refine ⟨w, hw, spectrum_universal_of_floor ?_ ?_⟩
  · intro a
    rw [hturns]
    split
    · simp
    · exact (card_insert_le _ _).trans (by simp)
  · intro a
    by_cases h : a = last
    · rw [F, hturns, if_pos h, sum_singleton]
      simp [cval, p, h]
    · have ha := a.isLt
      have he : a.val ≠ n - 1 := fun he => h (Fin.ext he)
      have hpq : p a ≠ q a := by
        rw [Ne, Fin.ext_iff]
        change (if a = last then 0 else a.val + 1) ≠ 2 * n - 2 - a.val
        rw [if_neg h]
        omega
      rw [F, hturns, if_neg h, sum_insert (by simpa using hpq), sum_singleton]
      change w.length ≤ w.length - (if a = last then 0 else a.val + 1) +
        (w.length - (2 * n - 2 - a.val))
      rw [if_neg h]
      omega

/-- The general positive inclusions for the complete-graph spectrum. -/
theorem complete_graph_spectrum_of_lengths {n : ℕ} (hn : 1 ≤ n) :
    Set.Iic (n + 1) ∪ {2 * n - 1, 2 * n} ⊆ spectrum (⊤ : SimpleGraph (Fin n)) := by
  intro m hm
  simp only [Set.mem_union, Set.mem_Iic, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  rcases hm with hm | rfl | rfl
  · exact complete_graph_spectrum_short hn hm
  · exact complete_graph_spectrum_snake' hn
  · exact complete_graph_spectrum_snake n

end AnholcerEtAl2026

namespace AnholcerEtAl2026

private theorem scan3 (w : List (Fin 3)) (hlo : 12 ≤ w.length)
    (hhi : w.length ≤ 21) (hall : ∀ a, a ∈ w) (hw : Universal ⊤ w) : False := by
  have hcases : w.length = 12 ∨ w.length = 13 ∨ w.length = 14 ∨ w.length = 15 ∨ w.length = 16 ∨ w.length = 17 ∨ w.length = 18 ∨ w.length = 19 ∨ w.length = 20 ∨ w.length = 21 := by omega
  rcases hcases with hm | hm | hm | hm | hm | hm | hm | hm | hm | hm
  · exact spectrumCheckLength_excludes countCheck_3_12 w hm hall hw
  · exact spectrumCheckLength_excludes countCheck_3_13 w hm hall hw
  · exact spectrumCheckLength_excludes countCheck_3_14 w hm hall hw
  · exact spectrumCheckLength_excludes countCheck_3_15 w hm hall hw
  · exact spectrumCheckLength_excludes countCheck_3_16 w hm hall hw
  · exact spectrumCheckLength_excludes countCheck_3_17 w hm hall hw
  · exact spectrumCheckLength_excludes countCheck_3_18 w hm hall hw
  · exact spectrumCheckLength_excludes countCheck_3_19 w hm hall hw
  · exact spectrumCheckLength_excludes countCheck_3_20 w hm hall hw
  · exact spectrumCheckLength_excludes countCheck_3_21 w hm hall hw

private theorem scan4 (w : List (Fin 4)) (hlo : 12 ≤ w.length)
    (hhi : w.length ≤ 15) (hall : ∀ a, a ∈ w) (hw : Universal ⊤ w) : False := by
  have hcases : w.length = 12 ∨ w.length = 13 ∨ w.length = 14 ∨ w.length = 15 := by omega
  rcases hcases with hm | hm | hm | hm
  · exact spectrumCheckLength_excludes countCheck_4_12 w hm hall hw
  · exact spectrumCheckLength_excludes countCheck_4_13 w hm hall hw
  · exact spectrumCheckLength_excludes countCheck_4_14 w hm hall hw
  · exact spectrumCheckLength_excludes countCheck_4_15 w hm hall hw

private theorem scan5 (w : List (Fin 5)) (hlo : 16 ≤ w.length)
    (hhi : w.length ≤ 17) (hall : ∀ a, a ∈ w) (hw : Universal ⊤ w) : False := by
  have hcases : w.length = 16 ∨ w.length = 17 := by omega
  rcases hcases with hm | hm
  · exact spectrumCheckLength_excludes countCheck_5_16 w hm hall hw
  · exact spectrumCheckLength_excludes countCheck_5_17 w hm hall hw

end AnholcerEtAl2026

namespace AnholcerEtAl2026

private theorem universal_of_nonpositive_scan {n : ℕ} {w : List (Fin n)}
    (h : ∀ i j : Fin n, i ≠ j → (arcScan w 1 i j).2 ≤ 0) : Universal ⊤ w :=
  (universal_iff_arcScan _ w).mpr fun i j hij => h i j hij.ne

private theorem count_sub_one_le_scan_of_absent {n : ℕ} (w : List (Fin n))
    (i j : Fin n) (hi : i ∉ w) : (↑(w.count j - 1) : ℤ) ≤ (arcScan w 1 i j).2 := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have hai : a ≠ i := fun h => hi (List.mem_cons.mpr (Or.inl h.symm))
    have hw : i ∉ w := fun h => hi (List.mem_cons.mpr (Or.inr h))
    have hd := ih hw
    rw [arcScan_cons, List.count_cons]
    by_cases haj : a = j
    · subst a
      by_cases hj : 1 ≤ w.count j
      · simp [arcScanUpdate, hai, hj]
        omega
      · have hzero : w.count j = 0 := by omega
        simpa [arcScanUpdate, hai, hzero] using hd
    · simp [arcScanUpdate, hai, haj]
      have hLift := arcScan_lift_nonneg w 1 i j
      omega

private theorem all_agents_mem_of_universal {n : ℕ} (w : List (Fin n))
    (hw : Universal ⊤ w) (hlen : n < w.length) : ∀ i : Fin n, i ∈ w := by
  have hex : ∃ j : Fin n, 1 < w.count j := by
    by_contra! h
    have hcard := List.toFinset_card_of_nodup (List.nodup_iff_count_le_one.mpr h)
    have hle : w.toFinset.card ≤ n := by
      simpa using Finset.card_le_univ w.toFinset
    omega
  obtain ⟨j, hj⟩ := hex
  intro i
  by_contra hi
  have hij : i ≠ j := fun h => hi (h ▸ List.count_pos_iff.mp (by omega : 0 < w.count j))
  have hd := (universal_iff_arcScan _ w).mp hw i j (by simpa using hij)
  have hc := count_sub_one_le_scan_of_absent w i j hi
  omega

/-- With both agents already in the suffix, the four retained weights cancel on each arc. -/
private theorem universal_prepend_abba {w : List (Fin 2)} (hw : Universal ⊤ w)
    (hall : ∀ a : Fin 2, a ∈ w) : Universal ⊤ (0 :: 1 :: 1 :: 0 :: w) := by
  apply universal_of_nonpositive_scan
  intro i j hij
  have hpair : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by
    simp only [Fin.ext_iff] at *
    omega
  have hkeep : 1 ≤ w.count j := by simp [hall j]
  have hscan := (universal_iff_arcScan _ w).mp hw i j (by simpa using hij)
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hpair <;>
    rw [arcScan_cons, arcScan_cons, arcScan_cons, arcScan_cons] <;>
    simp [arcScanUpdate, h01, Ne.symm h01, hkeep] <;>
    omega

private theorem two_agent_word (m : ℕ) :
    ∃ w : List (Fin 2), w.length = m ∧ Universal ⊤ w ∧ (2 ≤ m → ∀ a : Fin 2, a ∈ w) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hm : m < 6
    · have h : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨[], rfl, universal_of_nonpositive_scan (by decide), by decide⟩
      · exact ⟨[0], rfl, universal_of_nonpositive_scan (by decide), by decide⟩
      · exact ⟨[0, 1], rfl, universal_of_nonpositive_scan (by decide), by decide⟩
      · exact ⟨[0, 1, 1], rfl, universal_of_nonpositive_scan (by decide), by decide⟩
      · exact ⟨[0, 1, 1, 0], rfl, universal_of_nonpositive_scan (by decide), by decide⟩
      · exact ⟨[0, 1, 1, 0, 0], rfl, universal_of_nonpositive_scan (by decide), by decide⟩
    · obtain ⟨w, hlen, hw, hall⟩ := ih (m - 4) (by omega)
      have hmem := hall (by omega)
      refine ⟨0 :: 1 :: 1 :: 0 :: w, ?_, universal_prepend_abba hw hmem, ?_⟩
      · simp only [List.length_cons, hlen]
        omega
      · intro _ a
        simp [hmem a]

private theorem small_complete_spectrum {n : ℕ} (hn : 1 ≤ n) (hn' : n ≤ 2) :
    spectrum (⊤ : SimpleGraph (Fin n)) = Set.univ := by
  have h : n = 1 ∨ n = 2 := by omega
  apply Set.eq_univ_of_forall
  intro m
  rcases h with rfl | rfl
  · refine ⟨List.replicate m 0, by simp, ?_⟩
    intro σ i j hij
    exact (hij.ne (Subsingleton.elim i j)).elim
  · obtain ⟨w, hlen, hw, _⟩ := two_agent_word m
    exact ⟨w, hlen, hw⟩

/-- The additional three-agent witnesses from Table 2, with agent labels starting at zero. -/
private theorem three_agent_witness {m : ℕ} (hm : 7 ≤ m) (hm' : m ≤ 11) :
    m ∈ spectrum (⊤ : SimpleGraph (Fin 3)) := by
  have h : m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact ⟨[0, 1, 2, 0, 1, 2, 2], rfl, universal_of_nonpositive_scan (by decide)⟩
  · exact ⟨[0, 0, 1, 1, 2, 2, 2, 2], rfl, universal_of_nonpositive_scan (by decide)⟩
  · exact ⟨[0, 1, 2, 1, 2, 0, 2, 0, 1], rfl, universal_of_nonpositive_scan (by decide)⟩
  · exact ⟨[0, 1, 2, 2, 1, 0, 1, 2, 0, 0], rfl, universal_of_nonpositive_scan (by decide)⟩
  · exact ⟨[0, 1, 2, 0, 0, 1, 1, 2, 2, 2, 2], rfl, universal_of_nonpositive_scan (by decide)⟩

/-- The length-nine four-agent witness from Table 2. -/
private theorem four_agent_witness : 9 ∈ spectrum (⊤ : SimpleGraph (Fin 4)) :=
  ⟨[0, 1, 2, 3, 0, 1, 2, 3, 3], rfl, universal_of_nonpositive_scan (by decide)⟩

end AnholcerEtAl2026

open AnholcerEtAl2026

/-- The exact complete-graph spectrum from the size bounds, forbidden lengths and finite scans. -/
theorem solution
    (n : ℕ) :
    (1 ≤ n → n ≤ 2 → spectrum (⊤ : SimpleGraph (Fin n)) = Set.univ) ∧
    (n = 3 → spectrum (⊤ : SimpleGraph (Fin n)) = Set.Iic 11) ∧
    (n = 4 → spectrum (⊤ : SimpleGraph (Fin n)) = Set.Iic 5 ∪ {7, 8, 9}) ∧
    (5 ≤ n → spectrum (⊤ : SimpleGraph (Fin n)) = Set.Iic (n + 1) ∪ {2 * n - 1, 2 * n}) := by
  refine ⟨fun hn hn' => small_complete_spectrum hn hn', ?_, ?_, ?_⟩
  · rintro rfl
    apply Set.Subset.antisymm
    · rintro m ⟨w, rfl, hw⟩
      change w.length ≤ 11
      by_contra! hlo
      have hlen : 3 < w.length := by omega
      have hhi := (complete_graph_size_bounds (by decide) w hw hlen).2.2.2 rfl
      exact scan3 w (by omega) hhi (all_agents_mem_of_universal w hw hlen) hw
    · intro m hm
      change m ≤ 11 at hm
      by_cases h : m ≤ 4
      · exact complete_graph_spectrum_short (by decide) (by omega)
      have hcases : m = 5 ∨ m = 6 ∨ 7 ≤ m := by omega
      rcases hcases with rfl | rfl | hlo
      · exact complete_graph_spectrum_snake' (n := 3) (by decide)
      · exact complete_graph_spectrum_snake 3
      · exact three_agent_witness hlo hm
  · rintro rfl
    apply Set.Subset.antisymm
    · intro m hm
      by_contra hout
      simp only [Set.mem_union, Set.mem_Iic, Set.mem_insert_iff, Set.mem_singleton_iff] at hout
      obtain ⟨w, rfl, hw⟩ := hm
      have hlen : 4 < w.length := by omega
      by_cases hlo : 12 ≤ w.length
      · have hhi := (complete_graph_size_bounds (by decide) w hw hlen).2.2.1 rfl
        exact scan4 w hlo hhi (all_agents_mem_of_universal w hw hlen) hw
      · exact forbidden_lengths 4 w.length (by omega) ⟨w, rfl, hw⟩
    · intro m hm
      simp only [Set.mem_union, Set.mem_Iic, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
      rcases hm with hlo | rfl | rfl | rfl
      · exact complete_graph_spectrum_short (by decide) (by omega)
      · exact complete_graph_spectrum_snake' (n := 4) (by decide)
      · exact complete_graph_spectrum_snake 4
      · exact four_agent_witness
  · intro hn
    apply Set.Subset.antisymm _ (complete_graph_spectrum_of_lengths (by omega))
    intro m hm
    by_contra hout
    simp only [Set.mem_union, Set.mem_Iic, Set.mem_insert_iff, Set.mem_singleton_iff] at hout
    obtain ⟨w, rfl, hw⟩ := hm
    have hlen : n < w.length := by omega
    have hb := complete_graph_size_bounds (by omega) w hw hlen
    by_cases hn' : 6 ≤ n
    · have hhi := (hb.1 hn').2
      exact forbidden_lengths n w.length (by omega) ⟨w, rfl, hw⟩
    · obtain rfl : n = 5 := by omega
      by_cases hlo : 16 ≤ w.length
      · exact scan5 w hlo (hb.2.1 rfl) (all_agents_mem_of_universal w hw hlen) hw
      · exact forbidden_lengths 5 w.length (by omega) ⟨w, rfl, hw⟩

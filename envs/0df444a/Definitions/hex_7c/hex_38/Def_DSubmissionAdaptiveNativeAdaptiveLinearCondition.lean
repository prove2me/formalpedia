-- Prove2me | Definitions.hex_7c.hex_38.Def_DSubmissionAdaptiveNativeAdaptiveLinearCondition
-- name    : DSubmissionAdaptiveNativeAdaptiveLinearCondition
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T16:59:19.210041+00:00
-- url     : https://prove2.me/theorems/7c387ed5-40bf-5022-aaab-a235c38e7e71
-- title:
--   D module Submission.AdaptiveNative.AdaptiveLinearCondition
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_98.hex_b8.Def_DSubmissionAdaptiveNativeAdaptiveLinearCover
import Mathlib.Data.Nat.Choose.Sum

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # The deterministic coefficient-bit planner for linear difference masks -/

namespace AdaptiveDFT.AdaptiveLinearCondition

open AdaptiveDFT.AdaptiveLinearCover Finset
open scoped BigOperators
noncomputable section

abbrev Difference (s b : ℕ) := Fin s → {z : Letter b // z ≠ 0}
abbrev State (s b : ℕ) := Fin s → Fin b → Option Bit

variable {s b : ℕ}

def values (z : Difference s b) : Tuple s b := fun i => (z i).val

def unresolved (t : Fin b → Option Bit) (z : Letter b) : Prop := ∃ j, t j = none ∧ z j = 1
def parity (t : Fin b → Option Bit) (z : Letter b) := dot (fun j => (t j).getD 0) z

/-- The local probability, scaled by two, is 1 while an active coefficient
is unassigned and is otherwise 2 times the resolved parity. -/
def factor (t : Fin b → Option Bit) (z : Letter b) : ℕ := by
  classical exact if unresolved t z then 1 else if parity t z=1 then 2 else 0

def other (t : Fin b → Option Bit) (a : Fin b) (z : Letter b) :=
  ∑ j ∈ univ.erase a, (t j).getD 0 * z j
def openOther (t : Fin b → Option Bit) (a : Fin b) (z : Letter b) : Prop :=
  ∃ j, j≠a ∧ t j=none ∧ z j=1

theorem parity_split (t : Fin b → Option Bit) (a : Fin b) (z : Letter b) :
    parity t z = other t a z + (t a).getD 0 * z a :=
  (sum_erase_add _ _ (mem_univ a)).symm

theorem parity_write (t : Fin b → Option Bit) (a : Fin b) (z : Letter b) (v : Bit) :
    parity (Function.update t a (some v)) z = other t a z + v * z a := by
  rw [parity_split _ a, Function.update_self]
  congr 1
  apply sum_congr rfl
  intro j hj
  simp [(mem_erase.mp hj).1]

theorem unresolved_write (t : Fin b → Option Bit) (a : Fin b) (z : Letter b) (v : Bit) :
    unresolved (Function.update t a (some v)) z ↔ openOther t a z := by
  constructor
  · rintro ⟨j,hj,hz⟩
    by_cases h : j=a
    · subst j; simp at hj
    · exact ⟨j,h,by simpa [h] using hj,hz⟩
  · rintro ⟨j,h,hj,hz⟩
    exact ⟨j,by simpa [h] using hj,hz⟩

theorem unresolved_before (t : Fin b → Option Bit) (a : Fin b) (z : Letter b) (hn : t a=none) :
    unresolved t z ↔ openOther t a z ∨ z a=1 := by
  constructor
  · rintro ⟨j,hj,hz⟩
    by_cases h : j=a
    · exact .inr (h ▸ hz)
    · exact .inl ⟨j,h,hj,hz⟩
  · rintro (⟨j,_,hj,hz⟩|h)
    · exact ⟨j,hj,hz⟩
    · exact ⟨a,hn,h⟩

theorem factor_avg (t : Fin b → Option Bit) (a : Fin b) (z : Letter b) (hn : t a=none) :
    factor (Function.update t a (some 0)) z + factor (Function.update t a (some 1)) z = 2*factor t z := by
  classical
  have hc : ∀ v : Bit, v=0 ∨ v=1 := by decide
  have htwo : (1+1 : Bit)=0 := by decide
  rcases hc (other t a z) with h|h <;> rcases hc (z a) with hz|hz <;> by_cases ho : openOther t a z <;>
    simp [factor, unresolved_write, unresolved_before t a z hn, parity_write, parity_split t a z, hn, h, hz, ho, htwo]

def score (t : State s b) (z : Difference s b) := ∏ i, factor (t i) (z i).val
def total (t : State s b) (U : Finset (Difference s b)) := ∑ z ∈ U, score t z

def put (t : State s b) (p : Fin s × Fin b) (v : Bit) : State s b :=
  Function.update t p.1 (Function.update (t p.1) p.2 (some v))

theorem score_avg (t : State s b) (p : Fin s × Fin b) (z : Difference s b) (hn : t p.1 p.2=none) :
    score (put t p 0) z + score (put t p 1) z = 2*score t z := by
  let rest := ∏ i ∈ univ.erase p.1, factor (t i) (z i).val
  have hs (v : Bit) : score (put t p v) z = rest * factor (Function.update (t p.1) p.2 (some v)) (z p.1).val := by
    unfold score
    rw [← prod_erase_mul _ _ (mem_univ p.1)]
    congr 1
    · apply prod_congr rfl
      intro i hi
      simp [put,(mem_erase.mp hi).1]
    · simp [put]
  have hbase : score t z = rest * factor (t p.1) (z p.1).val := (prod_erase_mul _ _ (mem_univ p.1)).symm
  rw [hs,hs,← Nat.mul_add, factor_avg _ _ _ hn,hbase]
  ring

theorem total_avg (t : State s b) (p : Fin s × Fin b) (U : Finset (Difference s b)) (hn : t p.1 p.2=none) :
    total (put t p 0) U + total (put t p 1) U = 2*total t U := by
  simp only [total, ← sum_add_distrib, score_avg _ _ _ hn, mul_sum]

def pending (t : State s b) (z : Difference s b) : Finset (Fin s) := by
  classical exact univ.filter fun i => unresolved (t i) (z i).val

def viable (t : State s b) (z : Difference s b) : Prop :=
  ∀ i, ¬unresolved (t i) (z i).val → parity (t i) (z i).val = 1

/-- This is the integer expression evaluated in the numerical planner: zero
on a violated resolved constraint, or 2 to the number of resolved constraints. -/
theorem score_formula (t : State s b) (z : Difference s b) :
    score t z = (by classical exact if viable t z then 2^(s-(pending t z).card) else 0) := by
  classical
  by_cases hv : viable t z
  · rw [if_pos hv]
    have hf (i : Fin s) : factor (t i) (z i).val = if unresolved (t i) (z i).val then 1 else 2 := by
      by_cases h : unresolved (t i) (z i).val
      · simp [factor,h]
      · simp [factor,h,hv i h]
    have hc := card_filter_add_card_filter_not (s:=univ) (fun i : Fin s => unresolved (t i) (z i).val)
    simp only [card_univ,Fintype.card_fin] at hc
    have he : (univ.filter fun i : Fin s => ¬unresolved (t i) (z i).val).card = s-(pending t z).card := by
      unfold pending
      omega
    simp [score,hf,prod_ite,he]
  · rw [if_neg hv]
    unfold viable at hv
    push Not at hv
    obtain ⟨i,hi,hp⟩ := hv
    exact prod_eq_zero (mem_univ i) (by simp [factor,hi,hp])

theorem total_bound (t : State s b) (U : Finset (Difference s b)) : total t U ≤ U.card*2^s := by
  classical
  calc _ ≤ ∑ _z ∈ U, 2^s := sum_le_sum fun z _ => by
          rw [score_formula]
          split
          · exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
          · exact Nat.zero_le _
       _ = _ := by simp

/-- The two integer candidate sums use the reference implementation's strict tie break. -/
def choose (t : State s b) (U : Finset (Difference s b)) (p : Fin s × Fin b) :=
  if (t p.1 p.2).isSome then t else put t p (if total (put t p 0) U < total (put t p 1) U then 1 else 0)

theorem choose_ge (t : State s b) (U : Finset (Difference s b)) (p : Fin s × Fin b) :
    total t U ≤ total (choose t U p) U := by
  cases h : t p.1 p.2 with
  | some v => simp [choose,h]
  | none =>
    have ha := total_avg t p U h
    by_cases hc : total (put t p 0) U < total (put t p 1) U <;> simp [choose,h,hc] <;> omega

def fill (U : Finset (Difference s b)) : List (Fin s × Fin b) → State s b → State s b
  | [],t => t
  | p::ps,t => fill U ps (choose t U p)

theorem fill_ge (U : Finset (Difference s b)) (ps : List (Fin s × Fin b)) (t : State s b) :
    total t U ≤ total (fill U ps t) U := by
  induction ps generalizing t with
  | nil => exact le_rfl
  | cons p ps ih => exact (choose_ge _ _ _).trans (ih _)

theorem fill_known (U : Finset (Difference s b)) (ps : List (Fin s × Fin b)) (t : State s b)
    (a : Fin s × Fin b) (h : (t a.1 a.2).isSome ∨ a ∈ ps) : (fill U ps t a.1 a.2).isSome := by
  induction ps generalizing t with
  | nil => simpa [fill] using h
  | cons p ps ih =>
    apply ih
    simp only [List.mem_cons] at h
    rcases h with h|rfl|h
    · left
      by_cases hi : a.1=p.1 <;> by_cases hj : a.2=p.2 <;> simp_all [choose,put] <;> split <;> simp_all
    · left
      cases h : t a.1 a.2 <;> simp [choose,put,h]
    · exact .inr h

def order (s b : ℕ) : List (Fin s × Fin b) := List.ofFn fun i => finProdFinEquiv.symm i
def filled (U : Finset (Difference s b)) : State s b := fill U (order s b) (fun _ _ => none)
def forms (U : Finset (Difference s b)) : Tuple s b := fun i j => (filled U i j).getD 0

theorem complete (U : Finset (Difference s b)) (i : Fin s) (j : Fin b) :
    filled U i j = some (forms U i j) := by
  have h := fill_known U (order s b) (fun _ _ => none) (i,j) (Or.inr (by
    simp only [order, List.mem_ofFn]
    exact ⟨finProdFinEquiv (i,j),finProdFinEquiv.symm_apply_apply _⟩))
  change (filled U i j).isSome at h
  cases he : filled U i j <;> simp_all [forms]

/-- Every coefficient in the completed assignment stores its form bit. -/
theorem filled_eq_some_forms (U : Finset (Difference s b)) :
    filled U = fun i j => some (forms U i j) := by
  funext i j
  exact complete U i j

theorem initial_score (z : Difference s b) : score (fun _ _ => none) z = 1 := by
  have hop (i : Fin s) : unresolved (fun _ => none) (z i).val := by
    by_contra! h
    apply (z i).property
    funext j
    have hc : ∀ v : Bit, v=0 ∨ v=1 := by decide
    exact (hc _).resolve_right (fun hj => h ⟨j,rfl,hj⟩)
  simp [score,factor,hop]

/-- Once the colouring is filled, the scaled score is its separation flag. -/
theorem final_score (U : Finset (Difference s b)) (z : Difference s b) :
    score (filled U) z = (by classical exact if separates (forms U) (values z) then 2^s else 0) := by
  classical
  have hf (i : Fin s) : factor (filled U i) (z i).val = if dot (forms U i) (z i).val=1 then 2 else 0 := by
    simp [factor,unresolved,parity,complete U]
  by_cases h : ∀ i, dot (forms U i) (z i).val=1
  · simp [score,hf,separates,values,h]
  · have hsep : ¬separates (forms U) (values z) := h
    rw [if_neg hsep]
    unfold score
    push Not at h
    obtain ⟨i,hi⟩ := h
    exact prod_eq_zero (mem_univ i) (by rw [hf,if_neg hi])

def hit (U : Finset (Difference s b)) := by classical exact U.filter (fun z => separates (forms U) (values z))
def remaining (U : Finset (Difference s b)) := U \ hit U

theorem greedy_hits (U : Finset (Difference s b)) : U.card ≤ 2^s * (hit U).card := by
  classical
  have h := fill_ge U (order s b) (fun _ _ => none)
  change total (fun _ _ => none) U ≤ total (filled U) U at h
  simpa [total,initial_score,final_score,hit,Finset.sum_ite,Finset.filter_not,mul_comm] using h

/-- Each row of a round that covers a pending difference has a pivot. -/
theorem pivot_of_pending (U : Finset (Difference s b)) (hU : U.Nonempty) (i : Fin s) :
    ∃ j, forms U i j = 1 := by
  classical
  have hhit : (hit U).Nonempty := by
    by_contra! h
    have hf := greedy_hits U
    rw [h,Finset.card_empty,mul_zero] at hf
    exact (Nat.not_le_of_gt (Finset.card_pos.mpr hU)) hf
  obtain ⟨z,hz⟩ := hhit
  have hd : dot (forms U i) ((z i).val) = 1 := (Finset.mem_filter.mp hz).2 i
  by_contra! h
  have hz (j : Fin b) : forms U i j = 0 := by
    have hc : ∀ v : Bit, v=0 ∨ v=1 := by decide
    exact (hc (forms U i j)).resolve_right (h j)
  simp [dot,hz] at hd

theorem fill_empty_resolves_zero (ps : List (Fin s × Fin b)) (t : State s b)
    (h : ∀ i j, (t i j).getD 0 = 0) : ∀ i j, (fill ∅ ps t i j).getD 0 = 0 := by
  induction ps generalizing t with
  | nil => exact h
  | cons p ps ih =>
    apply ih
    intro i j
    cases he : t p.1 p.2 with
    | some v => simpa [choose,he] using h i j
    | none =>
      by_cases hi : i=p.1 <;> by_cases hj : j=p.2 <;>
        simp [choose,he,total,put,hi,hj,h]

/-- With no pending tuples, all score comparisons tie and the new
colouring has no nonzero coefficient. -/
theorem forms_empty (i : Fin s) (j : Fin b) :
    forms (∅ : Finset (Difference s b)) i j = 0 :=
  fill_empty_resolves_zero (order s b) (fun _ _ => none) (fun _ _ => rfl) i j

def roundBudget (b s : ℕ) := 2^s*(s*b+1)

theorem hit_subset (U : Finset (Difference s b)) : hit U ⊆ U := by classical exact filter_subset ..
theorem partition_card (U : Finset (Difference s b)) : (remaining U).card + (hit U).card = U.card :=
  card_sdiff_add_card_eq_card (hit_subset U)

/-- `rounds U n` is the uncovered set after the first `n` greedy colourings. -/
def rounds (U : Finset (Difference s b)) : ℕ → Finset (Difference s b)
  | 0 => U
  | k + 1 => remaining (rounds U k)

theorem rounds_add (U : Finset (Difference s b)) (n k : ℕ) :
    rounds U (n + k) = rounds (rounds U n) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.add_succ, rounds, ih]; rfl

theorem rounds_subset (U : Finset (Difference s b)) (k : ℕ) : rounds U k ⊆ U := by
  induction k with
  | zero => exact fun _ h => h
  | succ k ih => exact (sdiff_subset (s := rounds U k)).trans ih

theorem later_subset (U : Finset (Difference s b)) {n k : ℕ} (hn : n ≤ k) :
    rounds U k ⊆ rounds U n := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [rounds_add]
  apply rounds_subset

/-- Across k rounds, every round removes at least `final_card / 2^s`.
The telescoping estimate uses integer arithmetic throughout. -/
theorem progress (U : Finset (Difference s b)) (k : ℕ) :
    k * (rounds U k).card + 2 ^ s * (rounds U k).card ≤ 2 ^ s * U.card := by
  induction k with
  | zero => simp [rounds]
  | succ k ih =>
    let v := rounds U k
    let w := remaining v
    have hs := partition_card v
    have hg := greedy_hits v
    have hle : w.card ≤ v.card := by change (remaining v).card ≤ v.card; omega
    have hm := Nat.mul_le_mul_left k hle
    have ht := congrArg (2 ^ s * ·) hs
    rw [Nat.mul_add] at ht
    change k * v.card + 2 ^ s * v.card ≤ 2 ^ s * U.card at ih
    change (k + 1) * w.card + 2 ^ s * w.card ≤ 2 ^ s * U.card
    rw [Nat.add_mul, one_mul]
    change 2 ^ s * w.card + 2 ^ s * (hit v).card = 2 ^ s * v.card at ht
    omega

/-- A block of `2^s` greedy colourings halves the number of uncovered difference tuples. -/
theorem halve (U : Finset (Difference s b)) : (rounds U (2 ^ s)).card ≤ U.card / 2 := by
  have hp := progress U (2 ^ s)
  rw [← Nat.mul_add] at hp
  have h := Nat.le_of_mul_le_mul_left hp (show 0 < 2 ^ s by positivity)
  omega

theorem blocks (U : Finset (Difference s b)) (n : ℕ) :
    (rounds U (2 ^ s * n)).card ≤ U.card / 2 ^ n := by
  induction n with
  | zero => simp [rounds]
  | succ n ih =>
    rw [Nat.mul_succ, rounds_add, pow_succ, ← Nat.div_div_eq_div_mul]
    exact (halve _).trans (Nat.div_le_div_right ih)

theorem assigned_iff {U : Finset (Difference s b)} (e : Difference s b) (k : ℕ) :
    e ∈ hit (rounds U k) ↔ e ∈ rounds U k ∧ e ∉ rounds U (k + 1) := by
  have hs := hit_subset (rounds U k)
  simp only [rounds, remaining, mem_sdiff, not_and, not_not]
  exact ⟨fun he => ⟨hs he, fun _ => he⟩, fun h => h.2 h.1⟩

theorem some_assignment (U : Finset (Difference s b)) (e : Difference s b) (he : e ∈ U) (k : ℕ)
    (hk : e ∉ rounds U k) : ∃ i < k, e ∈ hit (rounds U i) := by
  induction k with
  | zero => exact False.elim (hk he)
  | succ k ih =>
    by_cases h : e ∈ rounds U k
    · exact ⟨k, by omega,(assigned_iff ..).mpr ⟨h, hk⟩⟩
    · obtain ⟨i, hi, he⟩ := ih h
      exact ⟨i, by omega, he⟩


theorem difference_count (s b : ℕ) : Fintype.card (Difference s b) = (2^b-1)^s := by
  simp [Difference, Letter, Bits, Fintype.card_subtype_compl, ZMod.card]

theorem cover_complete (U : Finset (Difference s b)) : rounds U (roundBudget b s) = ∅ := by
  have hu := U.card_le_univ
  rw [difference_count] at hu
  have hle : (2^b-1)^s ≤ 2^(s*b) := by
    rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (Nat.sub_le _ _) _
  have hlt : U.card < 2^(s*b+1) :=
    (hu.trans hle).trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  have h := blocks U (s*b+1)
  rw [Nat.div_eq_of_lt hlt] at h
  exact card_eq_zero.mp (Nat.eq_zero_of_le_zero h)

def family (s b : ℕ) : Rounds (roundBudget b s) s b := fun i => forms (rounds univ i.val)

theorem family_firstHit (z : Difference s b) :
    ∃! j, firstHit (family s b) j (values z) := by
  classical
  apply firstHit_exists
  obtain ⟨i,hi,hh⟩ := some_assignment univ z (mem_univ _) (roundBudget b s) (by rw [cover_complete]; simp)
  exact ⟨⟨i,hi⟩,(mem_filter.mp hh).2⟩

theorem pending_iff (z : Difference s b) (k : ℕ) :
    z ∈ rounds univ k ↔ ∀ i < k, ¬separates (forms (rounds univ i)) (values z) := by
  classical
  induction k with
  | zero => simp [rounds]
  | succ k ih =>
    rw [rounds,remaining,mem_sdiff]
    change (_ ∧ ¬ z ∈ (rounds univ k).filter _) ↔ _
    rw [mem_filter]
    constructor
    · rintro ⟨hm,hn⟩ i hi hi'
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl
      · exact ih.mp hm i h hi'
      · exact hn ⟨hm,hi'⟩
    · intro h
      exact ⟨ih.mpr fun i hi => h i (by omega),fun hh => h k (by omega) hh.2⟩

theorem hit_iff_first (j : Fin (roundBudget b s)) (z : Difference s b) :
    z ∈ hit (rounds univ j.val) ↔ firstHit (family s b) j (values z) := by
  classical
  change z ∈ (rounds univ j.val).filter _ ↔ _
  rw [mem_filter,pending_iff]
  constructor
  · rintro ⟨he,hj⟩
    exact ⟨hj,fun i hi => he i.val hi⟩
  · rintro ⟨hj,he⟩
    exact ⟨fun i hi => he ⟨i,hi.trans j.isLt⟩ hi,hj⟩

/-- The concrete difference tuples removed by round j are exactly its taps' first hits. -/
def hitTuples (s b : ℕ) (j : Fin (roundBudget b s)) : Finset (Tuple s b) :=
  (hit (rounds univ j.val)).image values

theorem hitTuples_iff (j : Fin (roundBudget b s)) (x : Tuple s b) :
    x ∈ hitTuples s b j ↔ firstHit (family s b) j x := by
  classical
  constructor
  · rintro hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact (hit_iff_first j z).mp hz
  · intro hx
    have hnon (i : Fin s) : x i ≠ 0 := by
      intro h
      have he := hx.1 i
      simp [h,dot] at he
    let z : Difference s b := fun i => ⟨x i,hnon i⟩
    exact mem_image.mpr ⟨z,(hit_iff_first j z).mpr hx,rfl⟩

/-- The complete generated coset convolution, stated using the actual hit
tuples returned by the greedy update and arbitrary input data. -/
theorem generated_mix (j : Fin (roundBudget b s)) (p : Fin s → Fin b) (c : Bits (Fin s))
    (f : Bits (FreeBit p) → ℂ) (v : Bits (FreeBit p)) :
    let a := family s b j
    let r := representative p
    let mask := fun u : Bits (FreeBit p) => if pivotChart a p u+r ∈ hitTuples s b j then (1:ℂ) else 0
    walsh (fun t => walsh mask t / (2:ℂ)^(s*(b-1)) * walsh f t) v =
      ∑ u, (if cosetLabel a p c u + cosetLabel a p (c+1) v ∈ hitTuples s b j then (1:ℂ) else 0) * f u := by
  classical
  let a := family s b j
  let r := representative p
  let mask := fun u : Bits (FreeBit p) => if pivotChart a p u+r ∈ hitTuples s b j then (1:ℂ) else 0
  have he : mask = tap (family s b) j r (pivotChart a p) := by
    funext u
    by_cases h : firstHit (family s b) j (pivotChart a p u+r) <;> simp [mask,tap,hitTuples_iff,h]
  have hh := pivot_walsh (family s b) j p c f v
  change walsh (fun t => walsh mask t / (2:ℂ)^(s*(b-1)) * walsh f t) v = _
  rw [he]
  simpa only [cosetLabel, hitTuples_iff] using hh

/-- The total per-label incidence charges all odd-coordinate masks and all permitted rounds. -/
theorem incidence (L b : ℕ) :
    ∑ s ∈ (range (L+1)).filter Odd, L.choose s * roundBudget b s ≤ 3^L*(L*b+1) := by
  calc
    _ ≤ ∑ s ∈ range (L+1), L.choose s * roundBudget b s :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => Nat.zero_le _)
    _ ≤ ∑ s ∈ range (L+1), (2^s * L.choose s) * (L*b+1) := by
      apply sum_le_sum
      intro s hs
      have h := Nat.mul_le_mul_right b (Nat.le_of_lt_succ (mem_range.mp hs))
      unfold roundBudget
      calc _ = (2^s * L.choose s) * (s*b+1) := by ring
           _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by
      rw [← sum_mul]
      congr 1
      simpa using (add_pow (2:ℕ) 1 L).symm

end
end AdaptiveDFT.AdaptiveLinearCondition



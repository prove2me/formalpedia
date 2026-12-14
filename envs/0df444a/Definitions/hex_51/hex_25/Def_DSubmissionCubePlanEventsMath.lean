-- Prove2me | Definitions.hex_51.hex_25.Def_DSubmissionCubePlanEventsMath
-- name    : DSubmissionCubePlanEventsMath
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T14:48:19.331768+00:00
-- url     : https://prove2.me/theorems/512521ad-aa1b-5004-8135-41952ef9da95
-- title:
--   D module Submission.Cube.PlanEventsMath
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_32.hex_d6.Def_DSubmissionCubeScheduleProofs2
import Definitions.hex_d2.hex_f5.Def_DSubmissionCubeDesign3
import Definitions.hex_6f.hex_a5.Def_DSubmissionMultiscalePlanCanList
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Definitions.hex_b6.hex_cc.Def_DSubmissionCompilerLayout
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment

set_option autoImplicit false

/-! # The event-table planner, numeric normal forms

Pure part of the event-table planner (`notes/cube-2208-design.md`, §2, "Planner"). Every
object the RAM planner computes is a function of the cube dimension `m` and of words only:

* a vertex `Y` is its mask `Schedule.mask m Y < 2^m`; bit `j` of a mask is `bitN`, `|Y ∩ [0,n)|` is
  the popcount `pcN (mask Y) n` (`bitN_mask`, `pcN_mask`);
* the numeric key `Schedule.key` of the upward edge `(Y, i)` is `keyN m (mask Y) i`
  (`keyN_mask`);
* an edge candidate is a code `c < nCodes m = 2^m·m`, `c = mask Y · m + i` (`code`, a bijection
  onto `range (nCodes m)`); it is an upward edge iff `validN m c` (bit `i` of `Y` is clear);
* the rank of a candidate is the count of valid candidates with a smaller key (`rankN`), and
  the `e`-th edge of the sorted list is the unique valid candidate of rank `e` (`posN`,
  `posN_eq`): **selection by rank**, `O(N²)` comparisons, no sorting program;
* the *edge tapes* `upTape m`, `downTape m` hold `(mask src, mask dst, sym)` of every event of
  `upEdges m` and `downEdges m` in schedule order (`upTape_ok`, `downTape_ok`);
* the event table of an edge tape: the orientations at a vertex are words (`oN`: `2`
  outgoing, `1` incoming, `0` not incident), `lastN` is the orientation of the last incident
  event before position `n` (a forward loop), `nextN` that of the first incident event after
  `n` (a forward loop with a "found" state), and `flagN` packs the three flags of
  `Schedule.events` as `Design.flagCode` does. `evTape_eq`: the event tape of a correct edge
  tape of `es` is `Design.table es`.

Main results: `upTable_eq : evTape (upTape m) = Design.table (Schedule.upEdges m)` and
`downTable_eq : evTape (downTape m) = Design.table (Schedule.downEdges m)`.

`bitN_add_mul`, `sum_pow_lt`, `bitN_sum` and `mask_eq_sum` are copies of `wbit_add_mul`,
`sum_pow_lt`, `wbit_sum` and `maskCode_eq` of `Submission/Multiscale/PlanStageSpectraBits.lean`
(same proofs, for `Schedule.mask`). -/

namespace Cube.PlanEvents
open Finset OAI.PowerSaving OAI.PowerSaving.RAM

noncomputable section

/-! ## Bits of masks -/

/-- Bit `j` of `x`. -/
def bitN (x j : ℕ) : ℕ := x / 2 ^ j % 2

theorem bitN_le (x j : ℕ) : bitN x j ≤ 1 := by unfold bitN; omega

theorem bitN_add_mul (q a n j : ℕ) (hq : q < 2 ^ n) :
    bitN (q + 2 ^ n * a) j = if j < n then bitN q j else bitN a (j - n) := by
  unfold bitN
  split_ifs with hj
  · have h1 : 2 ^ n = 2 ^ j * 2 ^ (n - j) := by rw [← pow_add]; congr 1; omega
    rw [h1, mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j)]
    have h2 : 2 ^ (n - j) = 2 * 2 ^ (n - j - 1) := by rw [← pow_succ']; congr 1; omega
    rw [h2, mul_assoc, Nat.add_mul_mod_self_left]
  · have h1 : 2 ^ j = 2 ^ n * 2 ^ (j - n) := by rw [← pow_add]; congr 1; omega
    rw [h1, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos n),
      Nat.div_eq_of_lt hq, zero_add]

theorem sum_pow_lt (n : ℕ) (c : ℕ → ℕ) (hc : ∀ i, c i < 2) :
    ∑ i ∈ range n, c i * 2 ^ i < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, pow_succ]
    have := hc n
    have : c n * 2 ^ n ≤ 1 * 2 ^ n := Nat.mul_le_mul_right _ (by omega)
    omega

theorem bitN_sum (n j : ℕ) (c : ℕ → ℕ) (hc : ∀ i, c i < 2) (hj : j < n) :
    bitN (∑ i ∈ range n, c i * 2 ^ i) j = c j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sum_range_succ, mul_comm (c n), bitN_add_mul _ _ _ _ (sum_pow_lt n c hc)]
    split_ifs with h
    · exact ih h
    · have : j = n := by omega
      subst this
      simp only [Nat.sub_self, bitN, pow_zero, Nat.div_one]
      exact Nat.mod_eq_of_lt (hc j)

theorem mask_eq_sum {m : ℕ} (D : Finset (Fin m)) :
    Schedule.mask m D =
      ∑ i ∈ range m, (if h : i < m then (if (⟨i, h⟩ : Fin m) ∈ D then 1 else 0) else 0) * 2 ^ i := by
  unfold Schedule.mask
  rw [← Fin.sum_univ_eq_sum_range (fun i => (if h : i < m then (if (⟨i, h⟩ : Fin m) ∈ D then 1 else 0)
    else 0) * 2 ^ i), ← sum_filter_add_sum_filter_not univ (· ∈ D)]
  have h2 : ∑ x ∈ univ.filter (fun x : Fin m => x ∉ D),
      (if h : x.val < m then (if (⟨x.val, h⟩ : Fin m) ∈ D then 1 else 0) else 0) * 2 ^ x.val = 0 :=
    sum_eq_zero fun x hx => by
      simp only [mem_filter, mem_univ, true_and] at hx
      simp [x.isLt, hx]
  rw [h2, add_zero, filter_mem_eq_inter, univ_inter]
  refine sum_congr rfl fun x hx => ?_
  simp [x.isLt, hx]

theorem bitN_mask {m : ℕ} (D : Finset (Fin m)) (q : Fin m) :
    bitN (Schedule.mask m D) q.val = if q ∈ D then 1 else 0 := by
  rw [mask_eq_sum, bitN_sum _ _ _ (fun i => by split_ifs <;> omega) q.isLt]
  simp [q.isLt]

theorem mask_lt {m : ℕ} (D : Finset (Fin m)) : Schedule.mask m D < 2 ^ m := by
  rw [mask_eq_sum]; exact sum_pow_lt _ _ fun i => by split_ifs <;> omega

theorem mask_inj {m : ℕ} : Function.Injective (Schedule.mask m) := Cube.mask_injective

theorem mask_insert {m : ℕ} {Y : Finset (Fin m)} {i : Fin m} (h : i ∉ Y) :
    Schedule.mask m (insert i Y) = Schedule.mask m Y + 2 ^ i.val := by
  unfold Schedule.mask; rw [sum_insert h, add_comm]

/-! ## Popcounts and keys -/

/-- Popcount of the low `n` bits. -/
def pcN (y n : ℕ) : ℕ := ∑ j ∈ range n, bitN y j

theorem pcN_le (y n : ℕ) : pcN y n ≤ n := by
  unfold pcN
  calc ∑ j ∈ range n, bitN y j ≤ ∑ _j ∈ range n, 1 := sum_le_sum fun j _ => bitN_le y j
    _ = n := by simp

theorem pcN_mask {m : ℕ} (Y : Finset (Fin m)) {n : ℕ} (hn : n ≤ m) :
    pcN (Schedule.mask m Y) n = (Y.filter fun q => q.val < n).card := by
  unfold pcN
  have e1 : ∑ j ∈ range n, bitN (Schedule.mask m Y) j =
      ∑ j ∈ range m, if j < n then bitN (Schedule.mask m Y) j else 0 := by
    rw [← sum_filter]
    congr 1
    ext j; simp only [mem_range, mem_filter]; omega
  rw [e1, ← Fin.sum_univ_eq_sum_range (fun j => if j < n then bitN (Schedule.mask m Y) j else 0)]
  have e2 : (Y.filter fun q => q.val < n) = univ.filter fun q => q ∈ Y ∧ q.val < n := by
    ext q; simp
  rw [e2, card_filter]
  refine sum_congr rfl fun q _ => ?_
  rw [bitN_mask]
  by_cases h1 : q ∈ Y <;> by_cases h2 : q.val < n <;> simp [h1, h2]

/-- The numeric key of the upward edge `(y, i)` (`Schedule.key` on masks). -/
def keyN (m y i : ℕ) : ℕ :=
  (((2 * pcN y i + 2 * m - i - pcN y m) * 2 + i % 2) * m + i) * 2 ^ m + y

theorem keyN_mask {m : ℕ} (Y : Finset (Fin m)) (i : Fin m) :
    keyN m (Schedule.mask m Y) i.val = Schedule.key m Y i := by
  unfold keyN Schedule.key
  rw [pcN_mask Y i.isLt.le, pcN_mask Y le_rfl]
  have hb : (Y.filter fun q => q.val < i.val).card = Schedule.below m Y i := by
    unfold Schedule.below
    congr 1
  have hc : (Y.filter fun q => q.val < m).card = Y.card := by
    rw [filter_true_of_mem fun q _ => q.isLt]
  rw [hb, hc]
  have h1 : Schedule.below m Y i ≤ Y.card := card_filter_le _ _
  have h2 : Y.card ≤ m := by simpa using card_le_univ Y
  have h3 := i.isLt
  have ht : (Schedule.height m Y i + 2 * (m : ℤ)).toNat =
      2 * Schedule.below m Y i + 2 * m - i.val - Y.card := by
    unfold Schedule.height
    rw [show 2 * (Schedule.below m Y i : ℤ) - (i.val : ℤ) - (Y.card : ℤ) + 2 * (m : ℤ) =
      ((2 * Schedule.below m Y i + 2 * m - i.val - Y.card : ℕ) : ℤ) by omega, Int.toNat_natCast]
  rw [ht]

/-! ## Edge candidates -/

/-- Number of edge candidates `(y, i)`, `y < 2^m`, `i < m`. -/
def nCodes (m : ℕ) : ℕ := 2 ^ m * m

/-- The code of a pair `(Y, i)`. -/
def code {m : ℕ} (p : Finset (Fin m) × Fin m) : ℕ := Schedule.mask m p.1 * m + p.2.val

theorem code_div {m : ℕ} (p : Finset (Fin m) × Fin m) : code p / m = Schedule.mask m p.1 :=
  DigitArith.div_join p.2.isLt

theorem code_mod {m : ℕ} (p : Finset (Fin m) × Fin m) : code p % m = p.2.val :=
  DigitArith.mod_join p.2.isLt

theorem code_lt {m : ℕ} (p : Finset (Fin m) × Fin m) : code p < nCodes m :=
  DigitArith.lt_join (mask_lt p.1) p.2.isLt

theorem code_injective {m : ℕ} : Function.Injective (code (m := m)) := by
  intro p q h
  have h1 : Schedule.mask m p.1 = Schedule.mask m q.1 := by rw [← code_div p, ← code_div q, h]
  have h2 : p.2.val = q.2.val := by rw [← code_mod p, ← code_mod q, h]
  exact Prod.ext (mask_inj h1) (Fin.ext h2)

theorem image_code {m : ℕ} :
    (univ : Finset (Finset (Fin m) × Fin m)).image code = range (nCodes m) := by
  apply eq_of_subset_of_card_le
  · intro c hc
    obtain ⟨p, _, rfl⟩ := mem_image.1 hc
    exact mem_range.2 (code_lt p)
  · rw [card_image_of_injective _ code_injective, card_range, card_univ, Fintype.card_prod,
      Fintype.card_finset, Fintype.card_fin]
    rfl

theorem code_surj {m c : ℕ} (hc : c < nCodes m) : ∃ p : Finset (Fin m) × Fin m, code p = c := by
  have : c ∈ (univ : Finset (Finset (Fin m) × Fin m)).image code := by
    rw [image_code]; exact mem_range.2 hc
  obtain ⟨p, _, hp⟩ := mem_image.1 this
  exact ⟨p, hp⟩

/-- The candidate `c` is an upward edge: bit `c % m` of `c / m` is clear. -/
def validN (m c : ℕ) : Bool := decide (bitN (c / m) (c % m) = 0)

/-- The key of a candidate. -/
def keyC (m c : ℕ) : ℕ := keyN m (c / m) (c % m)

theorem validN_code {m : ℕ} (p : Finset (Fin m) × Fin m) : validN m (code p) = decide (p.2 ∉ p.1) := by
  unfold validN
  rw [code_div, code_mod, bitN_mask]
  by_cases h : p.2 ∈ p.1 <;> simp [h]

theorem keyC_code {m : ℕ} (p : Finset (Fin m) × Fin m) : keyC m (code p) = Schedule.key m p.1 p.2 := by
  unfold keyC; rw [code_div, code_mod, keyN_mask]

/-! ## Counting over candidates -/

theorem countP_range_eq_sum (N : ℕ) (P : ℕ → Bool) :
    (List.range N).countP P = ∑ c ∈ range N, if P c then 1 else 0 := by
  induction N with
  | zero => simp
  | succ N ih => rw [Multiscale.PlanCanList.countP_range_succ, ih, sum_range_succ]

theorem countP_codes {m : ℕ} (P : ℕ → Bool) :
    (List.range (nCodes m)).countP P =
      ∑ p : Finset (Fin m) × Fin m, if P (code p) then 1 else 0 := by
  rw [countP_range_eq_sum, ← image_code, sum_image fun p _ q _ h => code_injective h]

theorem sum_map_ite {α : Type*} (L : List α) (P : α → Bool) :
    (L.map fun x => if P x then 1 else 0).sum = L.countP P := by
  induction L with
  | nil => rfl
  | cons x L ih => rw [List.map_cons, List.sum_cons, ih, List.countP_cons, add_comm]

/-- In a list strictly sorted by `f`, exactly `e` entries have a smaller `f` than entry `e`. -/
theorem countP_lt_getElem {α : Type*} (f : α → ℕ) (L : List α)
    (h : L.Pairwise fun a b => f a < f b) (e : ℕ) (he : e < L.length) :
    L.countP (fun q => decide (f q < f L[e])) = e := by
  induction L generalizing e with
  | nil => simp at he
  | cons a L ih =>
    rw [List.pairwise_cons] at h
    rw [List.countP_cons]
    cases e with
    | zero =>
      simp only [List.getElem_cons_zero, lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte,
        add_zero]
      rw [List.countP_eq_zero]
      intro x hx
      have := h.1 x hx
      simp only [decide_eq_true_eq, not_lt]
      omega
    | succ e =>
      simp only [List.getElem_cons_succ]
      have hx : e < L.length := by simp at he; omega
      have hlt := h.1 _ (List.getElem_mem hx)
      rw [ih h.2 e (by simp at he; omega)]
      simp [hlt]

/-! ## The sorted pair list -/

/-- The upward edges as pairs, sorted by key (`Schedule.upEdges` before the edge map). -/
def sorted (m : ℕ) : List (Finset (Fin m) × Fin m) := ScheduleProofs.keySorted m

theorem sorted_pairwise (m : ℕ) :
    (sorted m).Pairwise fun p q => Schedule.key m p.1 p.2 < Schedule.key m q.1 q.2 := by
  have := (upPairList_pairwise (m := m))
  rw [sorted, ScheduleProofs.keySorted_eq]
  exact this.imp fun {p q} h => ScheduleProofs.key_lt_of_upKey_lt ((UpPair.lt_iff p q).1 h)

theorem sorted_nodup (m : ℕ) : (sorted m).Nodup :=
  (sorted_pairwise m).imp fun {p q} h e => by subst e; exact lt_irrefl _ h

theorem mem_sorted {m : ℕ} {p : Finset (Fin m) × Fin m} : p ∈ sorted m ↔ p.2 ∉ p.1 :=
  by rw [sorted]; exact ScheduleProofs.mem_keySorted

theorem sorted_toFinset (m : ℕ) :
    (sorted m).toFinset = univ.filter fun p : Finset (Fin m) × Fin m => p.2 ∉ p.1 := by
  ext p; simp [mem_sorted]

/-- Rank of a candidate: the valid candidates with a smaller key. -/
def rankN (m c : ℕ) : ℕ :=
  (List.range (nCodes m)).countP fun c' => validN m c' && decide (keyC m c' < keyC m c)

/-- The number of upward edges. -/
def nEdges (m : ℕ) : ℕ := (List.range (nCodes m)).countP (validN m)

theorem sum_valid {m : ℕ} (g : Finset (Fin m) × Fin m → ℕ) :
    ∑ p : Finset (Fin m) × Fin m, (if p.2 ∉ p.1 then g p else 0) = ((sorted m).map g).sum := by
  rw [← sum_filter, ← sorted_toFinset, List.sum_toFinset _ (sorted_nodup m)]

theorem nEdges_eq (m : ℕ) : nEdges m = (sorted m).length := by
  unfold nEdges
  rw [countP_codes]
  simp only [validN_code, decide_eq_true_eq]
  rw [sum_valid (fun _ => 1)]
  simp

theorem rankN_sorted {m e : ℕ} (he : e < (sorted m).length) :
    rankN m (code (sorted m)[e]) = e := by
  unfold rankN
  rw [countP_codes]
  simp only [validN_code, keyC_code, Bool.and_eq_true, decide_eq_true_eq]
  have : ∀ p : Finset (Fin m) × Fin m,
      (if p.2 ∉ p.1 ∧ Schedule.key m p.1 p.2 < Schedule.key m (sorted m)[e].1 (sorted m)[e].2
        then 1 else 0) =
      if p.2 ∉ p.1 then (if decide (Schedule.key m p.1 p.2 <
        Schedule.key m (sorted m)[e].1 (sorted m)[e].2) then 1 else 0) else 0 := fun p => by
    by_cases h1 : p.2 ∈ p.1 <;> simp [h1]
  rw [sum_congr rfl fun p _ => this p, sum_valid, sum_map_ite]
  exact countP_lt_getElem (fun p : Finset (Fin m) × Fin m => Schedule.key m p.1 p.2) (sorted m)
    (sorted_pairwise m) e he

/-- The candidate at position `e` of the sorted order (selection by rank). -/
def posN (m e : ℕ) : ℕ :=
  ((List.range (nCodes m)).find? fun c => validN m c && decide (rankN m c = e)).getD (nCodes m)

theorem find?_unique {l : List ℕ} {P : ℕ → Bool} {c0 : ℕ} (hc : c0 ∈ l) (hP : P c0 = true)
    (hu : ∀ c ∈ l, P c = true → c = c0) : l.find? P = some c0 := by
  cases h : l.find? P with
  | none => exact absurd hP (List.find?_eq_none.1 h c0 hc)
  | some x => rw [hu x (List.mem_of_find?_eq_some h) (List.find?_some h)]

theorem posN_eq {m e : ℕ} (he : e < (sorted m).length) : posN m e = code (sorted m)[e] := by
  unfold posN
  rw [find?_unique (c0 := code (sorted m)[e])]
  · rfl
  · exact List.mem_range.2 (code_lt _)
  · simp only [Bool.and_eq_true, decide_eq_true_eq, validN_code, rankN_sorted he, and_true]
    exact mem_sorted.1 (List.getElem_mem he)
  · intro c hc hP
    obtain ⟨p, rfl⟩ := code_surj (List.mem_range.1 hc)
    simp only [Bool.and_eq_true, decide_eq_true_eq, validN_code] at hP
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (mem_sorted.2 hP.1)
    rw [rankN_sorted hj] at hP
    obtain ⟨-, rfl⟩ := hP; rfl

/-! ## Edge tapes -/

/-- A correct edge tape of `es`: `(mask src, mask dst, sym)` of every edge, in order. -/
def EdgeTape {m : ℕ} (es : List (Algebra.Edge (Fin m))) (D : Tape (ℕ × ℕ × ℕ)) : Prop :=
  D.len = es.length ∧ ∀ n (h : n < es.length),
    D.look n (0, 0, 0) = (Schedule.mask m es[n].src, Schedule.mask m es[n].dst, es[n].sym.val)

/-- The ascending edge tape: entry `e` is the edge of rank `e`. -/
def upTape (m : ℕ) : Tape (ℕ × ℕ × ℕ) :=
  Tape.tab (nEdges m) fun e => (posN m e / m, posN m e / m + 2 ^ (posN m e % m), posN m e % m)

/-- The descending edge tape: the ascending one reversed, every edge flipped. -/
def downTape (m : ℕ) : Tape (ℕ × ℕ × ℕ) :=
  Tape.tab (nEdges m) fun n =>
    (((upTape m).look (nEdges m - 1 - n) (0, 0, 0)).2.1,
      ((upTape m).look (nEdges m - 1 - n) (0, 0, 0)).1,
      ((upTape m).look (nEdges m - 1 - n) (0, 0, 0)).2.2)

theorem upEdges_length' (m : ℕ) : (Schedule.upEdges m).length = (sorted m).length := by
  rw [ScheduleProofs.upEdges_eq, List.length_map, sorted]

theorem upEdges_getElem {m n : ℕ} (h : n < (Schedule.upEdges m).length) :
    (Schedule.upEdges m)[n] = ⟨((sorted m)[n]'(by rwa [upEdges_length'] at h)).1,
      ((sorted m)[n]'(by rwa [upEdges_length'] at h)).2, true⟩ := by
  simp [ScheduleProofs.upEdges_eq, sorted]

theorem upTape_look {m n : ℕ} (h : n < (sorted m).length) :
    (upTape m).look n (0, 0, 0) =
      (Schedule.mask m (sorted m)[n].1, Schedule.mask m (sorted m)[n].1 + 2 ^ (sorted m)[n].2.val,
        (sorted m)[n].2.val) := by
  unfold upTape
  rw [Tape.look_tab, if_pos (by rw [nEdges_eq]; exact h), posN_eq h, code_div, code_mod]

theorem upTape_ok (m : ℕ) : EdgeTape (Schedule.upEdges m) (upTape m) := by
  refine ⟨by rw [upEdges_length', upTape, Tape.len_tab, nEdges_eq], fun n h => ?_⟩
  have h' : n < (sorted m).length := by rwa [upEdges_length'] at h
  rw [upTape_look h', upEdges_getElem h]
  have hv : (sorted m)[n].2 ∉ (sorted m)[n].1 := mem_sorted.1 (List.getElem_mem h')
  simp [Algebra.Edge.dst, mask_insert hv]

theorem downTape_ok (m : ℕ) : EdgeTape (Schedule.downEdges m) (downTape m) := by
  have hl : (Schedule.downEdges m).length = (sorted m).length := by
    rw [Schedule.downEdges, List.length_map, List.length_reverse, upEdges_length']
  refine ⟨by rw [hl, downTape, Tape.len_tab, nEdges_eq], fun n h => ?_⟩
  have h' : n < (sorted m).length := by rwa [hl] at h
  have hr : (sorted m).length - 1 - n < (sorted m).length := by omega
  unfold downTape
  rw [Tape.look_tab, if_pos (by rw [nEdges_eq]; exact h'), nEdges_eq, upTape_look hr]
  have hv : (sorted m)[(sorted m).length - 1 - n].2 ∉ (sorted m)[(sorted m).length - 1 - n].1 :=
    mem_sorted.1 (List.getElem_mem hr)
  have hd : (Schedule.downEdges m)[n] =
      ⟨insert (sorted m)[(sorted m).length - 1 - n].2 (sorted m)[(sorted m).length - 1 - n].1,
        (sorted m)[(sorted m).length - 1 - n].2, false⟩ := by
    simp only [Schedule.downEdges, List.getElem_map, List.getElem_reverse, Schedule.Edge.flip]
    rw [upEdges_getElem (by rw [upEdges_length']; omega)]
    simp only [upEdges_length', Algebra.Edge.dst, if_true, Bool.not_true]
  rw [hd]
  simp [Algebra.Edge.dst, mask_insert hv, erase_insert hv]

/-! ## The event table of an edge tape -/

/-- Orientation of entry `j` at vertex `s`: `2` outgoing, `1` incoming, `0` not incident. -/
def oN (D : Tape (ℕ × ℕ × ℕ)) (j s : ℕ) : ℕ :=
  if (D.look j (0, 0, 0)).1 = s then 2 else if (D.look j (0, 0, 0)).2.1 = s then 1 else 0

/-- Orientation of the last event at `s` among the first `j` entries. -/
def lastN (D : Tape (ℕ × ℕ × ℕ)) (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => if oN D j s = 0 then lastN D s j else oN D j s

/-- Orientation of the first event at `s` among the entries `n < j' < j`. -/
def nextN (D : Tape (ℕ × ℕ × ℕ)) (n s : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => if nextN D n s j = 0 then (if n < j then oN D j s else 0) else nextN D n s j

/-- The flag word of entry `n` (bit 0 `srcStart`, bit 1 `dstStart`, bit 2 `dstEnd`). -/
def flagN (D : Tape (ℕ × ℕ × ℕ)) (n : ℕ) : ℕ :=
  (if lastN D (D.look n (0, 0, 0)).1 n = 2 then 0 else 1) +
    (if lastN D (D.look n (0, 0, 0)).2.1 n = 1 then 0 else 2) +
    (if nextN D n (D.look n (0, 0, 0)).2.1 D.len = 1 then 0 else 4)

/-- The encoded event table computed from an edge tape. -/
def evTape (D : Tape (ℕ × ℕ × ℕ)) : Tape Design.Ev.T :=
  Tape.tab D.len fun n =>
    (((D.look n (0, 0, 0)).1, (D.look n (0, 0, 0)).2.1), ((D.look n (0, 0, 0)).2.2, flagN D n))

/-- Word code of an orientation. -/
def oc : Option Bool → ℕ
  | none => 0
  | some false => 1
  | some true => 2

theorem oc_eq_zero {o : Option Bool} : oc o = 0 ↔ o = none := by
  cases o with
  | none => simp [oc]
  | some b => cases b <;> simp [oc]

section Events
variable {m : ℕ} {es : List (Algebra.Edge (Fin m))} {D : Tape (ℕ × ℕ × ℕ)}

theorem oN_eq (h : EdgeTape es D) {j : ℕ} (hj : j < es.length) (S : Finset (Fin m)) :
    oN D j (Schedule.mask m S) = oc (Schedule.orient S es[j]) := by
  unfold oN Schedule.orient
  rw [h.2 j hj]
  simp only
  by_cases h1 : es[j].src = S
  · simp [h1, oc]
  · have h1' : Schedule.mask m es[j].src ≠ Schedule.mask m S := fun e => h1 (mask_inj e)
    by_cases h2 : es[j].dst = S
    · simp [h1, h1', h2, oc]
    · have h2' : Schedule.mask m es[j].dst ≠ Schedule.mask m S := fun e => h2 (mask_inj e)
      simp [h1, h1', h2, h2', oc]

theorem lastN_eq (h : EdgeTape es D) (S : Finset (Fin m)) :
    ∀ n ≤ es.length, lastN D (Schedule.mask m S) n = oc (Schedule.lastOrient es n S) := by
  intro n hn
  induction n with
  | zero => simp [lastN, Schedule.lastOrient, oc]
  | succ n ih =>
    have hn' : n < es.length := by omega
    unfold Schedule.lastOrient
    rw [List.take_add_one, List.getElem?_eq_getElem hn', Option.toList_some, List.filterMap_append,
      List.getLast?_append]
    unfold lastN
    rw [oN_eq h hn', ih (by omega)]
    unfold Schedule.lastOrient
    cases ho : Schedule.orient S es[n] with
    | none => simp [ho, oc]
    | some b => simp [ho, oc_eq_zero]

theorem nextN_aux (h : EdgeTape es D) (n : ℕ) (S : Finset (Fin m)) :
    ∀ j ≤ es.length, nextN D n (Schedule.mask m S) j =
      oc ((((es.take j).drop (n + 1)).filterMap (Schedule.orient S)).head?) := by
  intro j hj
  induction j with
  | zero => simp [nextN, oc]
  | succ j ih =>
    have hj' : j < es.length := by omega
    have hlen : (es.take j).length = j := by simp; omega
    rw [List.take_add_one, List.getElem?_eq_getElem hj', Option.toList_some]
    unfold nextN
    rw [ih (by omega)]
    by_cases hnj : n < j
    · rw [List.drop_append_of_le_length (by omega), List.filterMap_append, List.head?_append,
        if_pos hnj, oN_eq h hj']
      cases hh : (((es.take j).drop (n + 1)).filterMap (Schedule.orient S)).head? with
      | none => simp [oc]
      | some b =>
        have : oc (some b) ≠ 0 := by cases b <;> simp [oc]
        simp [this]
    · have e1 : (es.take j).drop (n + 1) = [] := List.drop_eq_nil_of_le (by omega)
      have e2 : (es.take j ++ [es[j]]).drop (n + 1) = [] := List.drop_eq_nil_of_le (by simp; omega)
      rw [e1, e2, if_neg hnj]
      simp [oc]

theorem nextN_eq (h : EdgeTape es D) (n : ℕ) (S : Finset (Fin m)) :
    nextN D n (Schedule.mask m S) D.len = oc (Schedule.nextOrient es n S) := by
  rw [h.1, nextN_aux h n S _ le_rfl, List.take_length]; rfl

theorem flag1 (o : Option Bool) :
    (if oc o = 2 then 0 else 1) = if decide (o ≠ some true) = true then 1 else 0 := by
  rcases o with _ | _ | _ <;> rfl

theorem flag2 (o : Option Bool) (c : ℕ) :
    (if oc o = 1 then 0 else c) = if decide (o ≠ some false) = true then c else 0 := by
  rcases o with _ | _ | _ <;> rfl

theorem flagN_eq (h : EdgeTape es D) {n : ℕ} (hn : n < es.length)
    (hn' : n < (Schedule.events es).length) :
    flagN D n = Design.flagCode (Schedule.events es)[n] := by
  have he : (Schedule.events es)[n] = ⟨es[n],
      decide (Schedule.lastOrient es n es[n].src ≠ some true),
      decide (Schedule.lastOrient es n es[n].dst ≠ some false),
      decide (Schedule.nextOrient es n es[n].dst ≠ some false)⟩ := by
    simp [Schedule.events]
  rw [he]
  unfold flagN Design.flagCode
  rw [h.2 n hn]
  dsimp only
  rw [lastN_eq h _ n hn.le, lastN_eq h _ n hn.le, nextN_eq h, flag1, flag2, flag2]

/-- **The event tape of a correct edge tape is the event table.** -/
theorem evTape_eq (h : EdgeTape es D) : evTape D = Design.table es := by
  have hl : (Design.table es).len = es.length := by
    simp [Design.table, Schedule.events]
  refine Tape.ext_look (by rw [hl, evTape, Tape.len_tab, h.1]) Design.Ev.blank fun n hn => ?_
  rw [evTape, Tape.len_tab, h.1] at hn
  have hn' : n < (Schedule.events es).length := by simpa [Schedule.events] using hn
  rw [evTape, Tape.look_tab, if_pos (by rw [h.1]; exact hn), flagN_eq h hn hn']
  unfold Design.table
  rw [Tape.look_tab, if_pos (by simpa using hn')]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hn',
    Option.map_some, Option.getD_some]
  rw [h.2 n hn]
  simp [Design.encode, Schedule.events]

end Events

/-! ## The two tables -/

theorem upTable_eq (m : ℕ) : evTape (upTape m) = Design.table (Schedule.upEdges m) :=
  evTape_eq (upTape_ok m)

theorem downTable_eq (m : ℕ) : evTape (downTape m) = Design.table (Schedule.downEdges m) :=
  evTape_eq (downTape_ok m)

end

end Cube.PlanEvents



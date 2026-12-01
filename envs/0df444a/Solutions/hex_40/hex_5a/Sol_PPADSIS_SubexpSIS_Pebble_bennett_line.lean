-- Prove2me | solution 1 for PPADSIS.SubexpSIS.Pebble.bennett_line
-- status  : ACCEPTED   (prove)
-- author  : @arka
-- created : 2026-11-30T22:37:31.661759+00:00
-- url     : https://prove2.me/submissions/96489154-89fc-4b88-bf1b-79910dce1903

import Mathlib
import Definitions.hex_26.hex_7d.Def_PPADSIS_SubexpSIS_Pebbling

namespace PPADSIS.SubexpSIS.Pebble

/-! ### Toggle runs -/

/-- The net effect of a run. -/
def eff (l : List ℕ) : Finset ℕ := app l ∅

theorem app_nil (s : Finset ℕ) : app [] s = s := rfl
theorem app_cons (j : ℕ) (l : List ℕ) (s : Finset ℕ) : app (j :: l) s = app l (tog s j) := rfl
theorem app_append (l1 l2 : List ℕ) (s : Finset ℕ) : app (l1 ++ l2) s = app l2 (app l1 s) := by
  simp [app, List.foldl_append]

theorem empty_symmDiff (t : Finset ℕ) : symmDiff (∅ : Finset ℕ) t = t := by
  ext; simp [Finset.mem_symmDiff]
theorem symmDiff_empty (t : Finset ℕ) : symmDiff t (∅ : Finset ℕ) = t := by
  ext; simp [Finset.mem_symmDiff]
theorem tog_tog (s : Finset ℕ) (j : ℕ) : tog (tog s j) j = s := by
  simp [tog, symmDiff_assoc, symmDiff_self, symmDiff_empty]

theorem app_eq (l : List ℕ) (s : Finset ℕ) : app l s = symmDiff s (eff l) := by
  induction l generalizing s with
  | nil => rw [app_nil, eff, app_nil, symmDiff_empty]
  | cons j l ih =>
    have he : eff (j :: l) = symmDiff (tog ∅ j) (eff l) := by rw [eff, app_cons, ih]
    rw [app_cons, ih, he, tog, tog, empty_symmDiff, symmDiff_assoc]

theorem eff_append (l1 l2 : List ℕ) : eff (l1 ++ l2) = symmDiff (eff l1) (eff l2) := by
  rw [eff, app_append, app_eq]; rfl

theorem eff_cons (j : ℕ) (l : List ℕ) : eff (j :: l) = symmDiff {j} (eff l) := by
  rw [eff, app_cons, app_eq]; simp [tog]

theorem eff_single (j : ℕ) : eff [j] = {j} := by
  rw [eff_cons, eff, app_nil, symmDiff_empty]

theorem eff_reverse (l : List ℕ) : eff l.reverse = eff l := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.reverse_cons, eff_append, ih, eff_single, eff_cons, symmDiff_comm]

theorem app_reverse_app (l : List ℕ) (s : Finset ℕ) : app l.reverse (app l s) = s := by
  rw [app_eq, app_eq, eff_reverse, symmDiff_assoc, symmDiff_self]
  exact symmDiff_empty s

theorem symmDiff_singleton_of_not_mem {s : Finset ℕ} {x : ℕ} (h : x ∉ s) :
    symmDiff s {x} = insert x s := by
  ext i; by_cases hi : i = x <;> simp [Finset.mem_symmDiff, hi, h]

theorem mem_app {l : List ℕ} {s : Finset ℕ} {i : ℕ} (h : i ∈ app l s) : i ∈ s ∨ i ∈ l := by
  induction l generalizing s with
  | nil => exact Or.inl h
  | cons j l ih =>
    rcases ih h with h' | h'
    · simp only [tog, Finset.mem_symmDiff, Finset.mem_singleton] at h'
      by_cases hij : i = j
      · exact Or.inr (by simp [hij])
      · exact Or.inl (by tauto)
    · exact Or.inr (List.mem_cons_of_mem _ h')

/-! ### Legality and pebble counts along a run -/

/-- Every toggled `j` has `j ≥ 1` and `j - 1` pebbled at that time. -/
def Legal : List ℕ → Finset ℕ → Prop
  | [], _ => True
  | j :: l, s => 1 ≤ j ∧ j - 1 ∈ s ∧ Legal l (tog s j)

/-- Every visited configuration has at most `c` pebbles. -/
def Bnd : List ℕ → Finset ℕ → ℕ → Prop
  | [], s, c => s.card ≤ c
  | j :: l, s, c => s.card ≤ c ∧ Bnd l (tog s j) c

theorem legal_append (l1 l2 : List ℕ) (s : Finset ℕ) :
    Legal (l1 ++ l2) s ↔ Legal l1 s ∧ Legal l2 (app l1 s) := by
  induction l1 generalizing s with
  | nil => simp [Legal, app]
  | cons j l ih => simp only [List.cons_append, Legal, ih, app_cons, and_assoc]

theorem bnd_first {l : List ℕ} {s : Finset ℕ} {c : ℕ} (h : Bnd l s c) : s.card ≤ c := by
  cases l with
  | nil => exact h
  | cons j l => exact h.1

theorem bnd_append (l1 l2 : List ℕ) (s : Finset ℕ) (c : ℕ) :
    Bnd (l1 ++ l2) s c ↔ Bnd l1 s c ∧ Bnd l2 (app l1 s) c := by
  induction l1 generalizing s with
  | nil =>
    simp only [List.nil_append, app_nil]
    exact ⟨fun h => ⟨bnd_first h, h⟩, fun h => h.2⟩
  | cons j l ih => simp only [List.cons_append, Bnd, ih, app_cons, and_assoc]

theorem legal_reverse (l : List ℕ) (s : Finset ℕ) (h : Legal l s) : Legal l.reverse (app l s) := by
  induction l generalizing s with
  | nil => trivial
  | cons j l ih =>
    obtain ⟨h1, h2, h3⟩ := h
    rw [List.reverse_cons, legal_append, app_cons]
    refine ⟨ih _ h3, ?_⟩
    rw [app_reverse_app]
    refine ⟨h1, ?_, trivial⟩
    simp only [tog, Finset.mem_symmDiff, Finset.mem_singleton]; left; exact ⟨h2, by omega⟩

theorem bnd_last (l : List ℕ) (s : Finset ℕ) (c : ℕ) (h : Bnd l s c) : (app l s).card ≤ c := by
  induction l generalizing s with
  | nil => exact h
  | cons j l ih => exact ih _ h.2

theorem bnd_reverse (l : List ℕ) (s : Finset ℕ) (c : ℕ) (h : Bnd l s c) :
    Bnd l.reverse (app l s) c := by
  induction l generalizing s with
  | nil => exact h
  | cons j l ih =>
    rw [List.reverse_cons, bnd_append, app_cons]
    refine ⟨ih _ h.2, ?_⟩
    rw [app_reverse_app]
    exact ⟨bnd_first h.2, by show (tog (tog s j) j).card ≤ c; rw [tog_tog]; exact h.1⟩

theorem bnd_mono {l : List ℕ} {s : Finset ℕ} {c c' : ℕ} (hc : c ≤ c') (h : Bnd l s c) : Bnd l s c' := by
  induction l generalizing s with
  | nil => exact h.trans hc
  | cons j l ih => exact ⟨h.1.trans hc, ih h.2⟩

theorem tog_symmDiff (t : Finset ℕ) (j x : ℕ) :
    tog (symmDiff t {x}) j = symmDiff (tog t j) {x} := by
  simp only [tog, symmDiff_assoc, symmDiff_comm ({x} : Finset ℕ)]

theorem legal_symmDiff {l : List ℕ} {t : Finset ℕ} {x : ℕ} (hx : ∀ j ∈ l, j - 1 ≠ x)
    (h : Legal l t) : Legal l (symmDiff t {x}) := by
  induction l generalizing t with
  | nil => trivial
  | cons j l ih =>
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨h1, ?_, ?_⟩
    · simp only [Finset.mem_symmDiff, Finset.mem_singleton]; left
      exact ⟨h2, hx j (by simp)⟩
    · rw [tog_symmDiff]; exact ih (fun k hk => hx k (List.mem_cons_of_mem _ hk)) h3

theorem card_symmDiff_singleton_le (t : Finset ℕ) (x : ℕ) : (symmDiff t {x}).card ≤ t.card + 1 := by
  by_cases hx : x ∈ t
  · have : symmDiff t {x} = t.erase x := by
      ext i; by_cases hi : i = x <;> simp [Finset.mem_symmDiff, hi, hx]
    rw [this]; have := Finset.card_erase_le (s := t) (a := x); omega
  · rw [symmDiff_singleton_of_not_mem hx, Finset.card_insert_of_notMem hx]

theorem bnd_symmDiff {l : List ℕ} {t : Finset ℕ} {x c : ℕ} (h : Bnd l t c) :
    Bnd l (symmDiff t {x}) (c + 1) := by
  induction l generalizing t with
  | nil => exact (card_symmDiff_singleton_le t x).trans (by have := h; simp [Bnd] at this; omega)
  | cons j l ih =>
    refine ⟨(card_symmDiff_singleton_le t x).trans (by have := h.1; omega), ?_⟩
    rw [tog_symmDiff]; exact ih h.2

/-! ### Bennett's recursive pebbling -/

theorem eff_up (a d : ℕ) : eff (up a d) = {a + 2 ^ d} := by
  induction d generalizing a with
  | zero => simp [up, eff, app, tog]
  | succ d ih =>
    rw [up, eff_append, eff_append, eff_reverse, ih, ih, pow_succ]
    ext i; by_cases h1 : i = a + 2 ^ d <;> simp [Finset.mem_symmDiff, h1]; omega

theorem mem_up {a d j : ℕ} (h : j ∈ up a d) : a < j ∧ j ≤ a + 2 ^ d := by
  induction d generalizing a with
  | zero => simp [up] at h; omega
  | succ d ih =>
    simp only [up, List.mem_append, List.mem_reverse] at h
    have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
    rcases h with (h | h) | h
    · have := ih h; omega
    · have := ih h; have := Nat.one_le_two_pow (n := d); omega
    · have := ih h; omega

/-- The hypothesis on the start configuration: pebble at `a`, nothing beyond `a`. -/
def Hyp (a : ℕ) (s : Finset ℕ) : Prop := a ∈ s ∧ ∀ i ∈ s, i ≤ a

theorem app_up {a d : ℕ} {s : Finset ℕ} (h : Hyp a s) : app (up a d) s = insert (a + 2 ^ d) s := by
  rw [app_eq, eff_up, symmDiff_singleton_of_not_mem]
  intro hm; have := h.2 _ hm; have := Nat.one_le_two_pow (n := d); omega

theorem hyp_up {a d : ℕ} {s : Finset ℕ} (h : Hyp a s) : Hyp (a + 2 ^ d) (app (up a d) s) := by
  rw [app_up h]
  refine ⟨Finset.mem_insert_self _ _, ?_⟩
  intro i hi
  rcases Finset.mem_insert.1 hi with rfl | hi
  · exact le_rfl
  · exact le_trans (h.2 i hi) (Nat.le_add_right _ _)

theorem legal_bnd_up (d : ℕ) : ∀ (a : ℕ) (s : Finset ℕ), Hyp a s →
    Legal (up a d) s ∧ Bnd (up a d) s (s.card + d + 1) := by
  induction d with
  | zero =>
    intro a s h
    refine ⟨⟨by omega, by simpa using h.1, trivial⟩, ?_, ?_⟩
    · omega
    · show (tog s (a + 1)).card ≤ s.card + 0 + 1
      exact (card_symmDiff_singleton_le s _).trans le_rfl
  | succ d ih =>
    intro a s h
    obtain ⟨lA, bA⟩ := ih a s h
    have h1 := hyp_up (d := d) h
    obtain ⟨lB, bB⟩ := ih (a + 2 ^ d) _ h1
    have hAs : app (up a d) s = insert (a + 2 ^ d) s := app_up h
    have hnot : a + 2 ^ d ∉ s := by
      intro hm; have := h.2 _ hm; have := Nat.one_le_two_pow (n := d); omega
    have hcard : (app (up a d) s).card = s.card + 1 := by
      rw [hAs, Finset.card_insert_of_notMem hnot]
    have hB : app (up (a + 2 ^ d) d) (app (up a d) s) =
        symmDiff (app (up a d) s) {a + 2 ^ (d + 1)} := by
      rw [app_eq (up (a + 2 ^ d) d), eff_up, pow_succ]; congr 2; ring
    have hx : ∀ j ∈ (up a d).reverse, j - 1 ≠ a + 2 ^ (d + 1) := by
      intro j hj
      have := mem_up (List.mem_reverse.1 hj)
      have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
      have := Nat.one_le_two_pow (n := d); omega
    refine ⟨?_, ?_⟩
    · rw [up, legal_append, legal_append]
      refine ⟨⟨lA, lB⟩, ?_⟩
      rw [app_append, hB]
      exact legal_symmDiff hx (legal_reverse _ _ lA)
    · rw [up, bnd_append, bnd_append]
      refine ⟨⟨bnd_mono (by omega) bA, bnd_mono (by omega) bB⟩, ?_⟩
      rw [app_append, hB]
      exact bnd_mono (by omega) (bnd_symmDiff (bnd_reverse _ _ _ bA))

theorem length_up (a d : ℕ) : (up a d).length = 3 ^ d := by
  induction d generalizing a with
  | zero => rfl
  | succ d ih => simp [up, ih, pow_succ]; ring

/-- The pebble-count overhead of `sched` on length `L`. -/
def ovh (L : ℕ) : ℕ := if L = 0 then 0 else 2 * Nat.log 2 L + 2

theorem sched_props (L : ℕ) : ∀ (a : ℕ) (s : Finset ℕ), Hyp a s →
    Legal (sched a L) s ∧ Bnd (sched a L) s (s.card + ovh L) ∧ a + L ∈ app (sched a L) s ∧
    (∀ j ∈ sched a L, a < j ∧ j ≤ a + L) ∧ (sched a L).length ≤ 3 * L ^ 2 := by
  induction L using Nat.strong_induction_on with
  | _ L ih =>
  intro a s h
  by_cases hL : L = 0
  · subst hL; rw [sched]; simp only [dite_true]
    refine ⟨trivial, ?_, by simpa [app_nil] using h.1, by simp, by simp⟩
    simp [Bnd, ovh]
  · rw [sched, dif_neg hL]
    set d := Nat.log 2 L with hd
    have hpow : 2 ^ d ≤ L := Nat.pow_log_le_self 2 hL
    have hlt : L < 2 ^ (d + 1) := Nat.lt_pow_succ_log_self (by norm_num) L
    have h2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
    set L' := L - 2 ^ d with hL'
    have hL'lt : L' < 2 ^ d := by omega
    have hL'L : L' < L := by have := Nat.one_le_two_pow (n := d); omega
    obtain ⟨lU, bU⟩ := legal_bnd_up d a s h
    have h1 := hyp_up (d := d) h
    obtain ⟨lR, bR, fR, mR, nR⟩ := ih L' hL'L (a + 2 ^ d) _ h1
    have hnot : a + 2 ^ d ∉ s := by
      intro hm; have := h.2 _ hm; have := Nat.one_le_two_pow (n := d); omega
    have hcard : (app (up a d) s).card = s.card + 1 := by
      rw [app_up h, Finset.card_insert_of_notMem hnot]
    have hovh : 1 + ovh L' ≤ 2 * d + 2 := by
      unfold ovh; split_ifs with h0
      · omega
      · have : Nat.log 2 L' < d := Nat.log_lt_of_lt_pow h0 hL'lt
        omega
    have hovhL : ovh L = 2 * d + 2 := by simp [ovh, hL, hd]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [legal_append]; exact ⟨lU, lR⟩
    · rw [bnd_append]
      refine ⟨bnd_mono ?_ bU, bnd_mono ?_ bR⟩
      · rw [hovhL]; omega
      · rw [hcard, hovhL]; omega
    · rw [app_append]; have : a + 2 ^ d + L' = a + L := by omega
      rw [← this]; exact fR
    · intro j hj
      rcases List.mem_append.1 hj with hj | hj
      · have := mem_up hj; omega
      · have := mR j hj; omega
    · rw [List.length_append, length_up]
      have h34 : 3 ^ d ≤ (2 ^ d) ^ 2 := by
        rw [← pow_mul, pow_mul']; exact Nat.pow_le_pow_left (by norm_num) d
      have : L = 2 ^ d + L' := by omega
      rw [this]; nlinarith


open Classical

variable {X : Type} (D : Data X)

/-- Hypotheses: the RSVL promise and the schedule properties. -/
structure Data.Good : Prop where
  promise : ∀ i ≤ D.L, D.V (D.S^[i] D.v0) i = true
  init : D.I 0 = {0}
  step : ∀ k < D.T, ∀ j, (j ∈ D.I k ↔ j ∉ D.I (k + 1)) →
    1 ≤ j ∧ j - 1 ∈ D.I k ∧ j - 1 ∈ D.I (k + 1)
  bound : ∀ k ≤ D.T, ∀ i ∈ D.I k, i ≤ D.L
  final : D.L ∈ D.I D.T
  pos : 1 ≤ D.T

theorem lookup_honest (x₀ : X) (f : ℕ → X) (l : List ℕ) (i : ℕ) (hi : i ∈ l) :
    lookup x₀ (l.map (fun j => (f j, j))) i = f i := by
  induction l with
  | nil => simp at hi
  | cons a l ih =>
    by_cases h : a = i
    · subst h; simp [lookup]
    · have hi' : i ∈ l := by simpa [Ne.symm h] using hi
      have := ih hi'
      simpa [lookup, List.find?_cons, h] using this

theorem trans_honest (S : X → X) (x₀ : X) (A B : Finset ℕ)
    (h : ∀ j ∈ B, j ∉ A → 1 ≤ j ∧ j - 1 ∈ A) :
    trans S x₀ A B ((A.sort (· ≤ ·)).map (fun i => (S^[i] x₀, i))) =
      (B.sort (· ≤ ·)).map (fun i => (S^[i] x₀, i)) := by
  unfold trans
  apply List.map_congr_left
  intro i hi
  rw [Finset.mem_sort] at hi
  by_cases hA : i ∈ A
  · simp [hA, lookup_honest x₀ (fun j => S^[j] x₀) _ i ((Finset.mem_sort _).2 hA)]
  · obtain ⟨h1, h2⟩ := h i hi hA
    simp only [hA, if_false, lookup_honest x₀ (fun j => S^[j] x₀) _ (i - 1) ((Finset.mem_sort _).2 h2)]
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    simp [Function.iterate_succ_apply']

variable {D}

theorem honest_valid (hD : D.Good) {k : ℕ} (hk : k ≤ D.T) : D.Valid (D.honest k) := by
  refine ⟨hk, ?_, ?_⟩
  · simp [Data.honest, Function.comp_def]
  · intro p hp
    simp only [Data.honest, List.mem_map, Finset.mem_sort] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    exact hD.promise i (hD.bound k hk i hi)

theorem succ_honest (hD : D.Good) {k : ℕ} (hk : k < D.T) : D.succ (D.honest k) = D.honest (k + 1) := by
  have hv := honest_valid hD hk.le
  unfold Data.succ
  rw [if_pos (show D.Valid (D.honest k) ∧ (D.honest k).1 < D.T from ⟨hv, hk⟩)]
  simp only [Data.honest]
  congr 1
  apply trans_honest
  intro j hj hjA
  have := hD.step k hk j (by constructor <;> intro <;> simp_all)
  exact ⟨this.1, this.2.1⟩

theorem pred_honest (hD : D.Good) {k : ℕ} (hk : k < D.T) : D.pred (D.honest (k + 1)) = D.honest k := by
  have hv := honest_valid hD (show k + 1 ≤ D.T by omega)
  unfold Data.pred
  rw [if_pos (show D.Valid (D.honest (k + 1)) ∧ 0 < (D.honest (k + 1)).1 from ⟨hv, Nat.succ_pos k⟩)]
  simp only [Data.honest, Nat.add_sub_cancel]
  congr 1
  apply trans_honest
  intro j hj hjA
  have := hD.step k hk j (by constructor <;> intro <;> simp_all)
  exact ⟨this.1, this.2.2⟩

theorem meter_honest (hD : D.Good) {k : ℕ} (hk : k ≤ D.T) : D.meter (D.honest k) = k + 1 := by
  unfold Data.meter; rw [if_pos (honest_valid hD hk)]; rfl

/-- A valid vertex all of whose pebbles are honest is the honest vertex of its step. -/
theorem eq_honest_of_valid {y : Vtx X} (hv : D.Valid y) (hh : ∀ p ∈ y.2, p.1 = D.S^[p.2] D.v0) :
    y = D.honest y.1 := by
  obtain ⟨k, c⟩ := y
  simp only [Data.honest, Prod.mk.injEq, true_and]
  rw [← hv.2.1, List.map_map]
  conv_lhs => rw [← List.map_id c]
  apply List.map_congr_left
  intro p hp
  exact Prod.ext (hh p hp) rfl

theorem not_sol_of_not_valid {y : Vtx X} (hv : ¬ D.Valid y) : ¬ D.IsSol y := by
  have hs : D.succ y = y := by simp [Data.succ, hv]
  have hp : D.pred y = y := by simp [Data.pred, hv]
  have hm : D.meter y = 0 := by simp [Data.meter, hv]
  simp [Data.IsSol, hs, hp, hm]

theorem honest_ne {k l : ℕ} (h : k ≠ l) : D.honest k ≠ D.honest l := by
  simp [Data.honest, h]

/-- **Guarantee** of the abstract EOML instance. -/
theorem guarantee (hD : D.Good) :
    D.pred D.y0 = D.y0 ∧ D.y0 ≠ D.succ D.y0 ∧ D.meter D.y0 = 1 := by
  refine ⟨by simp [Data.pred, Data.y0, Data.honest], ?_, ?_⟩
  · rw [Data.y0, succ_honest hD hD.pos]; exact honest_ne (by omega)
  · simpa [Data.y0] using meter_honest hD (Nat.zero_le D.T)

theorem pred_zero : D.pred (D.honest 0) = D.honest 0 := by
  simp [Data.pred, Data.honest]

/-- An honest vertex before the last step is not a solution. -/
theorem not_sol_honest (hD : D.Good) {k : ℕ} (hk : k < D.T) : ¬ D.IsSol (D.honest k) := by
  have hs := succ_honest hD hk
  have hp := pred_honest hD hk
  have hm := meter_honest hD hk.le
  have hm1 := meter_honest hD (show k + 1 ≤ D.T by omega)
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp only [Data.IsSol, hs, hp, pred_zero, hm, hm1, Data.y0]
    simp
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hp' := pred_honest hD (show k' < D.T by omega)
    have hs' := succ_honest hD (show k' < D.T by omega)
    have hm' := meter_honest hD (show k' ≤ D.T by omega)
    have hne : D.honest (k' + 1) ≠ D.y0 := by rw [Data.y0]; exact honest_ne (by omega)
    simp only [Data.IsSol, hs, hp, hp', hs', hm, hm1, hm']
    push_cast
    simp only [hm', ne_eq, not_true_eq_false, false_and, false_or, or_false]
    rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩)
    · exact h
    · exact h (by ring)
    · exact h (by ring)

/-- **Decoding**: every EOML solution of the abstract line is valid and stores an RSVL solution:
a pebble `(v, i)`, `i ≤ L`, accepted by `V`, that is a sink (`i = L`) or a false positive. -/
theorem decode (hD : D.Good) {y : Vtx X} (hs : D.IsSol y) :
    D.Valid y ∧ ∃ p ∈ y.2, D.V p.1 p.2 = true ∧ p.2 ≤ D.L ∧ (p.2 = D.L ∨ p.1 ≠ D.S^[p.2] D.v0) := by
  by_cases hv : D.Valid y
  swap; · exact absurd hs (not_sol_of_not_valid hv)
  refine ⟨hv, ?_⟩
  have hidx : ∀ p ∈ y.2, p.2 ∈ D.I y.1 := by
    intro p hp
    have : p.2 ∈ y.2.map Prod.snd := List.mem_map_of_mem hp
    rwa [hv.2.1, Finset.mem_sort] at this
  by_contra hno
  have hall : ∀ p ∈ y.2, p.1 = D.S^[p.2] D.v0 ∧ p.2 ≠ D.L := by
    intro p hp
    have hV := hv.2.2 p hp
    have hL := hD.bound y.1 hv.1 p.2 (hidx p hp)
    refine ⟨?_, ?_⟩
    · by_contra h; exact hno ⟨p, hp, hV, hL, Or.inr h⟩
    · intro h; exact hno ⟨p, hp, hV, hL, Or.inl h⟩
  have hy := eq_honest_of_valid hv (fun p hp => (hall p hp).1)
  have hkT : y.1 < D.T := by
    rcases Nat.lt_or_ge y.1 D.T with h | h
    · exact h
    · exfalso
      have hk : y.1 = D.T := le_antisymm hv.1 h
      have hmem : D.L ∈ y.2.map Prod.snd := by rw [hv.2.1, Finset.mem_sort, hk]; exact hD.final
      obtain ⟨p, hp, hpL⟩ := List.mem_map.1 hmem
      exact (hall p hp).2 hpL
  rw [hy] at hs
  exact not_sol_honest hD hkT hs



/-! ### The Bennett line -/

theorem legal_get : ∀ (l : List ℕ) (s : Finset ℕ), Legal l s → ∀ k (hk : k < l.length),
    1 ≤ l[k] ∧ l[k] - 1 ∈ app (l.take k) s
  | [], _, _, k, hk => by simp at hk
  | j :: l, s, h, 0, _ => ⟨h.1, h.2.1⟩
  | j :: l, s, h, k + 1, hk => by
      simpa [app_cons] using legal_get l (tog s j) h.2.2 k (by simpa using hk)

theorem bnd_get : ∀ (l : List ℕ) (s : Finset ℕ) (c : ℕ), Bnd l s c → ∀ k,
    (app (l.take k) s).card ≤ c
  | [], s, c, h, k => by rw [List.take_nil, app_nil]; exact h
  | j :: l, s, c, h, 0 => h.1
  | j :: l, s, c, h, k + 1 => by simpa [app_cons] using bnd_get l (tog s j) c h.2 k

theorem hyp0 : Hyp 0 {0} := ⟨by simp, by simp⟩

theorem step_of_legal (l : List ℕ) (s : Finset ℕ) (lg : Legal l s) (k : ℕ) (j : ℕ)
    (hj : j ∈ app (l.take k) s ↔ j ∉ app (l.take (k + 1)) s) :
    1 ≤ j ∧ j - 1 ∈ app (l.take k) s ∧ j - 1 ∈ app (l.take (k + 1)) s := by
  rcases Nat.lt_or_ge k l.length with hkl | hkl
  · have htake : l.take (k + 1) = l.take k ++ [l[k]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hkl]; rfl
    rw [htake, app_append] at hj ⊢
    obtain ⟨h1, h2⟩ := legal_get l s lg k hkl
    have hjx : j = l[k] := by
      by_contra hne
      simp [app, tog, Finset.mem_symmDiff, hne] at hj
    subst hjx
    refine ⟨h1, h2, ?_⟩
    simp only [app, List.foldl_cons, List.foldl_nil, tog, Finset.mem_symmDiff, Finset.mem_singleton]
    left; exact ⟨h2, by omega⟩
  · rw [List.take_of_length_le hkl, List.take_of_length_le (by omega)] at hj
    exact absurd hj (by tauto)

theorem bennett_good {X : Type} (S : X → X) (V : X → ℕ → Bool) (v0 : X) (L : ℕ)
    (hp : ∀ i ≤ L, V (S^[i] v0) i = true) : (bennett S V v0 L).Good := by
  obtain ⟨lg, -, fin, mem, -⟩ := sched_props L 0 {0} hyp0
  refine ⟨hp, by simp [bennett, app_nil], ?_, ?_, ?_, by simp [bennett]⟩
  · intro k _ j hj
    exact step_of_legal _ _ lg k j hj
  · intro k _ i hi
    show i ≤ L
    rcases mem_app hi with hi | hi
    · simp at hi; omega
    · have := mem (i) (List.mem_of_mem_take hi); omega
  · simp only [bennett]
    rw [List.take_of_length_le (by omega)]
    simpa using fin

theorem bennett_card {X : Type} (S : X → X) (V : X → ℕ → Bool) (v0 : X) (L : ℕ) (k : ℕ) :
    ((bennett S V v0 L).I k).card ≤ 2 * Nat.log 2 L + 3 := by
  obtain ⟨-, bd, -, -, -⟩ := sched_props L 0 {0} hyp0
  have := bnd_get _ _ _ bd k
  simp only [bennett]
  refine this.trans ?_
  simp [ovh]; split_ifs <;> omega

/-- **C1 (combinatorial core of Theorem 3.3).** For every RSVL-like instance `(S, V, v0, L)`
satisfying the promise, the Bennett line satisfies the EOML guarantee, every EOML solution of it is
a valid vertex with at most `2 log L + 3` pebbles one of which is an RSVL solution (a sink or a
false positive), and the line has at most `3 L² + 1` steps. -/
theorem C1 {X : Type} (S : X → X) (V : X → ℕ → Bool) (v0 : X) (L : ℕ)
    (hp : ∀ i ≤ L, V (S^[i] v0) i = true) :
    ((bennett S V v0 L).pred (bennett S V v0 L).y0 = (bennett S V v0 L).y0 ∧
      (bennett S V v0 L).y0 ≠ (bennett S V v0 L).succ (bennett S V v0 L).y0 ∧
      (bennett S V v0 L).meter (bennett S V v0 L).y0 = 1) ∧
    (∀ y, (bennett S V v0 L).IsSol y →
      (bennett S V v0 L).Valid y ∧ y.2.length ≤ 2 * Nat.log 2 L + 3 ∧
      ∃ p ∈ y.2, V p.1 p.2 = true ∧ p.2 ≤ L ∧ (p.2 = L ∨ p.1 ≠ S^[p.2] v0)) ∧
    (bennett S V v0 L).T ≤ 3 * L ^ 2 + 1 := by
  have hD := bennett_good S V v0 L hp
  refine ⟨guarantee hD, ?_, ?_⟩
  · intro y hs
    obtain ⟨hv, hdec⟩ := decode hD hs
    refine ⟨hv, ?_, hdec⟩
    have hlen : y.2.length = ((bennett S V v0 L).I y.1).card := by
      rw [← List.length_map (f := Prod.snd), hv.2.1, Finset.length_sort]
    rw [hlen]; exact bennett_card S V v0 L y.1
  · obtain ⟨-, -, -, -, hlen⟩ := sched_props L 0 {0} hyp0
    simp only [bennett]; omega

end PPADSIS.SubexpSIS.Pebble

open PPADSIS.SubexpSIS.Pebble in
theorem solution {X : Type} (S : X → X) (V : X → ℕ → Bool) (v0 : X) (L : ℕ)
    (hp : ∀ i ≤ L, V (S^[i] v0) i = true) :
    ((bennett S V v0 L).pred (bennett S V v0 L).y0 = (bennett S V v0 L).y0 ∧
      (bennett S V v0 L).y0 ≠ (bennett S V v0 L).succ (bennett S V v0 L).y0 ∧
      (bennett S V v0 L).meter (bennett S V v0 L).y0 = 1) ∧
    (∀ y, (bennett S V v0 L).IsSol y →
      (bennett S V v0 L).Valid y ∧ y.2.length ≤ 2 * Nat.log 2 L + 3 ∧
      ∃ p ∈ y.2, V p.1 p.2 = true ∧ p.2 ≤ L ∧ (p.2 = L ∨ p.1 ≠ S^[p.2] v0)) ∧
    (bennett S V v0 L).T ≤ 3 * L ^ 2 + 1 :=
  PPADSIS.SubexpSIS.Pebble.C1 S V v0 L hp

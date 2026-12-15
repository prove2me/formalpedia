-- Prove2me | solution 1 for Prove2MeCutArithmeticPeriodicity.both_games_exact
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:47:50.472875+00:00
-- url     : https://prove2.me/submissions/87827f6a-fdaa-46f5-9ab8-6ca60511e4df

import Definitions.hex_e2.hex_4b.Def_Prove2MeCutArithmeticPeriodicity

open Prove2MeCutArithmeticPeriodicity

open scoped BigOperators

namespace CutAux

abbrev f := Prove2MeCutArithmeticPeriodicity.sequence

def X (l : List ℕ) : ℕ := l.foldr Nat.xor 0

lemma seq_add (q s : ℕ) (hs : 7 ≤ s) : f (12*q+s) = 8*q + f s := by
  show Prove2MeCutArithmeticPeriodicity.sequence _ = _ + Prove2MeCutArithmeticPeriodicity.sequence _
  unfold Prove2MeCutArithmeticPeriodicity.sequence
  rw [if_neg (by omega), if_neg (by omega)]
  have h1 : (12*q+s-7)/12 = q + (s-7)/12 := by omega
  have h2 : (12*q+s-7)%12 = (s-7)%12 := by omega
  rw [h1, h2]; ring

lemma xor_le_add : ∀ a b : ℕ, a ^^^ b ≤ a + b := by
  intro a b
  induction h : a + b using Nat.strong_induction_on generalizing a b with
  | _ N ih =>
    rcases Nat.eq_zero_or_pos (a + b) with h0 | h0
    · have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha; subst hb; simp
    · have e1 : (a ^^^ b) = 2 * ((a ^^^ b) / 2) + (a ^^^ b) % 2 := (Nat.div_add_mod _ 2).symm
      rw [Nat.xor_div_two] at e1
      have hm : (a ^^^ b) % 2 = (a % 2) ^^^ (b % 2) := by
        have := @Nat.xor_mod_two_pow a b 1
        simpa using this
      rw [hm] at e1
      have ih' := ih (a/2 + b/2) (by omega) (a/2) (b/2) rfl
      have hm2 : (a % 2) ^^^ (b % 2) ≤ a % 2 + b % 2 := by
        rcases Nat.mod_two_eq_zero_or_one a with h1 | h1 <;>
        rcases Nat.mod_two_eq_zero_or_one b with h2 | h2 <;> rw [h1, h2] <;> decide
      omega

lemma X_cons (a : ℕ) (l : List ℕ) : X (a :: l) = a ^^^ X l := rfl

lemma X_nil : X [] = 0 := rfl

lemma X_le_sum (l : List ℕ) : X l ≤ l.sum := by
  induction l with
  | nil => simp [X]
  | cons a l ih => rw [X_cons, List.sum_cons]; exact le_trans (xor_le_add _ _) (by omega)

lemma X_div8 (l : List ℕ) : X l / 8 = X (l.map (· / 8)) := by
  induction l with
  | nil => simp [X]
  | cons a l ih =>
    rw [List.map_cons, X_cons, X_cons, ← ih]
    have := @Nat.xor_div_two_pow a (X l) 3
    simpa using this

lemma X_mod8 (l : List ℕ) : X l % 8 = X (l.map (· % 8)) := by
  induction l with
  | nil => simp [X]
  | cons a l ih =>
    rw [List.map_cons, X_cons, X_cons, ← ih]
    have := @Nat.xor_mod_two_pow a (X l) 3
    simpa using this

lemma X_lt8 (l : List ℕ) (h : ∀ x ∈ l, x < 8) : X l < 8 := by
  induction l with
  | nil => simp [X]
  | cons a l ih =>
    rw [X_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun x hx => h x (by simp [hx]))
    exact Nat.xor_lt_two_pow (n := 3) (by simpa using h1) (by simpa using h2)

lemma xor_small (A y : ℕ) (hy : y < 8) : A ^^^ y = 8 * (A / 8) + (A % 8 ^^^ y) := by
  have e := (Nat.div_add_mod (A ^^^ y) 8).symm
  have h1 := @Nat.xor_div_two_pow A y 3
  have h2 := @Nat.xor_mod_two_pow A y 3
  norm_num at h1 h2
  rw [h1, h2, Nat.div_eq_of_lt hy, Nat.mod_eq_of_lt hy] at e
  simpa using e


def H (p : ℕ) : ℕ := f p / 8
def L (p : ℕ) : ℕ := f p % 8
def R (p : ℕ) : ℕ := p - 12 * H p

def cls : List (ℕ × ℕ) := [(1,0),(2,1),(3,2),(4,3),(5,1),(6,0),(6,4),(7,3),(8,2),(9,4),(10,5),(11,6),(12,7),(15,7)]

lemma base_cls : ∀ s, s < 19 → 0 < s → 12 * H s ≤ s ∧ (R s, L s) ∈ cls ∧ ((R s, L s) = (3,2) → s = 3) := by
  decide

lemma base_cls2 : ∀ s, s < 19 → 7 ≤ s → (R s, L s) ≠ (3,2) := by
  decide

lemma decomp (p : ℕ) (hp : 19 ≤ p) : ∃ q s, p = 12*q + s ∧ 7 ≤ s ∧ s < 19 := 
  ⟨(p-7)/12, 7 + (p-7)%12, by omega, by omega, by omega⟩

lemma cls_of (p : ℕ) (hp : 0 < p) : 12 * H p ≤ p ∧ (R p, L p) ∈ cls ∧ ((R p, L p) = (3,2) → p = 3) := by
  by_cases h : p < 19
  · exact base_cls p h hp
  · obtain ⟨q, s, rfl, h1, h2⟩ := decomp p (by omega)
    have hb := base_cls s h2 (by omega)
    have hb2 := base_cls2 s h2 h1
    have hH : H (12*q+s) = q + H s := by
      unfold H; rw [seq_add q s h1]; omega
    have hL : L (12*q+s) = L s := by
      unfold L; rw [seq_add q s h1]; omega
    have hR : R (12*q+s) = R s := by
      unfold R; rw [hH]; unfold R at hb; omega
    rw [hH, hL, hR]
    refine ⟨by omega, hb.2.1, fun e => absurd e hb2⟩

lemma f_bound (n : ℕ) : 3 * f n ≤ 2 * n + 1 := by
  by_cases h : n < 19
  · revert n; decide
  · obtain ⟨q, s, rfl, h1, h2⟩ := decomp n (by omega)
    rw [seq_add q s h1]
    have hb : ∀ s, s < 19 → 3 * f s ≤ 2 * s + 1 := by decide
    have := hb s h2
    omega


def ind (x : ℕ) : ℕ := if 4 ≤ x then 1 else 0

lemma key2 : ∀ c1 ∈ cls, ∀ c2 ∈ cls, ∀ c ∈ cls, (c1 = (3,2) ∧ c2 = (3,2)) ∨
    ¬ (c1.2 ^^^ c2.2 = c.2 ∧ c1.1 + c2.1 ≤ c.1 ∧ (c.1 - (c1.1 + c2.1)) % 12 = 0) := by
  decide

lemma key3 : ∀ c1 ∈ cls, ∀ c2 ∈ cls, ∀ c3 ∈ cls, ∀ c ∈ cls,
    ¬ (c1.2 ^^^ (c2.2 ^^^ c3.2) = c.2 ∧ c1.1 + c2.1 + c3.1 ≤ c.1 ∧ (c.1 - (c1.1 + c2.1 + c3.1)) % 12 = 0) := by
  decide

lemma key_nu : ∀ c ∈ cls, c.2 + ind c.2 + 1 ≤ c.1 := by decide
lemma key_xor : ∀ l < 8, ∀ x < 8, (l ^^^ x) + ind (l ^^^ x) ≤ l + ind l + x + ind x := by decide
lemma key_big : ∀ c ∈ cls, c.1 < c.2 + ind c.2 + 8 := by decide

lemma sum_split (ps : List ℕ) (hpos : ∀ p ∈ ps, 0 < p) :
    ps.sum = 12 * (ps.map H).sum + (ps.map R).sum := by
  induction ps with
  | nil => simp
  | cons a l ih =>
    have h1 := (cls_of a (hpos a (by simp))).1
    have h2 := ih (fun p hp => hpos p (by simp [hp]))
    simp only [List.sum_cons, List.map_cons]
    unfold R at *
    omega

lemma L_lt (p : ℕ) : L p < 8 := Nat.mod_lt _ (by norm_num)

lemma nu_bound (ps : List ℕ) (hpos : ∀ p ∈ ps, 0 < p) :
    X (ps.map L) + ind (X (ps.map L)) + ps.length ≤ (ps.map R).sum := by
  induction ps with
  | nil => simp [X, ind]
  | cons a l ih =>
    have ha := cls_of a (hpos a (by simp))
    have h2 := ih (fun p hp => hpos p (by simp [hp]))
    have hk := key_nu _ ha.2.1
    have hx' : X (l.map L) < 8 := X_lt8 _ (by simp [L_lt])
    have hk2 := key_xor (L a) (L_lt a) _ hx'
    simp only [List.map_cons, List.sum_cons, List.length_cons, X_cons] at *
    omega

lemma no_eq (ps : List ℕ) (hpos : ∀ p ∈ ps, 0 < p)
    (hlen : ps.length = 2 ∨ ps.length = 3 ∨ ps.length = 8 ∨ ps.length = 9) :
    X (ps.map f) ≠ f ps.sum := by
  intro heq
  have hn : 0 < ps.sum := by
    rcases ps with _ | ⟨a, l⟩
    · simp at hlen
    · have := hpos a (by simp); simp; omega
  have hdiv : X (ps.map H) = H ps.sum := by
    have := X_div8 (ps.map f)
    rw [heq, List.map_map] at this
    exact this.symm
  have hmod : X (ps.map L) = L ps.sum := by
    have := X_mod8 (ps.map f)
    rw [heq, List.map_map] at this
    exact this.symm
  have hsplit := sum_split ps hpos
  have hcn := cls_of ps.sum hn
  have hle := X_le_sum (ps.map H)
  have hR1 : (ps.map R).sum ≤ R ps.sum := by unfold R at *; omega
  have hR2 : (R ps.sum - (ps.map R).sum) % 12 = 0 := by unfold R at *; omega
  rcases hlen with h | h | h | h
  · obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp h
    have ha := cls_of a (hpos a (by simp))
    have hb := cls_of b (hpos b (by simp))
    rcases key2 _ ha.2.1 _ hb.2.1 _ hcn.2.1 with ⟨e1, e2⟩ | hk
    · have := ha.2.2 e1
      have := hb.2.2 e2
      subst a; subst b
      revert heq; decide
    · apply hk
      simp only [List.map_cons, List.map_nil, X_cons, List.sum_cons, List.sum_nil, X_nil, Nat.xor_zero, Nat.add_zero] at hmod hR1 hR2 ⊢
      exact ⟨hmod, by omega, by omega⟩
  · obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp h
    have ha := cls_of a (hpos a (by simp))
    have hb := cls_of b (hpos b (by simp))
    have hc := cls_of c (hpos c (by simp))
    apply key3 _ ha.2.1 _ hb.2.1 _ hc.2.1 _ hcn.2.1
    simp only [List.map_cons, List.map_nil, X_cons, List.sum_cons, List.sum_nil, X_nil, Nat.xor_zero, Nat.add_zero] at hmod hR1 hR2 ⊢
    exact ⟨hmod, by omega, by omega⟩
  · have hnu := nu_bound ps hpos
    have := key_big _ hcn.2.1
    simp only at this
    rw [hmod] at hnu
    omega
  · have hnu := nu_bound ps hpos
    have := key_big _ hcn.2.1
    simp only at this
    rw [hmod] at hnu
    omega

def smallWit : List (List (List ℕ)) :=
  [[], [], [[1, 1]], [[1, 1, 1], [1, 2]], [[2, 2], [1, 1, 2], [1, 3]], [[1, 2, 2]], [[3, 3], [1, 5], [2, 4], [1, 1, 4]], [[2, 5], [3, 4], [1, 2, 4]], [[4, 4], [1, 3, 4]], [[1, 4, 4], [2, 2, 5], [1, 8], [1, 1, 7]], [[5, 5], [3, 7], [1, 1, 8], [2, 8], [1, 9]], [[3, 8], [1, 3, 7], [3, 4, 4], [1, 2, 8], [1, 1, 9], [1, 10]], [[6, 6], [4, 8], [5, 7], [4, 4, 4], [2, 10], [1, 1, 10], [1, 11]], [[1, 6, 6], [1, 4, 8], [1, 5, 7], [5, 8], [1, 2, 10], [3, 4, 6], [1, 1, 11], [1, 12]], [[7, 7], [2, 6, 6], [3, 3, 8], [1, 5, 8], [3, 11], [5, 9], [2, 12], [1, 1, 12], [1, 13]], [[6, 9], [7, 8], [2, 5, 8], [3, 4, 8], [5, 10], [3, 12], [1, 2, 12]], [[8, 8], [6, 10], [4, 4, 8], [4, 6, 6], [4, 12], [1, 3, 12], [1, 1, 1, 1, 1, 1, 1, 3, 6], [1, 15], [2, 14], [1, 1, 14], [3, 13]], [[1, 8, 8], [1, 6, 10], [6, 11], [5, 5, 7], [1, 4, 12], [2, 5, 10], [2, 15], [1, 1, 15], [1, 2, 14]], [[9, 9], [2, 8, 8], [1, 6, 11], [6, 12], [6, 6, 6], [3, 15], [1, 2, 15], [8, 10]], [[1, 9, 9], [9, 10], [3, 8, 8], [1, 6, 12], [4, 15], [1, 3, 15], [3, 4, 12], [1, 8, 10], [1, 18], [3, 16], [1, 2, 16]], [[10, 10], [1, 9, 10], [9, 11], [4, 8, 8], [1, 4, 15], [8, 12], [5, 15], [4, 4, 12], [4, 16], [2, 18]], [[1, 10, 10], [3, 6, 12], [1, 9, 11], [6, 15], [6, 6, 9], [1, 8, 12], [1, 5, 15], [3, 3, 15], [1, 4, 16], [1, 2, 18], [1, 20], [1, 1, 19]], [[11, 11], [2, 10, 10], [10, 12], [1, 6, 15], [7, 15], [6, 6, 10], [3, 4, 15], [2, 5, 15], [5, 17], [3, 19], [1, 1, 20], [2, 20], [1, 21]], [[1, 11, 11], [11, 12], [1, 10, 12], [7, 8, 8], [1, 7, 15], [8, 15], [5, 8, 10], [3, 8, 12], [3, 20], [5, 18], [3, 4, 16], [1, 2, 20], [1, 1, 21], [1, 22]], [[12, 12], [1, 11, 12], [8, 8, 8], [9, 15], [6, 9, 9], [1, 8, 15], [4, 8, 12], [6, 6, 12], [1, 3, 20], [4, 20], [5, 19], [4, 4, 16], [2, 22], [1, 1, 22], [1, 23]], [[1, 12, 12], [5, 10, 10], [10, 15], [1, 9, 15], [2, 8, 15], [6, 9, 10], [3, 7, 15], [5, 5, 15], [2, 5, 18], [1, 4, 20], [1, 5, 19], [5, 20], [1, 2, 22], [3, 6, 16], [1, 1, 23], [1, 24]], [[13, 13], [11, 15], [1, 10, 15], [3, 11, 12], [6, 10, 10], [8, 8, 10], [6, 9, 11], [3, 8, 15], [7, 19], [6, 6, 14], [8, 18], [1, 5, 20], [3, 23], [5, 21], [2, 24], [1, 1, 24], [1, 25]]]

def patt : List (List (List ℕ)) :=
  [[[1, 2], [3], [5], [3, 4], [2, 5], [7], [6], [6, 6], [4, 8], [5, 7], [9, 9], [2, 10]], [[3], [1, 1], [2], [1], [1, 1, 1, 1, 1, 1, 3, 6], [10], [4], [2, 8], [4, 4], [6], [8], [8, 8]], [[1, 2], [1, 1], [2], [2, 5], [1, 4], [5, 5], [6], [1, 6], [1, 8], [7, 7], [9, 9], [6, 11]], [[8], [1, 2], [3], [2, 10], [6], [1, 6], [2, 8], [9], [6, 9], [7, 8], [10, 10], [6, 12]], [[1, 2], [3], [1], [2, 2], [3, 4], [1, 3], [4], [1, 6], [3, 8], [9], [1, 9], [8, 8]], [[2], [4], [4, 4], [5], [8], [1, 4], [4, 8], [9], [1, 9], [10], [10, 10], [1, 1, 1, 1, 1, 2, 5, 5]], [[1, 1], [1], [1, 2], [1, 4], [3, 3], [1, 5], [2, 4], [6, 6], [6], [1, 9], [3, 6], [1, 10]], [[1], [2], [1, 1], [3], [5], [2, 5], [3, 4], [6, 6], [7], [1, 6], [10], [2, 10]], [[1], [1, 1], [1, 2], [3, 4], [5], [3], [4, 4], [6, 6], [8], [1, 7], [7, 8], [2, 6]], [[1], [1, 1], [2], [4, 4], [5], [4], [1, 3], [6, 6], [4, 8], [1, 8], [6, 9], [9]], [[1], [1, 1], [3, 6], [1, 2], [5], [1, 5], [1, 4], [2, 5], [5, 5], [3, 7], [6, 9], [2, 8]], [[1], [1, 1], [2], [5], [3], [1, 5], [8], [6, 6], [7], [3, 8], [6, 9], [8, 8]]]

lemma opt_mk (C : Set ℕ) (h1 : 1 ∈ C) (h2 : 2 ∈ C) (h8 : 8 ∈ C) (n g : ℕ) (ps : List ℕ)
    (hlen : ps.length = 2 ∨ ps.length = 3 ∨ ps.length = 9) (hpos : ∀ p ∈ ps, 0 < p)
    (hsum : ps.sum = n) (hx : X (ps.map f) = g) :
    Prove2MeCutArithmeticPeriodicity.Option C f n g := by
  refine ⟨ps, ?_, hx⟩
  rcases hlen with h | h | h
  · exact ⟨1, h1, by norm_num, h, hpos, hsum⟩
  · exact ⟨2, h2, by norm_num, h, hpos, hsum⟩
  · exact ⟨8, h8, by norm_num, h, hpos, hsum⟩

def okW (n g : ℕ) (ps : List ℕ) : Bool :=
  (ps.length == 2 || ps.length == 3 || ps.length == 9) && ps.all (fun p => decide (0 < p)) &&
    ps.sum == n && X (ps.map f) == g

lemma small_ok : ∀ n < 27, ∀ g < f n, okW n g ((smallWit.getD n []).getD g []) = true := by
  decide

def okP (r0 j : ℕ) (sm : List ℕ) : Bool :=
  (sm.length == 1 || sm.length == 2 || sm.length == 8) &&
    sm.all (fun p => decide (0 < p) && decide (f p < 8)) && decide (sm.sum + 7 ≤ r0) &&
    decide (j ≤ f r0) && ((f (r0 - sm.sum)) ^^^ X (sm.map f) == f r0 - j)

lemma patt_ok : ∀ r < 12, ∀ j < 12, okP (27 + r) (j+1) ((patt.getD r []).getD j []) = true := by
  decide

lemma xx (x y : ℕ) : x ^^^ (x ^^^ y) = y := by
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

lemma f1 : f 1 = 0 := by decide
lemma f2 : f 2 = 1 := by decide
lemma f5 : f 5 = 1 := by decide

lemma alpha (v : ℕ) : ∃ a, 0 < a ∧ f a = v ∧ 2 * a ≤ 3 * v + 10 := by
  have hv : v = 8 * (v / 8) + v % 8 := (Nat.div_add_mod v 8).symm
  have hw : v % 8 < 8 := Nat.mod_lt _ (by norm_num)
  generalize v / 8 = Q at hv
  generalize v % 8 = w at hv hw
  subst hv
  interval_cases w
  · rcases Nat.eq_zero_or_pos Q with h | h
    · subst h; exact ⟨1, by norm_num, by decide, by norm_num⟩
    · obtain ⟨Q', rfl⟩ : ∃ Q', Q = Q' + 1 := ⟨Q - 1, by omega⟩
      refine ⟨12*Q' + 13, by omega, ?_, by omega⟩
      rw [seq_add _ _ (by norm_num)]; have : f 13 = 8 := by decide
      omega
  · rcases Nat.eq_zero_or_pos Q with h | h
    · subst h; exact ⟨2, by norm_num, by decide, by norm_num⟩
    · obtain ⟨Q', rfl⟩ : ∃ Q', Q = Q' + 1 := ⟨Q - 1, by omega⟩
      refine ⟨12*Q' + 14, by omega, ?_, by omega⟩
      rw [seq_add _ _ (by norm_num)]; have : f 14 = 9 := by decide
      omega
  · refine ⟨12*Q + 8, by omega, ?_, by omega⟩
    rw [seq_add _ _ (by norm_num)]; have : f 8 = 2 := by decide
    omega
  · refine ⟨12*Q + 7, by omega, ?_, by omega⟩
    rw [seq_add _ _ (by norm_num)]; have : f 7 = 3 := by decide
    omega
  · refine ⟨12*Q + 9, by omega, ?_, by omega⟩
    rw [seq_add _ _ (by norm_num)]; have : f 9 = 4 := by decide
    omega
  · refine ⟨12*Q + 10, by omega, ?_, by omega⟩
    rw [seq_add _ _ (by norm_num)]; have : f 10 = 5 := by decide
    omega
  · refine ⟨12*Q + 11, by omega, ?_, by omega⟩
    rw [seq_add _ _ (by norm_num)]; have : f 11 = 6 := by decide
    omega
  · refine ⟨12*Q + 12, by omega, ?_, by omega⟩
    rw [seq_add _ _ (by norm_num)]; have : f 12 = 7 := by decide
    omega

lemma mex (C : Set ℕ) (h1 : 1 ∈ C) (h2 : 2 ∈ C) (h8 : 8 ∈ C) (n : ℕ) (hn : 0 < n) (g : ℕ)
    (hg : g < f n) : Prove2MeCutArithmeticPeriodicity.Option C f n g := by
  by_cases hs : n < 27
  · have h := small_ok n hs g hg
    simp only [okW, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true,
      decide_eq_true_eq] at h
    obtain ⟨⟨⟨hl, hp⟩, hsum⟩, hx⟩ := h
    exact opt_mk C h1 h2 h8 n g _ (by tauto) hp hsum hx
  by_cases hA : g + 13 ≤ f n
  · obtain ⟨a, ha0, hfa, ha⟩ := alpha g
    have hb := f_bound n
    rcases Nat.even_or_odd (n - a) with ⟨b, hb2⟩ | ⟨b, hb2⟩
    · refine opt_mk C h1 h2 h8 n g [a, b-3, b-3, 1, 1, 1, 1, 1, 1] (by simp) ?_ ?_ ?_
      · intro p hp; simp at hp; omega
      · simp; omega
      · simp only [List.map_cons, List.map_nil, X_cons, X_nil, f1, Nat.xor_zero, Nat.xor_self]; exact hfa
    · refine opt_mk C h1 h2 h8 n g [a, 2, 5, b-5, b-5, 1, 1, 1, 1] (by simp) ?_ ?_ ?_
      · intro p hp; simp at hp; omega
      · simp; omega
      · simp only [List.map_cons, List.map_nil, X_cons, X_nil, f1, f2, f5, Nat.xor_zero, Nat.xor_self]
        exact hfa
  · obtain ⟨q, r, rfl, hr⟩ : ∃ q r, n = 12 * q + (27 + r) ∧ r < 12 :=
      ⟨(n-27)/12, (n-27)%12, by omega, by omega⟩
    have hfn := seq_add q (27 + r) (by omega)
    obtain ⟨j, hj, rfl⟩ : ∃ j, j < 12 ∧ g = f (12 * q + (27 + r)) - (j + 1) :=
      ⟨f (12 * q + (27 + r)) - g - 1, by omega, by omega⟩
    have h := patt_ok r hr j hj
    generalize (patt.getD r []).getD j [] = sm at h
    simp only [okP, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true,
      decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hl, hp⟩, hc⟩, hjf⟩, hx⟩ := h
    have hY : X (sm.map f) < 8 := X_lt8 _ (by
      intro x hx; simp only [List.mem_map] at hx; obtain ⟨p, hp', rfl⟩ := hx; exact (hp p hp').2)
    have hu := seq_add q (27 + r - sm.sum) (by omega)
    refine opt_mk C h1 h2 h8 _ _ ((12 * q + (27 + r - sm.sum)) :: sm) (by simp; omega) ?_ ?_ ?_
    · intro p hp; simp only [List.mem_cons] at hp
      rcases hp with rfl | hp2
      · omega
      · exact (hp p hp2).1
    · simp only [List.sum_cons]; omega
    · simp only [List.map_cons, X_cons]
      rw [hu, xor_small _ _ hY]
      have e2 := xor_small (f (27 + r - sm.sum)) _ hY
      rw [hfn]
      have e3 : (8 * q + f (27 + r - sm.sum)) / 8 = q + f (27 + r - sm.sum) / 8 := by omega
      have e4 : (8 * q + f (27 + r - sm.sum)) % 8 = f (27 + r - sm.sum) % 8 := by omega
      rw [e3, e4]
      omega

end CutAux

theorem solution :
    SpragueGrundy {1,2,8} sequence ∧ SpragueGrundy {1,2,7,8} sequence := by
  constructor
  · refine ⟨by decide, fun n hn => ⟨?_, fun g hg => CutAux.mex _ (by simp) (by simp) (by simp) n hn g hg⟩⟩
    rintro ⟨ps, ⟨d, hd, hd0, hlen, hpos, hsum⟩, hx⟩
    exact CutAux.no_eq ps hpos (by simp at hd; omega) (by rw [hsum]; exact hx)
  · refine ⟨by decide, fun n hn => ⟨?_, fun g hg => CutAux.mex _ (by simp) (by simp) (by simp) n hn g hg⟩⟩
    rintro ⟨ps, ⟨d, hd, hd0, hlen, hpos, hsum⟩, hx⟩
    exact CutAux.no_eq ps hpos (by simp at hd; omega) (by rw [hsum]; exact hx)

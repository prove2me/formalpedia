-- Prove2me | solution 1 for ReusablePricing.DPCB.lemma_EC3
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-12-01T16:03:22.024507+00:00
-- url     : https://prove2.me/submissions/115fa908-e730-4164-9a4f-970748080a2b

import Mathlib
import Definitions.hex_ad.hex_0f.Def_ReusablePricing_DPCB_Events

open Finset

namespace ReusablePricing.DPCB
open General

namespace EC22Counter

/-- generic: `ratesUpTo` agrees with `rate` on earlier periods -/
lemma ratesUpTo_eq (P : General) (nl m : Fin P.K → ℕ) (ε : Fin P.K → ℝ) (β : Fin P.K → ℕ → ℕ)
    (ω : P.Path) : ∀ t s, 1 ≤ s → s ≤ t → P.ratesUpTo nl m ε β ω t s = P.rate nl m ε β s ω := by
  intro t
  induction t with
  | zero => intro s h1 h2; omega
  | succ t ih =>
    intro s h1 h2
    by_cases hs : s = t + 1
    · subst hs; rfl
    · simp only [General.ratesUpTo, if_neg hs]
      exact ih s h1 (by omega)

lemma rate_step (P : General) (nl m : Fin P.K → ℕ) (ε : Fin P.K → ℝ) (β : Fin P.K → ℕ → ℕ)
    (ω : P.Path) (t : ℕ) (ht : 1 ≤ t) :
    P.rate nl m ε β t ω = P.stepRate nl m ε β (fun s => P.rate nl m ε β s ω) t ω := by
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  have h1 : P.rate nl m ε β (t' + 1) ω =
      P.stepRate nl m ε β (P.ratesUpTo nl m ε β ω t') (t' + 1) ω := by
    simp [General.rate, General.ratesUpTo]
  rw [h1]
  have hE : ∀ k, P.prevErrWith β (P.ratesUpTo nl m ε β ω t') (t' + 1) ω k =
      P.prevErrWith β (fun s => P.rate nl m ε β s ω) (t' + 1) ω k := by
    intro k
    unfold General.prevErrWith
    refine Finset.sum_congr rfl (fun s hs => ?_)
    simp only [Finset.mem_filter, Finset.mem_Icc] at hs
    rw [ratesUpTo_eq P nl m ε β ω t' s hs.1.1 (by omega)]
  funext k
  unfold General.stepRate
  rw [hE]

noncomputable def lD (t : ℕ) : ℝ :=
  if t = 1 then 29/50 else if t = 2 then 21/50 else if t ≤ 14 then 0 else 1/2

noncomputable def aa (t : ℕ) : ℝ :=
  if t = 1 then 22/25 else if t = 2 then 18/25 else if t ≤ 14 then 1/10 else 1/2

noncomputable def P0 : General where
  I := 1
  K := 1
  T := 28
  n := fun _ => 14
  ℓ := fun _ => 14
  A := fun _ _ => 1
  C := fun _ => 1
  lamU := 1
  r := fun t x => -(x 0 - aa t) ^ 2
  lamD := fun t _ => lD t

instance : Unique (Fin P0.K) := inferInstanceAs (Unique (Fin 1))
instance : Unique (Fin P0.I) := inferInstanceAs (Unique (Fin 1))
instance : NeZero P0.K := ⟨one_ne_zero⟩

@[simp] lemma P0_T : P0.T = 28 := rfl
@[simp] lemma P0_n (k : Fin P0.K) : P0.n k = 14 := rfl
@[simp] lemma P0_l (k : Fin P0.K) : P0.ℓ k = 14 := rfl
@[simp] lemma P0_A (i : Fin P0.I) (k : Fin P0.K) : P0.A i k = 1 := rfl
@[simp] lemma P0_C (i : Fin P0.I) : P0.C i = 1 := rfl
@[simp] lemma P0_lamU : P0.lamU = 1 := rfl
@[simp] lemma P0_lamD (t : ℕ) (k : Fin P0.K) : P0.lamD t k = lD t := rfl
lemma P0_r (t : ℕ) (x : Fin P0.K → ℝ) : P0.r t x = -(x ⟨0, Nat.one_pos⟩ - aa t) ^ 2 := rfl

def bt : Fin P0.K → ℕ → ℕ := fun _ t => if t ≤ 20 then 1 else 2

noncomputable def ω0 : P0.Path := fun j =>
  if j.val = 0 ∨ j.val = 22 ∨ j.val = 26 then some ⟨0, Nat.one_pos⟩ else none

def nl0 : Fin P0.K → ℕ := fun _ => 14
def m0 : Fin P0.K → ℕ := fun _ => 8
noncomputable def ε0 : Fin P0.K → ℝ := fun _ => 21/5
def B0 : Fin P0.K → ℕ := fun _ => 2

lemma D0 (s : ℕ) (k : Fin P0.K) :
    P0.D s ω0 k = if s = 1 ∨ s = 23 ∨ s = 27 then 1 else 0 := by
  obtain rfl : k = ⟨0, Nat.one_pos⟩ := Subsingleton.elim _ _
  unfold General.D General.outcome
  have hT : P0.T = 28 := rfl
  by_cases hb : 1 ≤ s ∧ s ≤ P0.T
  · rw [dif_pos hb]
    simp only [ω0]
    rw [hT] at hb
    split_ifs with h1 h2 h3 <;> first | rfl | exact (h2 rfl).elim | (exfalso; simp_all; omega) | simp_all
  · rw [dif_neg hb]; rw [hT] at hb
    have h : ¬ (s = 1 ∨ s = 23 ∨ s = 27) := by omega
    rw [if_neg h]; simp


def ee (s : ℕ) : ℤ := if s = 1 then 252 else if s ≤ 14 then 0 else if s ≤ 20 then -70
  else if s = 23 ∨ s = 27 then 259 else -91

lemma step_eq (prev : ℕ → Fin P0.K → ℝ) (t : ℕ) (k : Fin P0.K) :
    P0.stepRate nl0 m0 ε0 bt prev t ω0 k =
      if t + 14 ≤ 28 → ∀ i, (1:ℝ) ≤ P0.Ctil t (t + 14) ω0 i then
        max 0 (min 1 (lD t - (ε0 k / (nl0 k : ℝ) + P0.prevErrWith bt prev t ω0 k / (m0 k : ℝ)) *
          (if 0 < lD t then 1 else 0)))
      else 0 := by
  simp only [General.stepRate, P0_l, P0_A, P0_lamD, P0_T, P0_lamU, Nat.cast_one]
  rfl

lemma rate1 (k : Fin P0.K) : P0.rate nl0 m0 ε0 bt 1 ω0 k = 7/25 := by
  rw [rate_step _ _ _ _ _ _ 1 le_rfl, step_eq]
  have hC : ∀ i, P0.Ctil 1 (1 + 14) ω0 i = 1 := by
    intro i; simp [General.Ctil]
  have hE : P0.prevErrWith bt (fun s => P0.rate nl0 m0 ε0 bt s ω0) 1 ω0 k = 0 := by
    simp [General.prevErrWith]
  rw [if_pos (fun _ i => (hC i).ge), hE]
  norm_num [lD, ε0, nl0, m0]

lemma rate2 (k : Fin P0.K) : P0.rate nl0 m0 ε0 bt 2 ω0 k = 0 := by
  rw [rate_step _ _ _ _ _ _ 2 (by norm_num), step_eq]
  have hC : P0.Ctil 2 (2 + 14) ω0 ⟨0, Nat.one_pos⟩ = 0 := by
    simp [General.Ctil, D0, Finset.filter_singleton]
  rw [if_neg]
  intro h
  have := h (by norm_num) ⟨0, Nat.one_pos⟩
  rw [hC] at this
  norm_num at this


lemma rate_mid (t : ℕ) (h1 : 3 ≤ t) (h2 : t ≤ 14) (k : Fin P0.K) :
    P0.rate nl0 m0 ε0 bt t ω0 k = 0 := by
  rw [rate_step _ _ _ _ _ _ t (by omega), step_eq]
  have hl : lD t = 0 := by unfold lD; rw [if_neg (by omega), if_neg (by omega), if_pos h2]
  rw [hl, if_neg (lt_irrefl 0)]
  split_ifs <;> simp

lemma bt_ge (k : Fin P0.K) (s : ℕ) : 1 ≤ bt k s := by
  simp only [bt]; split_ifs <;> omega

lemma rate_b1 (t : ℕ) (h1 : 15 ≤ t) (h2 : t ≤ 20) (k : Fin P0.K) :
    P0.rate nl0 m0 ε0 bt t ω0 k = 1/5 := by
  rw [rate_step _ _ _ _ _ _ t (by omega), step_eq]
  have hl : lD t = 1/2 := by unfold lD; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have hE : P0.prevErrWith bt (fun s => P0.rate nl0 m0 ε0 bt s ω0) t ω0 k = 0 := by
    unfold General.prevErrWith
    refine Finset.sum_eq_zero (fun s hs => ?_)
    simp only [Finset.mem_filter] at hs
    have := bt_ge k s
    have h3 : bt k t = 1 := by simp [bt]; omega
    omega
  rw [if_pos (fun h => absurd h (by omega)), hl, hE]
  norm_num [ε0, nl0, m0]

lemma err_A (s : ℕ) (h1 : 1 ≤ s) (h2 : s ≤ 20) (k : Fin P0.K) :
    P0.D s ω0 k - P0.rate nl0 m0 ε0 bt s ω0 k = (ee s : ℝ) / 350 := by
  rw [D0]
  rcases (show s = 1 ∨ s = 2 ∨ (3 ≤ s ∧ s ≤ 14) ∨ (15 ≤ s ∧ s ≤ 20) by omega) with h | h | h | h
  · subst h; rw [rate1]; norm_num [ee]
  · subst h; rw [rate2]; norm_num [ee]
  · rw [rate_mid s h.1 h.2]
    have : ee s = 0 := by simp [ee]; omega
    rw [this, if_neg (by omega)]; simp
  · rw [rate_b1 s h.1 h.2]
    have : ee s = -70 := by simp [ee]; omega
    rw [this, if_neg (by omega)]; norm_num

lemma sumA : ∑ s ∈ Icc 1 20, (ee s : ℝ) = -168 := by
  rw [← Int.cast_sum]
  have : ∑ s ∈ Icc 1 20, ee s = -168 := by decide
  rw [this]; norm_num

lemma rate_b2 (t : ℕ) (h1 : 21 ≤ t) (h2 : t ≤ 28) (k : Fin P0.K) :
    P0.rate nl0 m0 ε0 bt t ω0 k = 13/50 := by
  rw [rate_step _ _ _ _ _ _ t (by omega), step_eq]
  have hl : lD t = 1/2 := by unfold lD; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have hE : P0.prevErrWith bt (fun s => P0.rate nl0 m0 ε0 bt s ω0) t ω0 k = -12/25 := by
    unfold General.prevErrWith
    have hF : (Icc 1 (t - 1)).filter (fun s => bt k s + 1 = bt k t) = Icc 1 20 := by
      ext s; simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor <;> intro h <;> (unfold bt at *; split_ifs at * <;> omega)
    rw [hF, Finset.sum_congr rfl (fun s hs => err_A s (Finset.mem_Icc.mp hs).1
      (Finset.mem_Icc.mp hs).2 k), ← Finset.sum_div, sumA]
    norm_num
  rw [if_pos (fun h => absurd h (by omega)), hl, hE]
  norm_num [ε0, nl0, m0]

lemma err_all (s : ℕ) (h1 : 1 ≤ s) (h2 : s ≤ 28) (k : Fin P0.K) :
    P0.err nl0 m0 ε0 bt s ω0 k = (ee s : ℝ) / 350 := by
  unfold General.err
  by_cases h : s ≤ 20
  · exact err_A s h1 h k
  · rw [D0, rate_b2 s (by omega) h2]
    by_cases h' : s = 23 ∨ s = 27
    · have : ee s = 259 := by simp [ee]; omega
      rw [this, if_pos (by omega)]; norm_num
    · have : ee s = -91 := by simp [ee]; omega
      rw [this, if_neg (by omega)]; norm_num


lemma rate_vals (t : ℕ) (h1 : 1 ≤ t) (h2 : t ≤ 28) (k : Fin P0.K) :
    0 ≤ P0.rate nl0 m0 ε0 bt t ω0 k ∧ P0.rate nl0 m0 ε0 bt t ω0 k < 1 ∧
      (t = 1 ∨ t = 23 ∨ t = 27 → 0 < P0.rate nl0 m0 ε0 bt t ω0 k) := by
  rcases (show t = 1 ∨ t = 2 ∨ (3 ≤ t ∧ t ≤ 14) ∨ (15 ≤ t ∧ t ≤ 20) ∨ (21 ≤ t ∧ t ≤ 28) by omega)
    with h | h | h | h | h
  · subst h; rw [rate1]; norm_num
  · subst h; rw [rate2]; norm_num
  · rw [rate_mid t h.1 h.2]; refine ⟨le_rfl, by norm_num, fun h' => by omega⟩
  · rw [rate_b1 t h.1 h.2]; refine ⟨by norm_num, by norm_num, fun h' => by omega⟩
  · rw [rate_b2 t h.1 h.2]; norm_num

lemma outcome0 (t : ℕ) : P0.outcome t ω0 = if t = 1 ∨ t = 23 ∨ t = 27 then some ⟨0, Nat.one_pos⟩ else none := by
  unfold General.outcome
  by_cases hb : 1 ≤ t ∧ t ≤ P0.T
  · rw [dif_pos hb]
    simp only [ω0]
    rw [P0_T] at hb
    split_ifs <;> first | rfl | (exfalso; omega)
  · rw [dif_neg hb]; rw [P0_T] at hb
    rw [if_neg (by omega)]

lemma hω : 0 < P0.pathProb nl0 m0 ε0 bt ω0 := by
  unfold General.pathProb
  refine Finset.prod_pos (fun t ht => ?_)
  rw [P0_T, Finset.mem_Icc] at ht
  obtain ⟨r0, r1, r2⟩ := rate_vals t ht.1 ht.2 ⟨0, Nat.one_pos⟩
  rw [outcome0]
  split_ifs with h
  · exact r2 h
  · simp only [General.outcomeProb]
    have hs : ∑ k : Fin P0.K, P0.rate nl0 m0 ε0 bt t ω0 k =
        P0.rate nl0 m0 ε0 bt t ω0 ⟨0, Nat.one_pos⟩ := by
      rw [Fintype.sum_unique]; exact congrArg _ (Subsingleton.elim _ _)
    rw [hs]; linarith

lemma nlMin0 : P0.nlMin nl0 = 14 := by
  simp [General.nlMin, nl0]

lemma epsMin0 : P0.epsMin ε0 = 21/5 := by
  simp [General.epsMin, ε0]

lemma delta0 (k : Fin P0.K) (b : ℕ) : P0.delta nl0 ε0 bt k b = 26/35 := by
  unfold General.delta
  rw [nlMin0, epsMin0]
  have hK : ((P0.K : ℕ) : ℝ) = 1 := by norm_num [P0]
  split_ifs <;> (try rw [hK]) <;> norm_num [ε0]

lemma batch1 (k : Fin P0.K) : P0.batch bt k 1 = Icc 1 20 := by
  ext s; simp only [General.batch, Finset.mem_filter, Finset.mem_Icc, P0_T]
  constructor <;> intro h <;> (unfold bt at *; split_ifs at * <;> omega)

lemma batch2 (k : Fin P0.K) : P0.batch bt k 2 = Icc 21 28 := by
  ext s; simp only [General.batch, Finset.mem_filter, Finset.mem_Icc, P0_T]
  constructor <;> intro h <;> (unfold bt at *; split_ifs at * <;> omega)

lemma hG : P0.inG nl0 m0 ε0 bt B0 (P0.delta nl0 ε0 bt) ω0 := by
  intro k b hb
  have hb' : b = 1 ∨ b = 2 := by simp [B0] at hb; omega
  intro t ht
  rw [delta0]
  rcases hb' with rfl | rfl
  · rw [batch1] at ht ⊢
    have hF : (Icc 1 20).filter (fun s => s ≤ t) = Icc 1 t := by
      ext s; simp only [Finset.mem_filter, Finset.mem_Icc] at ht ⊢; omega
    rw [hF]
    have hI := (Finset.mem_Icc.mp ht)
    rw [Finset.sum_congr rfl (fun s hs => err_all s (Finset.mem_Icc.mp hs).1
      (by have := (Finset.mem_Icc.mp hs).2; omega) k), ← Finset.sum_div, ← Int.cast_sum]
    have key : ∀ t ∈ Finset.Icc 1 20, |∑ s ∈ Finset.Icc 1 t, ee s| < 260 := by decide
    have := key t ht
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 350), div_lt_iff₀ (by norm_num), ← Int.cast_abs]
    have : ((|∑ s ∈ Icc 1 t, ee s| : ℤ) : ℝ) < 260 := by exact_mod_cast this
    linarith
  · rw [batch2] at ht ⊢
    have hF : (Icc 21 28).filter (fun s => s ≤ t) = Icc 21 t := by
      ext s; simp only [Finset.mem_filter, Finset.mem_Icc] at ht ⊢; omega
    rw [hF]
    have hI := (Finset.mem_Icc.mp ht)
    rw [Finset.sum_congr rfl (fun s hs => err_all s (by have := (Finset.mem_Icc.mp hs).1; omega)
      (by have := (Finset.mem_Icc.mp hs).2; omega) k), ← Finset.sum_div, ← Int.cast_sum]
    have key : ∀ t ∈ Finset.Icc 21 28, |∑ s ∈ Finset.Icc 21 t, ee s| < 260 := by decide
    have := key t ht
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 350), div_lt_iff₀ (by norm_num), ← Int.cast_abs]
    have : ((|∑ s ∈ Icc 21 t, ee s| : ℤ) : ℝ) < 260 := by exact_mod_cast this
    linarith


lemma lD_bounds (t : ℕ) : 0 ≤ lD t ∧ lD t ≤ 1 := by
  unfold lD; split_ifs <;> norm_num

lemma aa_bounds (t : ℕ) : 0 < aa t ∧ aa t < 1 := by
  unfold aa; split_ifs <;> norm_num

lemma lD_pos_iff (t : ℕ) : 0 < lD t ↔ (t = 1 ∨ t = 2 ∨ 15 ≤ t) := by
  unfold lD; split_ifs <;> norm_num <;> omega

lemma sum14 : ∑ s ∈ Icc 1 14, lD s = 1 := by
  have h : Icc 1 14 = insert 1 (insert 2 (Icc 3 14)) := by
    ext s; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  rw [h, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  rw [Finset.sum_eq_zero (fun s hs => by
    have := Finset.mem_Icc.mp hs
    unfold lD; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)])]
  norm_num [lD]

lemma window_sub (k : Fin P0.K) (t : ℕ) (ht : t ≤ 28) : P0.window k t ⊆ Icc 1 14 := by
  intro s hs
  unfold General.window at hs
  rw [Finset.mem_filter] at hs
  simp only [Finset.mem_Icc, P0_T, P0_l, P0_n] at hs ⊢
  omega

lemma window28 (k : Fin P0.K) : P0.window k 28 = Icc 1 14 := by
  ext s
  unfold General.window
  rw [Finset.mem_filter]
  simp only [Finset.mem_Icc, P0_T, P0_l, P0_n]
  omega

lemma sum_unique_K (f : Fin P0.K → ℝ) : ∑ k, f k = f ⟨0, Nat.one_pos⟩ := by
  rw [Fintype.sum_unique]; exact congrArg _ (Subsingleton.elim _ _)

lemma omega_iff (x : Fin P0.K → ℝ) : x ∈ P0.Omega ↔ 0 ≤ x ⟨0, Nat.one_pos⟩ ∧ x ⟨0, Nat.one_pos⟩ ≤ 1 := by
  simp only [General.Omega, Set.mem_ofPred_eq, P0_lamU]
  constructor
  · intro h; exact h _
  · intro h k; obtain rfl : k = ⟨0, Nat.one_pos⟩ := Subsingleton.elim _ _; exact h

lemma facts : P0.ModelFacts where
  one_le_I := le_rfl
  one_le_K := le_rfl
  one_le_T := by norm_num
  one_le_n := fun k => by simp
  n_dvd_T := fun k => by simp
  order_i := fun k k' _ => by simp
  order_ii := fun k k' _ _ => by simp
  A_le_one := fun i k => by simp
  A_col := fun k => ⟨⟨0, Nat.one_pos⟩, rfl⟩
  one_le_C := fun i => by simp
  lamU_pos := by simp
  lamU_le_one := by simp
  K_mul_lamU_le_one := by norm_num [P0]

lemma feas : P0.DETHFeasible P0.lamD := by
  refine ⟨fun t _ => ?_, fun t ht i => ?_⟩
  · rw [omega_iff]; exact lD_bounds t
  · rw [P0_T, Finset.mem_Icc] at ht
    rw [sum_unique_K]
    simp only [P0_A, P0_C, P0_lamD, Nat.cast_one, one_mul]
    calc ∑ s ∈ P0.window ⟨0, Nat.one_pos⟩ t, lD s ≤ ∑ s ∈ Icc 1 14, lD s :=
          Finset.sum_le_sum_of_subset_of_nonneg (window_sub _ t ht.2)
            (fun s _ _ => (lD_bounds s).1)
      _ = 1 := sum14

lemma term_le (t : ℕ) (ht : 1 ≤ t) (y : ℝ) (hy : 0 ≤ y) :
    -(y - aa t) ^ 2 ≤ -(lD t - aa t) ^ 2 + (if t ≤ 14 then 3/5 * (y - lD t) else 0) := by
  rcases (show t = 1 ∨ t = 2 ∨ (3 ≤ t ∧ t ≤ 14) ∨ 15 ≤ t by omega) with h | h | h | h
  · subst h; norm_num [lD, aa]; nlinarith [sq_nonneg (y - 29/50)]
  · subst h; norm_num [lD, aa]; nlinarith [sq_nonneg (y - 21/50)]
  · have h1 : lD t = 0 := by unfold lD; rw [if_neg (by omega), if_neg (by omega), if_pos h.2]
    have h2 : aa t = 1/10 := by unfold aa; rw [if_neg (by omega), if_neg (by omega), if_pos h.2]
    rw [h1, h2, if_pos h.2]; nlinarith [sq_nonneg y]
  · have h1 : lD t = 1/2 := by unfold lD; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have h2 : aa t = 1/2 := by unfold aa; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    rw [h1, h2, if_neg (by omega)]; nlinarith [sq_nonneg (y - 1/2)]

lemma opt : P0.IsOptDETH P0.lamD := by
  refine ⟨feas, fun lam' hf => ?_⟩
  set y : ℕ → ℝ := fun t => lam' t ⟨0, Nat.one_pos⟩ with hy
  have hy0 : ∀ t ∈ Icc 1 P0.T, 0 ≤ y t := fun t ht => ((omega_iff _).mp (hf.1 t ht)).1
  have hsum : ∑ s ∈ Icc 1 14, y s ≤ 1 := by
    have := hf.2 28 (by simp) ⟨0, Nat.one_pos⟩
    rw [sum_unique_K, window28] at this
    simp only [P0_A, P0_C, Nat.cast_one, one_mul] at this; exact this
  unfold General.detValue
  calc ∑ t ∈ Icc 1 P0.T, P0.r t (lam' t)
      ≤ ∑ t ∈ Icc 1 P0.T, (P0.r t (P0.lamD t) + (if t ≤ 14 then 3/5 * (y t - lD t) else 0)) := by
        refine Finset.sum_le_sum (fun t ht => ?_)
        rw [P0_r, P0_r]
        exact term_le t (Finset.mem_Icc.mp ht).1 (y t) (hy0 t ht)
    _ = ∑ t ∈ Icc 1 P0.T, P0.r t (P0.lamD t) + 3/5 * (∑ s ∈ Icc 1 14, y s - 1) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter]
        congr 1
        have hF : (Icc 1 P0.T).filter (fun t => t ≤ 14) = Icc 1 14 := by
          ext s; simp only [Finset.mem_filter, Finset.mem_Icc, P0_T]; omega
        rw [hF, ← Finset.mul_sum, Finset.sum_sub_distrib, sum14]
    _ ≤ ∑ t ∈ Icc 1 P0.T, P0.r t (P0.lamD t) := by linarith

lemma wlog0 : P0.DetWLOG := by
  intro t _ k
  simp only [P0_lamD, P0_lamU]
  unfold lD; split_ifs <;> norm_num

lemma a4 : P0.A4 1 := by
  intro t _
  have hc := aa_bounds t
  refine ⟨⟨?_, ?_⟩, ?_, ⟨fun _ => aa t, fun _ => hc, ?_⟩⟩
  · intro x hx z hz a b ha hb hab
    rw [omega_iff] at hx hz ⊢
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    constructor <;> nlinarith
  · intro x hx z hz hne a b ha hb hab
    rw [P0_r, P0_r, P0_r]
    have hne' : x ⟨0, Nat.one_pos⟩ ≠ z ⟨0, Nat.one_pos⟩ := by
      intro h; apply hne; funext k
      obtain rfl : k = ⟨0, Nat.one_pos⟩ := Subsingleton.elim _ _; exact h
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hb' : b = 1 - a := by linarith
    subst hb'
    have hp := sq_pos_of_ne_zero (sub_ne_zero.mpr hne')
    have hab' : 0 < a * (1 - a) := mul_pos ha hb
    nlinarith [mul_pos hab' hp]
  · intro x hx
    rw [omega_iff] at hx
    rw [P0_r, abs_neg, abs_of_nonneg (sq_nonneg _)]
    nlinarith
  · intro x _
    rw [P0_r, P0_r]; simp only [sub_self]; nlinarith [sq_nonneg (x ⟨0, Nat.one_pos⟩ - aa t)]


def e0 : Fin P0.K := ⟨0, Nat.one_pos⟩
noncomputable def L0 : (Fin P0.K → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj e0

lemma r_eq (t : ℕ) : P0.r t = fun y : Fin P0.K → ℝ => -(y e0 - aa t) ^ 2 := by
  funext y; rw [P0_r]; rfl

lemma hasD1 (c : ℝ) (x : Fin P0.K → ℝ) :
    HasFDerivAt (fun y : Fin P0.K → ℝ => -(y e0 - c) ^ 2) ((-(2 * (x e0 - c))) • L0) x := by
  have h1 : HasFDerivAt (fun y : Fin P0.K → ℝ => y e0 - c) L0 x := (L0.hasFDerivAt).sub_const c
  have h2 := (h1.pow 2).neg
  have hf : (fun y : Fin P0.K → ℝ => -(y e0 - c) ^ 2) = -(fun y => (y e0 - c) ^ 2) := by
    funext y; simp
  rw [hf]
  refine h2.congr_fderiv ?_
  ext v; simp

lemma fd1 (c : ℝ) : fderiv ℝ (fun y : Fin P0.K → ℝ => -(y e0 - c) ^ 2) =
    fun x => (-(2 * (x e0 - c))) • L0 := by
  funext x; exact (hasD1 c x).fderiv

lemma hasD2 (c : ℝ) (x : Fin P0.K → ℝ) :
    HasFDerivAt (fun x : Fin P0.K → ℝ => (-(2 * (x e0 - c))) • L0) ((-(2:ℝ) • L0).smulRight L0) x := by
  have hg : HasFDerivAt (fun x : Fin P0.K → ℝ => -(2 * (x e0 - c))) (-(2:ℝ) • L0) x := by
    have h1 : HasFDerivAt (fun y : Fin P0.K → ℝ => y e0 - c) L0 x := (L0.hasFDerivAt).sub_const c
    have h2 := (h1.const_mul 2).neg
    have hf : (fun y : Fin P0.K → ℝ => -(2 * (y e0 - c))) = -(fun y => 2 * (y e0 - c)) := by
      funext y; simp
    rw [hf]
    refine h2.congr_fderiv ?_
    ext v; simp
  exact hg.smul_const L0

lemma box (t : ℕ) (h1 : 1 ≤ t) (h2 : t ≤ 28) (z : ℝ) (hz : lD t - 2/5 ≤ z ∧ z ≤ lD t + 2/5) :
    |z - aa t| ≤ 1 := by
  rw [abs_le]
  unfold lD aa at *
  split_ifs at * <;> constructor <;> linarith [hz.1, hz.2]

lemma a5 : P0.A5 (2/5) (2/5) 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · intro t _ k h1 h2
    simp only [P0_lamD, P0_lamU] at *
    unfold lD at *
    split_ifs at * <;> norm_num at *
  · intro t ht x hx
    rw [P0_T, Finset.mem_Icc] at ht
    rw [r_eq, fd1]
    refine ⟨(hasD1 _ x).differentiableAt, (hasD2 _ x).differentiableAt, ?_, ?_⟩
    · intro k
      obtain rfl : k = e0 := Subsingleton.elim _ _
      simp only [ContinuousLinearMap.smul_apply, L0, ContinuousLinearMap.proj_apply,
        Pi.single_eq_same, smul_eq_mul, mul_one, abs_neg, abs_mul]
      have := box t ht.1 ht.2 (x e0) (by simpa using hx e0)
      rw [abs_two]; linarith
    · intro v
      rw [(hasD2 _ x).fderiv, sum_unique_K]
      simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply, L0,
        ContinuousLinearMap.proj_apply, smul_eq_mul]
      have : v e0 = v ⟨0, Nat.one_pos⟩ := rfl
      rw [this]
      rw [show -2 * v ⟨0, Nat.one_pos⟩ * v ⟨0, Nat.one_pos⟩ = -(2 * v ⟨0, Nat.one_pos⟩ ^ 2) by ring,
        abs_neg, abs_of_nonneg (by positivity)]

lemma nbar : P0.IsNbarK nl0 := by
  intro k
  have hS : P0.cycleStarts k = {1} := by
    simp [General.cycleStarts]
  have hcnt : P0.cycleCount k 1 = 14 := by
    unfold General.cycleCount
    rw [Finset.filter_true_of_mem (fun s hs => by
      simp only [Finset.mem_Icc, P0_l, P0_n] at hs
      rw [P0_lamD]; exact (lD_pos_iff s).mpr (by omega))]
    simp
  have hsum : 0 < P0.cycleSum k 1 := by
    unfold General.cycleSum
    simp only [P0_l, P0_n, P0_lamD]
    exact Finset.sum_pos (fun s hs => (lD_pos_iff s).mpr (by
      have := Finset.mem_Icc.mp hs; omega)) ⟨15, by simp⟩
  rw [hS]
  refine ⟨fun t ht _ => ?_, ⟨1, by simp, hsum, hcnt⟩⟩
  rw [Finset.mem_singleton] at ht; subst ht; rw [hcnt]; rfl

lemma hst : P0.Standing 1 2 (2/5) (2/5) nl0 := ⟨facts, opt, wlog0, a4, a5, nbar⟩

lemma hbat : P0.BatchesValid m0 bt B0 := by
  intro k
  refine ⟨rfl, fun t _ _ => ?_, rfl, fun b hb => ?_⟩
  · simp only [bt]; split_ifs <;> omega
  · have hb' : b = 1 ∨ b = 2 := by simp [B0] at hb; omega
    rw [Finset.filter_congr (q := fun t => bt k t = b ∧ (t = 1 ∨ t = 2 ∨ 15 ≤ t))
      (fun t _ => by rw [P0_lamD, lD_pos_iff])]
    rcases hb' with rfl | rfl <;> rfl

lemma hm : ∀ k, 1 ≤ m0 k ∧ m0 k ≤ nl0 k := fun k => ⟨by simp [m0], by simp [m0, nl0]⟩

lemma hε : ∀ k, ε0 k ≤ (nl0 k : ℝ) *
      min 1 ((1 + 4 * (m0 k : ℝ) * min (2/5 : ℝ) (2/5)) / ((nl0 k : ℝ) + 4 * (m0 k : ℝ))) := by
  intro k; norm_num [ε0, nl0, m0]

end EC22Counter

end ReusablePricing.DPCB

open Finset ReusablePricing.DPCB ReusablePricing.DPCB.General ReusablePricing.DPCB.EC22Counter in
theorem solution : ¬ (∀ (P : General) (R Ψ φL φU : ℝ) (nl m : Fin P.K → ℕ) (ε : Fin P.K → ℝ)
    (β : Fin P.K → ℕ → ℕ) (B : Fin P.K → ℕ),
    P.Standing R Ψ φL φU nl → P.BatchesValid m β B →
    (∀ k, 1 ≤ m k ∧ m k ≤ nl k) →
    (∀ k, ε k ≤ (nl k : ℝ) *
      min 1 ((1 + 4 * (m k : ℝ) * min φL φU) / ((nl k : ℝ) + 4 * (m k : ℝ)))) →
    ∀ (ω : P.Path), 0 < P.pathProb nl m ε β ω →
    P.inG nl m ε β B (P.delta nl ε β) ω →
    ∀ t ∈ Icc 1 P.T,
      (∀ i, 1 ≤ P.Ccur t ω i) ∧
      ∀ k, 0 < P.lamD t k → P.lamD t k < P.lamU →
        0 < P.lamD t k - ε k / (nl k : ℝ) - P.prevErr nl m ε β t ω k / (m k : ℝ) ∧
        P.lamD t k - ε k / (nl k : ℝ) - P.prevErr nl m ε β t ω k / (m k : ℝ) < P.lamU) := by
  intro H
  have h := (H P0 1 2 (2/5) (2/5) nl0 m0 ε0 bt B0 hst hbat hm hε ω0 hω hG 15 (by simp)).1
    ⟨0, Nat.one_pos⟩
  have hC : P0.Ccur 15 ω0 ⟨0, Nat.one_pos⟩ = 0 := by
    unfold General.Ccur General.Ctil
    rw [sum_unique_K]
    have hF : (Icc 1 (15 - 1)).filter (fun v => v + P0.ℓ ⟨0, Nat.one_pos⟩ ≤ 15 ∧
        15 < v + P0.ℓ ⟨0, Nat.one_pos⟩ + P0.n ⟨0, Nat.one_pos⟩) = {1} := by
      ext v; rw [Finset.mem_filter]; simp only [Finset.mem_Icc, Finset.mem_singleton, P0_l, P0_n]
      omega
    rw [hF, Finset.sum_singleton, D0]
    norm_num
  rw [hC] at h
  norm_num at h


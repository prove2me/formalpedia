-- Prove2me | solution 1 for AvgCaseTI.theorem_6_5
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:17:32.008796+00:00
-- url     : https://prove2.me/submissions/1086bf0b-c984-4d8e-b2ae-a94f39616d79

import Mathlib
import Definitions.hex_82.hex_f0.Def_AvgCaseTI_selfDualProb

set_option autoImplicit false

open AvgCaseTI
open Filter Topology

namespace P2M_35757bab

open Matrix Finset

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- The kernel of a nonzero linear functional has `|V| / |K|` elements. -/
lemma card_ker_mul_card {V : Type*} [AddCommGroup V] [Module K V] [Fintype V]
    (L : V →ₗ[K] K) (hL : ∃ v, L v ≠ 0) (p : V → Prop) [DecidablePred p]
    (hp : ∀ x, p x ↔ L x = 0) :
    (univ.filter p).card * Fintype.card K = Fintype.card V := by
  obtain ⟨w, hw⟩ := hL
  obtain ⟨v0, hLv0⟩ : ∃ v0 : V, L v0 = 1 := ⟨(L w)⁻¹ • w, by simp [inv_mul_cancel₀ hw]⟩
  rw [← Fintype.card_coe, ← Fintype.card_prod]
  refine Fintype.card_congr ?_
  exact {
    toFun := fun x => x.1.1 + x.2 • v0
    invFun := fun x => (⟨x - (L x) • v0, by simp [hp, hLv0]⟩, L x)
    left_inv := by
      rintro ⟨⟨y, hy⟩, t⟩
      simp only [mem_filter, mem_univ, true_and, hp] at hy
      ext <;> simp [hy, hLv0]
    right_inv := by
      intro x
      simp }

lemma trace_sq_sub (n : ℕ) (A B : Mat K n) :
    trace (A * A) - trace (B * B) = trace ((A - B) * (A + B)) := by
  rw [sub_mul, mul_add, mul_add, trace_sub, trace_add, trace_add, trace_mul_comm B A]
  ring

lemma half_smul_two (h2 : (2 : K) ≠ 0) {V : Type*} [AddCommGroup V] [Module K V] (A : V) :
    (2 : K)⁻¹ • (A + A) = A := by
  rw [← two_smul K A, smul_smul, inv_mul_cancel₀ h2, one_smul]

lemma energy (n : ℕ) (h2 : (2 : K) ≠ 0) :
    (univ.filter (fun p : Mat K n × Mat K n => trace (p.1 * p.1) = trace (p.2 * p.2))).card
        * Fintype.card K + Fintype.card (Mat K n)
      = Fintype.card (Mat K n) * Fintype.card K
          + Fintype.card (Mat K n) * Fintype.card (Mat K n) := by
  have e1 : ∀ A B : Mat K n, (2 : K)⁻¹ • (A + B) - (2 : K)⁻¹ • (B - A) = A := by
    intro A B
    rw [← smul_sub, show A + B - (B - A) = A + A by abel, half_smul_two h2]
  have e2 : ∀ A B : Mat K n, (2 : K)⁻¹ • (A + B) + (2 : K)⁻¹ • (B - A) = B := by
    intro A B
    rw [← smul_add, show A + B + (B - A) = B + B by abel, half_smul_two h2]
  have e3 : ∀ A B : Mat K n, (2 : K)⁻¹ • (A - B + (A + B)) = A := by
    intro A B
    rw [show A - B + (A + B) = A + A by abel, half_smul_two h2]
  have e4 : ∀ A B : Mat K n, (2 : K)⁻¹ • (A + B - (A - B)) = B := by
    intro A B
    rw [show A + B - (A - B) = B + B by abel, half_smul_two h2]
  have h1 : (univ.filter
        (fun p : Mat K n × Mat K n => trace (p.1 * p.1) = trace (p.2 * p.2))).card
      = (univ.filter (fun p : Mat K n × Mat K n => trace (p.1 * p.2) = 0)).card := by
    apply Finset.card_nbij' (fun p => (p.1 - p.2, p.1 + p.2))
      (fun p => ((2 : K)⁻¹ • (p.1 + p.2), (2 : K)⁻¹ • (p.2 - p.1)))
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rw [← trace_sq_sub, hp, sub_self]
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rw [← sub_eq_zero, trace_sq_sub, e1, e2]
      exact hp
    · intro p _
      exact Prod.ext (e3 _ _) (e4 _ _)
    · intro p _
      exact Prod.ext (e1 _ _) (e2 _ _)
  have h3 : (univ.filter (fun p : Mat K n × Mat K n => trace (p.1 * p.2) = 0)).card
      = ∑ U : Mat K n, (univ.filter (fun W : Mat K n => trace (U * W) = 0)).card := by
    rw [card_filter, Fintype.sum_prod_type]
    simp only [card_filter]
  have h4 : ∀ U : Mat K n, U ≠ 0 →
      (univ.filter (fun W : Mat K n => trace (U * W) = 0)).card * Fintype.card K
        = Fintype.card (Mat K n) := by
    intro U hU
    obtain ⟨i, j, hij⟩ : ∃ i j, U i j ≠ 0 := by
      by_contra h
      push_neg at h
      exact hU (Matrix.ext h)
    exact card_ker_mul_card ((traceLinearMap (Fin n) K K).comp (LinearMap.mulLeft K U))
      ⟨single j i 1, by simp [trace_mul_single, hij]⟩ (fun W => trace (U * W) = 0)
      (fun W => by simp)
  have h5 : (univ.filter (fun W : Mat K n => trace ((0 : Mat K n) * W) = 0)).card
      = Fintype.card (Mat K n) := by
    simp
  have hsplit : (∑ U : Mat K n, (univ.filter (fun W : Mat K n => trace (U * W) = 0)).card)
      = Fintype.card (Mat K n) + ∑ U ∈ univ.erase (0 : Mat K n),
          (univ.filter (fun W : Mat K n => trace (U * W) = 0)).card := by
    rw [← Finset.add_sum_erase _ _ (mem_univ (0 : Mat K n)), h5]
  have hrest : (∑ U ∈ univ.erase (0 : Mat K n),
        (univ.filter (fun W : Mat K n => trace (U * W) = 0)).card) * Fintype.card K
      = (Fintype.card (Mat K n) - 1) * Fintype.card (Mat K n) := by
    rw [Finset.sum_mul, Finset.sum_congr rfl (fun U hU => h4 U (Finset.ne_of_mem_erase hU)),
      sum_const, card_erase_of_mem (mem_univ _), card_univ, smul_eq_mul]
  rw [h1, h3, hsplit, add_mul, hrest]
  have hM : 1 ≤ Fintype.card (Mat K n) := Fintype.card_pos
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card (Mat K n) = k + 1 := ⟨Fintype.card (Mat K n) - 1, by omega⟩
  rw [hk, Nat.add_sub_cancel]
  ring

lemma sum_fiber (n : ℕ) (f : Mat K n → K) :
    ∑ c : K, ((univ.filter (fun A => f A = c)).card : ℝ) = Fintype.card (Mat K n) := by
  rw [← Nat.cast_sum, ← card_eq_sum_card_fiberwise (f := f) (s := univ) (t := univ)
    (fun _ _ => by simp), card_univ]

lemma sum_fiber_sq (n : ℕ) (f : Mat K n → K) :
    ∑ c : K, ((univ.filter (fun A => f A = c)).card : ℝ) ^ 2
      = (univ.filter (fun p : Mat K n × Mat K n => f p.1 = f p.2)).card := by
  rw [card_eq_sum_card_fiberwise (f := fun p : Mat K n × Mat K n => f p.1)
    (s := univ.filter (fun p : Mat K n × Mat K n => f p.1 = f p.2)) (t := univ)
    (fun _ _ => by simp)]
  push_cast
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [sq, ← Nat.cast_mul, ← card_product]
  congr 2
  ext ⟨A, B⟩
  simp only [mem_filter, mem_univ, true_and, mem_product]
  constructor <;> rintro ⟨h1, h2⟩ <;>
    first
      | exact ⟨h1.trans h2.symm, h1⟩
      | exact ⟨h2, h1 ▸ h2⟩

omit [DecidableEq K] in
lemma core_odd_aux (q M E : ℝ) (N : K → ℝ) (hq : (Fintype.card K : ℝ) = q) (hq1 : 1 < q)
    (hsum : ∑ c, N c = M) (hsq : ∑ c, N c ^ 2 = E) (hE : E * q + M = M * q + M * M) :
    (N 0 - M / q) ^ 2 ≤ (q - 1) ^ 2 * M / q ^ 2 := by
  classical
  have hqpos : 0 < q := by linarith
  obtain ⟨d, hd⟩ : ∃ d : K → ℝ, d = fun c => q * N c - M := ⟨_, rfl⟩
  have hd_sum : ∑ c, d c = 0 := by
    simp only [hd]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, sum_const, card_univ, nsmul_eq_mul, hq]
    ring
  have hd_sq : ∑ c, d c ^ 2 = q * M * (q - 1) := by
    have hexp : ∀ c, d c ^ 2 = q ^ 2 * N c ^ 2 - 2 * q * M * N c + M ^ 2 := by
      intro c
      simp only [hd]
      ring
    simp_rw [hexp]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsq,
      hsum, sum_const, card_univ, nsmul_eq_mul, hq]
    linear_combination q * hE
  rw [← Finset.add_sum_erase _ _ (mem_univ (0 : K))] at hd_sum hd_sq
  have cs := sq_sum_le_card_mul_sum_sq (s := univ.erase (0 : K)) (f := d)
  have hcard : ((univ.erase (0 : K)).card : ℝ) = q - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Nat.cast_pred Fintype.card_pos, hq]
  rw [hcard] at cs
  have e1 : ∑ c ∈ univ.erase (0 : K), d c = -(d 0) := by linarith
  have e2 : ∑ c ∈ univ.erase (0 : K), d c ^ 2 = q * M * (q - 1) - d 0 ^ 2 := by linarith
  rw [e1, e2, neg_sq] at cs
  have key : d 0 ^ 2 ≤ (q - 1) ^ 2 * M := by
    have : q * d 0 ^ 2 ≤ q * ((q - 1) ^ 2 * M) := by linarith
    exact le_of_mul_le_mul_left this hqpos
  have hN0 : N 0 - M / q = d 0 / q := by
    simp only [hd]
    rw [sub_div, mul_div_cancel_left₀ _ hqpos.ne']
  rw [hN0, div_pow]
  exact div_le_div_of_nonneg_right key (by positivity)

lemma core_odd (n : ℕ) (h2 : (2 : K) ≠ 0) :
    (((univ.filter (fun A : Mat K n => trace (A * A) = 0)).card : ℝ)
        - (Fintype.card (Mat K n) : ℝ) / Fintype.card K) ^ 2
      ≤ ((Fintype.card K : ℝ) - 1) ^ 2 * Fintype.card (Mat K n) / (Fintype.card K : ℝ) ^ 2 := by
  have hE := energy n h2
  refine core_odd_aux (Fintype.card K : ℝ) (Fintype.card (Mat K n) : ℝ)
    ((univ.filter (fun p : Mat K n × Mat K n => trace (p.1 * p.1) = trace (p.2 * p.2))).card : ℝ)
    (fun c => ((univ.filter (fun A : Mat K n => trace (A * A) = c)).card : ℝ)) rfl
    (by exact_mod_cast Fintype.one_lt_card) (sum_fiber n (fun A : Mat K n => trace (A * A)))
    (sum_fiber_sq n (fun A : Mat K n => trace (A * A))) ?_
  exact_mod_cast hE

lemma trace_mul_self_of_two_eq_zero (n : ℕ) (h2 : (2 : K) = 0) (A : Mat K n) :
    trace (A * A) = trace A ^ 2 := by
  have key : ∑ p ∈ (univ : Finset (Fin n × Fin n)),
      (A p.1 p.2 * A p.2 p.1 - A p.1 p.1 * A p.2 p.2) = 0 := by
    refine Finset.sum_involution (fun p _ => (p.2, p.1)) ?_ ?_ (fun _ _ => mem_univ _)
      (fun _ _ => rfl)
    · intro p _
      dsimp only
      linear_combination (A p.1 p.2 * A p.2 p.1 - A p.1 p.1 * A p.2 p.2) * h2
    · intro p _ hp heq
      apply hp
      have h' : p.2 = p.1 := congrArg Prod.fst heq
      rw [h']
      ring
  rw [Finset.sum_sub_distrib, sub_eq_zero, ← Finset.univ_product_univ, Finset.sum_product,
    Finset.sum_product] at key
  rw [trace, trace, sq, Finset.sum_mul_sum]
  simp only [Matrix.diag, mul_apply]
  exact key

lemma core_two (n : ℕ) (hn : 0 < n) (h2 : (2 : K) = 0) :
    (univ.filter (fun A : Mat K n => trace (A * A) = 0)).card * Fintype.card K
      = Fintype.card (Mat K n) :=
  card_ker_mul_card (traceLinearMap (Fin n) K K) ⟨single ⟨0, hn⟩ ⟨0, hn⟩ 1, by simp⟩
    (fun A : Mat K n => trace (A * A) = 0)
    (fun A => by simp [trace_mul_self_of_two_eq_zero n h2 A])

end P2M_35757bab

open P2M_35757bab in
theorem solution {K : Type*} [Field K] [Fintype K] {q : ℕ} (hq : Fintype.card K = q) :
    Tendsto (selfDualProb K) atTop (𝓝 (1 / (q : ℝ))) ∧
    ∀ n : ℕ, |1 / (q : ℝ) - selfDualProb K n| ≤
      ((q : ℝ) - 1) * (q : ℝ) ^ (-(n : ℝ) ^ 2 / 2 - 1) := by
  classical
  subst hq
  have hq1 : (1 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.one_lt_card
  have hq0 : (0 : ℝ) < Fintype.card K := by linarith
  have bound : ∀ n : ℕ, |1 / (Fintype.card K : ℝ) - selfDualProb K n| ≤
      ((Fintype.card K : ℝ) - 1) * (Fintype.card K : ℝ) ^ (-(n : ℝ) ^ 2 / 2 - 1) := by
    intro n
    have hcardM : Fintype.card (Mat K n) = Fintype.card K ^ (n * n) := by
      have h' : Fintype.card (Mat K n) = Fintype.card (Fin n → Fin n → K) := rfl
      rw [h', Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, ← pow_mul]
    have hsd : selfDualProb K n =
        ((Finset.univ.filter (fun A : Mat K n => Matrix.trace (A * A) = 0)).card : ℝ)
          / (Fintype.card (Mat K n) : ℝ) := by
      unfold selfDualProb
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
      rfl
    have core : (((Finset.univ.filter (fun A : Mat K n => Matrix.trace (A * A) = 0)).card : ℝ)
        - (Fintype.card (Mat K n) : ℝ) / Fintype.card K) ^ 2
          ≤ ((Fintype.card K : ℝ) - 1) ^ 2 * Fintype.card (Mat K n) / (Fintype.card K : ℝ) ^ 2 := by
      by_cases h2 : (2 : K) = 0
      · rcases Nat.eq_zero_or_pos n with hn | hn
        · subst hn
          have hfil : Finset.univ.filter (fun A : Mat K 0 => Matrix.trace (A * A) = 0)
              = Finset.univ := by
            apply Finset.filter_true_of_mem
            intro A _
            simp [Matrix.trace]
          have hM1 : Fintype.card (Mat K 0) = 1 := by rw [hcardM]; simp
          rw [hfil, Finset.card_univ, hM1]
          have e : ((1 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) / (Fintype.card K : ℝ)
              = ((Fintype.card K : ℝ) - 1) / (Fintype.card K : ℝ) := by
            rw [Nat.cast_one, sub_div, div_self hq0.ne']
          rw [e, div_pow, Nat.cast_one, mul_one]
        · have h := core_two n hn h2
          have hN : ((Finset.univ.filter (fun A : Mat K n => Matrix.trace (A * A) = 0)).card : ℝ)
              = (Fintype.card (Mat K n) : ℝ) / Fintype.card K := by
            rw [eq_div_iff hq0.ne']
            exact_mod_cast h
          rw [hN, sub_self, zero_pow two_ne_zero]
          positivity
      · exact core_odd n h2
    rw [hsd]
    generalize hN0 : ((Finset.univ.filter (fun A : Mat K n => Matrix.trace (A * A) = 0)).card : ℝ)
      = N0 at core ⊢
    generalize hMg : (Fintype.card (Mat K n) : ℝ) = M at core ⊢
    generalize hqg : (Fintype.card K : ℝ) = q at core hq0 hq1 ⊢
    have hMq : M = q ^ (n * n) := by
      rw [← hMg, ← hqg, hcardM, Nat.cast_pow]
    have hMpos : 0 < M := by
      rw [hMq]; positivity
    -- the real power
    obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = q ^ ((n : ℝ) ^ 2 / 2) := ⟨_, rfl⟩
    have hspos : 0 < s := by rw [hsdef]; exact Real.rpow_pos_of_pos hq0 _
    have hs2 : s ^ 2 = M := by
      rw [hMq, hsdef, ← Real.rpow_mul_natCast hq0.le]
      have e : (n : ℝ) ^ 2 / 2 * ((2 : ℕ) : ℝ) = ((n * n : ℕ) : ℝ) := by push_cast; ring
      rw [e, Real.rpow_natCast]
    have hrp : q ^ (-(n : ℝ) ^ 2 / 2 - 1) = 1 / (q * s) := by
      rw [show -(n : ℝ) ^ 2 / 2 - 1 = -((n : ℝ) ^ 2 / 2 + 1) by ring, Real.rpow_neg hq0.le,
        Real.rpow_add hq0, Real.rpow_one, ← hsdef, one_div, mul_comm]
    rw [hrp]
    have hb : 0 ≤ (q - 1) * s / q := div_nonneg (mul_nonneg (by linarith) hspos.le) hq0.le
    have habs : |N0 - M / q| ≤ (q - 1) * s / q := by
      refine abs_le_of_sq_le_sq ?_ hb
      calc (N0 - M / q) ^ 2 ≤ (q - 1) ^ 2 * M / q ^ 2 := core
        _ = ((q - 1) * s / q) ^ 2 := by rw [← hs2]; ring
    have e1 : 1 / q - N0 / M = -(N0 - M / q) / M := by
      rw [neg_sub, sub_div, div_div, mul_comm q M, ← div_div, div_self hMpos.ne']
    rw [e1, abs_div, abs_neg, abs_of_pos hMpos, div_le_iff₀ hMpos]
    calc |N0 - M / q| ≤ (q - 1) * s / q := habs
      _ = (q - 1) * (1 / (q * s)) * M := by
        rw [← hs2]
        have e2 : (q - 1) * (1 / (q * s)) * s ^ 2 = ((q - 1) * s) * s / (q * s) := by ring
        rw [e2, mul_div_mul_right _ _ hspos.ne']
  refine ⟨?_, bound⟩
  have h1 : Tendsto (fun n : ℕ => -(n : ℝ) ^ 2 / 2 - 1) atTop atBot := by
    rw [tendsto_atBot]
    intro b
    rw [eventually_atTop]
    refine ⟨⌈|b|⌉₊, fun n hn => ?_⟩
    have h1 : |b| ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    have h2 : -b ≤ |b| := neg_le_abs b
    nlinarith [sq_nonneg ((n : ℝ) - 1)]
  have hlim : Tendsto (fun n : ℕ => ((Fintype.card K : ℝ) - 1) *
      (Fintype.card K : ℝ) ^ (-(n : ℝ) ^ 2 / 2 - 1)) atTop (𝓝 0) := by
    have h2 := (tendsto_rpow_atBot_of_base_gt_one _ hq1).comp h1
    have h3 := h2.const_mul ((Fintype.card K : ℝ) - 1)
    simpa [Function.comp_def] using h3
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hlim
  rw [Real.norm_eq_abs, abs_sub_comm]
  exact bound n

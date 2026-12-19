-- Prove2me | solution 1 for SelDisclosure.finite_concentration
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:33:08.005834+00:00
-- url     : https://prove2.me/submissions/ddce3618-c1b6-4195-85a0-e2eac7091491

import Mathlib
import Definitions.hex_92.hex_ac.Def_SelDisclosure_finWeight

open Finset

namespace CONC
open SelDisclosure

variable {J : ℕ} {D : Type*} [Fintype D] [DecidableEq D]

lemma filter_eq_piAntidiag {N n : ℕ} (hn : n ≤ N) :
    (countTypes D N).filter (fun c => ∑ d, c d = n) = piAntidiag univ n := by
  ext c
  simp only [countTypes, mem_filter, Fintype.mem_piFinset, mem_range, mem_piAntidiag,
    mem_univ, implies_true, and_true]
  constructor
  · rintro ⟨⟨-, -⟩, h⟩; exact h
  · intro h
    refine ⟨⟨fun d => ?_, h ▸ hn⟩, h⟩
    have : c d ≤ univ.sum c := single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (mem_univ d)
    omega

/-- The multinomial weights of `n` draws from `f_k` sum to one. -/
lemma multinom_sum (G : Game J D) (k : Fin J) (n : ℕ) :
    ∑ c ∈ piAntidiag (univ : Finset D) n,
      (Nat.multinomial univ c : ℝ) * ∏ d, G.f k d ^ c d = 1 := by
  rw [← sum_pow_eq_sum_piAntidiag, G.f_sum, one_pow]

/-- Exponentially tilted multinomial sum. -/
lemma multinom_tilt (G : Game J D) (k : Fin J) (n : ℕ) (d₀ : D) (s : ℝ) :
    ∑ c ∈ piAntidiag (univ : Finset D) n,
      (Nat.multinomial univ c : ℝ) * (∏ d, G.f k d ^ c d) * Real.exp (s * c d₀) =
      (1 + G.f k d₀ * (Real.exp s - 1)) ^ n := by
  have h := sum_pow_eq_sum_piAntidiag (univ : Finset D)
    (fun d => G.f k d * (if d = d₀ then Real.exp s else 1)) n
  have hs : ∑ d, G.f k d * (if d = d₀ then Real.exp s else 1) = 1 + G.f k d₀ * (Real.exp s - 1) := by
    have : ∑ d, G.f k d * (if d = d₀ then Real.exp s else 1) =
        ∑ d, G.f k d + G.f k d₀ * (Real.exp s - 1) := by
      rw [← Finset.add_sum_erase _ _ (mem_univ d₀), ← Finset.add_sum_erase _ _ (mem_univ d₀)]
      rw [if_pos rfl]
      have : ∑ x ∈ univ.erase d₀, G.f k x * (if x = d₀ then Real.exp s else 1) =
          ∑ x ∈ univ.erase d₀, G.f k x :=
        sum_congr rfl fun x hx => by rw [if_neg (ne_of_mem_erase hx), mul_one]
      rw [this]; ring
    rw [this, G.f_sum]
  rw [hs] at h
  rw [h]
  refine sum_congr rfl fun c _ => ?_
  rw [mul_assoc]
  congr 1
  simp_rw [mul_pow, prod_mul_distrib]
  congr 1
  rw [prod_eq_single d₀]
  · rw [if_pos rfl, ← Real.exp_nat_mul]; ring_nf
  · intro b _ hb; rw [if_neg hb, one_pow]
  · simp

lemma weight_nonneg (G : Game J D) (k : Fin J) (c : D → ℕ) :
    0 ≤ (Nat.multinomial univ c : ℝ) * ∏ d, G.f k d ^ c d :=
  mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun d _ => pow_nonneg (G.f_nonneg k d) _)

/-- Chernoff bound for one coordinate of the multinomial. -/
lemma chernoff (G : Game J D) (k : Fin J) {n N : ℕ} (hn : n ≤ N) (d₀ : D) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∑ c ∈ (piAntidiag (univ : Finset D) n).filter
        (fun c => δ * N ≤ |(c d₀ : ℝ) - n * G.f k d₀|),
      (Nat.multinomial univ c : ℝ) * ∏ d, G.f k d ^ c d ≤ 2 * Real.exp (-(δ ^ 2 * N / 4)) := by
  classical
  set f := G.f k d₀
  have hf0 : 0 ≤ f := G.f_nonneg k d₀
  have hf1 : f ≤ 1 := by
    have := single_le_sum (fun d _ => G.f_nonneg k d) (mem_univ d₀) (f := G.f k)
    rw [G.f_sum] at this; exact this
  have hnN : (n : ℝ) * f ≤ N := by
    have : (n:ℝ) ≤ N := by exact_mod_cast hn
    nlinarith
  -- a one-sided tail bound with tilt `s`
  have tail : ∀ (s a : ℝ), |s| ≤ 1 → ∀ (A : Finset (D → ℕ)), A ⊆ piAntidiag univ n →
      (∀ c ∈ A, 0 ≤ s * ((c d₀ : ℝ) - a)) →
      ∑ c ∈ A, (Nat.multinomial univ c : ℝ) * ∏ d, G.f k d ^ c d ≤
        Real.exp (-(s * a) + n * f * s ^ 2 + n * f * s) := by
    intro s a hs A hA hpos
    calc ∑ c ∈ A, (Nat.multinomial univ c : ℝ) * ∏ d, G.f k d ^ c d
        ≤ ∑ c ∈ A, (Nat.multinomial univ c : ℝ) * (∏ d, G.f k d ^ c d) *
            Real.exp (s * ((c d₀ : ℝ) - a)) := by
          refine sum_le_sum fun c hc => ?_
          have := weight_nonneg G k c
          have h1 : 1 ≤ Real.exp (s * ((c d₀ : ℝ) - a)) := Real.one_le_exp (hpos c hc)
          nlinarith
      _ ≤ ∑ c ∈ piAntidiag univ n, (Nat.multinomial univ c : ℝ) * (∏ d, G.f k d ^ c d) *
            Real.exp (s * ((c d₀ : ℝ) - a)) :=
          sum_le_sum_of_subset_of_nonneg hA fun c _ _ =>
            mul_nonneg (weight_nonneg G k c) (Real.exp_pos _).le
      _ = Real.exp (-(s * a)) * (1 + f * (Real.exp s - 1)) ^ n := by
          rw [← multinom_tilt G k n d₀ s, mul_sum]
          refine sum_congr rfl fun c _ => ?_
          rw [mul_sub, Real.exp_sub]
          field_simp
          rw [Real.exp_neg]; field_simp
      _ ≤ Real.exp (-(s * a)) * Real.exp (n * (f * (Real.exp s - 1))) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          rw [Real.exp_nat_mul]
          apply pow_le_pow_left₀
          · have := Real.exp_pos s; nlinarith
          · have := Real.add_one_le_exp (f * (Real.exp s - 1)); linarith
      _ ≤ Real.exp (-(s * a) + n * f * s ^ 2 + n * f * s) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have hb := abs_le.mp (Real.abs_exp_sub_one_sub_id_le hs)
          have hnf : 0 ≤ (n:ℝ) * f := by positivity
          nlinarith [hb.2]
  -- split the deviation set into the two tails
  set A := (piAntidiag (univ : Finset D) n).filter
      (fun c => δ * N ≤ |(c d₀ : ℝ) - n * f|)
  set A₁ := (piAntidiag (univ : Finset D) n).filter (fun c => n * f + δ * N ≤ (c d₀ : ℝ))
  set A₂ := (piAntidiag (univ : Finset D) n).filter (fun c => (c d₀ : ℝ) ≤ n * f - δ * N)
  have hsub : A ⊆ A₁ ∪ A₂ := by
    intro c hc
    rw [mem_filter] at hc
    rw [mem_union, mem_filter, mem_filter]
    rcases le_abs'.mp hc.2 with h | h
    · right; exact ⟨hc.1, by linarith⟩
    · left; exact ⟨hc.1, by linarith⟩
  have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have b1 := tail (δ / 2) (n * f + δ * N) (by rw [abs_of_pos (by linarith)]; linarith) A₁
    (filter_subset _ _) (fun c hc => by
      have := (mem_filter.mp hc).2
      exact mul_nonneg (by linarith) (by linarith))
  have b2 := tail (-(δ / 2)) (n * f - δ * N) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith) A₂
    (filter_subset _ _) (fun c hc => by
      have := (mem_filter.mp hc).2
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
  have e1 : Real.exp (-(δ / 2 * (n * f + δ * N)) + n * f * (δ / 2) ^ 2 + n * f * (δ / 2)) ≤
      Real.exp (-(δ ^ 2 * N / 4)) := by
    apply Real.exp_le_exp.mpr; nlinarith
  have e2 : Real.exp (-(-(δ / 2) * (n * f - δ * N)) + n * f * (-(δ / 2)) ^ 2 +
      n * f * -(δ / 2)) ≤ Real.exp (-(δ ^ 2 * N / 4)) := by
    apply Real.exp_le_exp.mpr; nlinarith
  calc ∑ c ∈ A, (Nat.multinomial univ c : ℝ) * ∏ d, G.f k d ^ c d
      ≤ ∑ c ∈ A₁ ∪ A₂, (Nat.multinomial univ c : ℝ) * ∏ d, G.f k d ^ c d :=
        sum_le_sum_of_subset_of_nonneg hsub fun c _ _ => weight_nonneg G k c
    _ ≤ ∑ c ∈ A₁, (Nat.multinomial univ c : ℝ) * ∏ d, G.f k d ^ c d +
        ∑ c ∈ A₂, (Nat.multinomial univ c : ℝ) * ∏ d, G.f k d ^ c d :=
        by
          rw [← sum_union_inter (s₁ := A₁) (s₂ := A₂)]
          have : 0 ≤ ∑ c ∈ A₁ ∩ A₂, (Nat.multinomial univ c : ℝ) * ∏ d, G.f k d ^ c d :=
            sum_nonneg fun c _ => weight_nonneg G k c
          linarith
    _ ≤ 2 * Real.exp (-(δ ^ 2 * N / 4)) := by linarith


lemma finWeight_eq (G : Game J D) (GN : ℕ → ℝ) (c : D → ℕ) (k : Fin J) :
    finWeight G GN c k = G.prior k * GN (∑ d, c d) *
      ((Nat.multinomial univ c : ℝ) * ∏ d, G.f k d ^ c d) := by
  unfold finWeight; ring

/-- Mass of the types with exactly `n` observations, in state `k`. -/
theorem typeMass (G : Game J D) (N : ℕ) (GN : ℕ → ℝ) (k : Fin J) (n : ℕ) (hn : n ≤ N) :
    ∑ c ∈ (countTypes D N).filter (fun c => ∑ d, c d = n), finWeight G GN c k =
      G.prior k * GN n := by
  rw [filter_eq_piAntidiag hn]
  have : ∀ c ∈ piAntidiag (univ : Finset D) n, finWeight G GN c k =
      G.prior k * GN n * ((Nat.multinomial univ c : ℝ) * ∏ d, G.f k d ^ c d) := by
    intro c hc
    rw [finWeight_eq, (mem_piAntidiag.mp hc).1]
  rw [sum_congr rfl this, ← mul_sum, multinom_sum, mul_one]

open Classical in
theorem concentration (G : Game J D) (N : ℕ) (GN : ℕ → ℝ) (hGN : IsDataCountLaw N GN)
    (k : Fin J) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∑ c ∈ (countTypes D N).filter
        (fun c => ∃ d, δ * N ≤ |(c d : ℝ) - (∑ d', c d' : ℕ) * G.f k d|), finWeight G GN c k ≤
      2 * Fintype.card D * G.prior k * Real.exp (-(δ ^ 2 * N / 4)) := by
  set E := Real.exp (-(δ ^ 2 * N / 4))
  have key : ∀ n ∈ range (N + 1), ∑ c ∈ (piAntidiag (univ : Finset D) n).filter
      (fun c => ∃ d, δ * N ≤ |(c d : ℝ) - n * G.f k d|),
      (Nat.multinomial univ c : ℝ) * ∏ d, G.f k d ^ c d ≤ Fintype.card D * (2 * E) := by
    intro n hn
    have hnN : n ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hn)
    calc _ ≤ ∑ c ∈ (piAntidiag (univ : Finset D) n).filter
            (fun c => ∃ d, δ * N ≤ |(c d : ℝ) - n * G.f k d|),
            ∑ d, (if δ * N ≤ |(c d : ℝ) - n * G.f k d| then
              (Nat.multinomial univ c : ℝ) * ∏ d, G.f k d ^ c d else 0) := by
          refine sum_le_sum fun c hc => ?_
          obtain ⟨d, hd⟩ := (mem_filter.mp hc).2
          rw [← add_sum_erase _ _ (mem_univ d), if_pos hd]
          have : 0 ≤ ∑ x ∈ univ.erase d, (if δ * N ≤ |(c x : ℝ) - n * G.f k x| then
              (Nat.multinomial univ c : ℝ) * ∏ d, G.f k d ^ c d else 0) :=
            sum_nonneg fun x _ => by split_ifs <;> simp [weight_nonneg G k c]
          linarith
      _ = ∑ d, ∑ c ∈ (piAntidiag (univ : Finset D) n).filter
            (fun c => ∃ d, δ * N ≤ |(c d : ℝ) - n * G.f k d|),
            (if δ * N ≤ |(c d : ℝ) - n * G.f k d| then
              (Nat.multinomial univ c : ℝ) * ∏ d, G.f k d ^ c d else 0) := sum_comm
      _ ≤ ∑ d : D, 2 * E := by
          refine sum_le_sum fun d _ => ?_
          rw [← sum_filter]
          refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun c _ _ => weight_nonneg G k c)
            (chernoff G k hnN d hδ0 hδ1)
          intro c hc
          simp only [mem_filter] at hc ⊢
          exact ⟨hc.1.1, hc.2⟩
      _ = Fintype.card D * (2 * E) := by rw [sum_const, card_univ, nsmul_eq_mul]
  rw [← sum_fiberwise_of_maps_to (g := fun c => ∑ d, c d) (t := range (N + 1)) (fun c hc => by
    have := (mem_filter.mp (mem_filter.mp hc).1).2
    exact mem_range.mpr (Nat.lt_succ_of_le this))]
  calc _ ≤ ∑ n ∈ range (N + 1), G.prior k * GN n * (Fintype.card D * (2 * E)) := by
        refine sum_le_sum fun n hn => ?_
        have hnN : n ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hn)
        have hset : ((countTypes D N).filter
            (fun c => ∃ d, δ * N ≤ |(c d : ℝ) - (∑ d', c d' : ℕ) * G.f k d|)).filter
              (fun c => ∑ d, c d = n) = (piAntidiag (univ : Finset D) n).filter
              (fun c => ∃ d, δ * N ≤ |(c d : ℝ) - n * G.f k d|) := by
          rw [← filter_eq_piAntidiag hnN, filter_filter, filter_filter]
          ext c
          simp only [mem_filter]
          constructor
          · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h3, by rw [← h3]; exact h2⟩
          · rintro ⟨h1, h3, h2⟩; exact ⟨h1, by rw [h3]; exact h2, h3⟩
        rw [hset]
        have : ∀ c ∈ (piAntidiag (univ : Finset D) n).filter
            (fun c => ∃ d, δ * N ≤ |(c d : ℝ) - n * G.f k d|), finWeight G GN c k =
            G.prior k * GN n * ((Nat.multinomial univ c : ℝ) * ∏ d, G.f k d ^ c d) := by
          intro c hc
          rw [finWeight_eq, (mem_piAntidiag.mp (mem_filter.mp hc).1).1]
        rw [sum_congr rfl this, ← mul_sum]
        exact mul_le_mul_of_nonneg_left (key n hn)
          (mul_nonneg (G.prior_nonneg k) (hGN.1 n))
    _ = 2 * Fintype.card D * G.prior k * E := by
        rw [← sum_mul, ← mul_sum, hGN.2.2]; ring

end CONC

open SelDisclosure Classical in
theorem solution {J : ℕ} {D : Type*} [Fintype D] [DecidableEq D] (G : Game J D)
    (N : ℕ) (GN : ℕ → ℝ) (hGN : IsDataCountLaw N GN) (k : Fin J) (δ : ℝ) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) :
    ∑ c ∈ (countTypes D N).filter
        (fun c => ∃ d, δ * N ≤ |(c d : ℝ) - (∑ d', c d' : ℕ) * G.f k d|), finWeight G GN c k ≤
      2 * Fintype.card D * G.prior k * Real.exp (-(δ ^ 2 * N / 4)) :=
  CONC.concentration G N GN hGN k δ hδ0 hδ1

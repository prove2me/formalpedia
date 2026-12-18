-- Prove2me | solution 1 for ShapleyFair.corollary_A_2
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:35:05.891198+00:00
-- url     : https://prove2.me/submissions/cfea9261-8fbf-47c1-b9f6-d7ea66d4130d

import Theorems.hex_61.hex_ce.Thm_ShapleyFair_lemma_A_1

noncomputable section
open Finset ShapleyFair

private lemma all_agents {Ω : Type} [Fintype Ω] [Nonempty Ω]
    {n : ℕ} (hn : 0 < n) (P : Fin n → Ω → Prop) (δ : ℝ)
    (h : ∀ i, 1 - δ / n ≤ uniformProbability {ω | P i ω}) :
    1 - δ ≤ uniformProbability {ω | ∀ i, P i ω} := by
  classical
  let bad (Q : Ω → Prop) := univ.filter (fun ω => ¬ Q ω)
  have complement (Q : Ω → Prop) :
      uniformProbability {ω | Q ω} + ((bad Q).card : ℝ) / Fintype.card Ω = 1 := by
    unfold uniformProbability
    rw [← add_div, ← Nat.cast_add]
    have hc : (univ.filter Q).card + (bad Q).card = Fintype.card Ω := by
      unfold bad
      rw [card_filter_add_card_filter_not, card_univ]
    rw [show (univ.filter fun ω => ω ∈ {ω | Q ω}).card + (bad Q).card = Fintype.card Ω from hc]
    exact div_self (by positivity)
  have hbad (i : Fin n) : ((bad (P i)).card : ℝ) / Fintype.card Ω ≤ δ / n := by
    linarith [complement (P i), h i]
  have hsub : bad (fun ω => ∀ i, P i ω) ⊆ univ.biUnion (fun i => bad (P i)) := by
    intro ω hω
    simp [bad] at hω ⊢
    exact hω
  have hcount := (card_le_card hsub).trans card_biUnion_le
  have htotal : ((bad (fun ω => ∀ i, P i ω)).card : ℝ) / Fintype.card Ω ≤ δ := by
    calc
      _ ≤ (∑ i, ((bad (P i)).card : ℝ)) / Fintype.card Ω := by
        exact div_le_div_of_nonneg_right (by exact_mod_cast hcount) (Nat.cast_nonneg _)
      _ = ∑ i, ((bad (P i)).card : ℝ) / Fintype.card Ω := by rw [sum_div]
      _ ≤ ∑ _ : Fin n, δ / n := sum_le_sum (fun i _ => hbad i)
      _ = δ := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
  linarith [complement (fun ω => ∀ i, P i ω)]

theorem solution :
    (∃ c d : ℕ, ∀ n m : ℕ, ∀ ε δ : ℝ, 0 < n → 0 < ε → 0 < δ ∧ δ < 1 →
      (estimatorCost n (sampleCount n ε δ) : ℝ) ≤
        c * ((n : ℝ) + m + 1 / ε + Real.log (1 / δ) + 1) ^ d) ∧
    ∀ {n m : ℕ}, 0 < n → ∀ I : Instance n m, IsConcaveInstance I → ∀ ε δ : ℝ,
    0 < ε → 0 < δ ∧ δ < 1 →
    let T := sampleCount n ε δ
    uniformProbability {ω : SampleSpace n T | ∀ i,
      (1 - ε / 3) * shapleyValue I i ≤ sampleEstimate I ω i ∧
      sampleEstimate I ω i ≤ (1 + ε / 3) * shapleyValue I i} ≥
      1 - δ := by
  constructor
  · refine ⟨91, 7, ?_⟩
    intro n m ε δ hn hε hδ
    let x := (n : ℝ) + m + 1 / ε + Real.log (1 / δ) + 1
    let L := Real.log (2 * n) - Real.log δ
    have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ.1).mpr hδ.2.le)
    have hp : 0 < 1 / ε := by positivity
    have hx : 1 ≤ x := by unfold x; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hxn : (n : ℝ) ≤ x := by unfold x; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hxe : 1 / ε ≤ x := by unfold x; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hl : 0 ≤ L := sub_nonneg.mpr (Real.log_le_log hδ.1 (by linarith [hδ.2]))
    have hL : L ≤ 3 * x := by
      have hu := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ) * n by positivity)
      unfold L x
      rw [one_div δ, Real.log_inv] at hlog ⊢
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have ht : (sampleCount n ε δ : ℝ) ≤ 15 * x ^ 5 := by
      calc
        _ ≤ 9 * (n : ℝ) ^ 2 * L / (2 * ε ^ 2) + 1 :=
          (Nat.ceil_lt_add_one (by positivity)).le
        _ = (9 / 2) * (n : ℝ) ^ 2 * L * (1 / ε) ^ 2 + 1 := by ring
        _ ≤ (9 / 2) * x ^ 2 * (3 * x) * x ^ 2 + 1 := by gcongr
        _ ≤ 15 * x ^ 5 := by linarith [one_le_pow₀ hx (n := 5)]
    have hcost : (n : ℝ) + n * (n + 4 : ℝ) ≤ 6 * x ^ 2 := by
      calc
        _ ≤ x + x * (x + 4) := by gcongr
        _ ≤ 6 * x ^ 2 := by linarith [le_self_pow₀ hx (by decide : 2 ≠ 0)]
    unfold estimatorCost
    push_cast
    calc
      _ ≤ (15 * x ^ 5) * (6 * x ^ 2) + x := by gcongr
      _ ≤ 91 * x ^ 7 := by linarith [le_self_pow₀ hx (by decide : 7 ≠ 0)]
  · intro n m hn I hI ε δ hε hδ
    exact all_agents hn (fun i ω =>
      (1 - ε / 3) * shapleyValue I i ≤ sampleEstimate I ω i ∧
      sampleEstimate I ω i ≤ (1 + ε / 3) * shapleyValue I i) δ
      (fun i => lemma_A_1 hn I hI i ε δ hε hδ)

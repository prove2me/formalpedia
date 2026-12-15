-- Prove2me | solution 1 for LocalDOvS.SUS.good_event
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:02:58.504367+00:00
-- url     : https://prove2.me/submissions/3e1c5d04-b8c0-4b8c-a5fd-355e02c81de7

import Mathlib
import Definitions.hex_23.hex_7c.Def_LocalDOvS_SUS_GoodEvent
import Definitions.hex_9b.hex_3c.Def_LocalDOvS_SUS_InMC
import Definitions.hex_16.hex_99.Def_LocalDOvS_SUS_tapeMeasure

open MeasureTheory ProbabilityTheory
open scoped NNReal
open LocalDOvS.SUS

theorem sus_logpos (N : ℕ) (hN : 2 ≤ N) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    0 < alphaSUS N δ ∧ 0 < Real.log (2 / alphaSUS N δ) := by
  have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hα : 0 < alphaSUS N δ := by unfold alphaSUS; positivity
  refine ⟨hα, Real.log_pos ?_⟩
  unfold alphaSUS
  rw [div_div_eq_mul_div, lt_div_iff₀ hδ0]
  nlinarith

set_option maxHeartbeats 1000000 in
theorem sus_pair_bound (N : ℕ) (hN : 2 ≤ N) (σ : ℝ≥0) (hσ : 0 < σ)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (M : Model) (hM : InMC N σ M)
    (x : ℕ) (hx : x ∈ Finset.Icc 1 N) (n : ℕ) (hn : 1 ≤ n) :
    tapeMeasure M {ω | ¬ |sampleMean (fun x j => ω (x, j)) x n - meanFn M x| ≤
        halfWidth σ (alphaSUS N δ) n} ≤ ENNReal.ofReal (alphaSUS N δ) := by
  haveI := M.isProb
  obtain ⟨hα, hL⟩ := sus_logpos N hN δ hδ0 hδ1
  set α := alphaSUS N δ with hαdef
  set L := Real.log (2 / α) with hLdef
  set f := meanFn M with hfdef
  set μ := tapeMeasure M with hμdef
  haveI : IsProbabilityMeasure μ := by
    rw [hμdef, tapeMeasure]; infer_instance
  set hw := halfWidth σ α n with hwdef
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hσR : (0:ℝ) < (σ:ℝ) := by exact_mod_cast hσ
  have hw0 : 0 ≤ hw := Real.sqrt_nonneg _
  have hwsq : hw ^ 2 = 2 * (σ:ℝ) ^ 2 / n * L := by
    rw [hwdef, halfWidth, Real.sq_sqrt]; positivity
  set X : ℕ → (ℕ × ℕ → ℝ) → ℝ := fun j ω => ω (x, j) - f x with hXdef
  have hind0 : iIndepFun (fun (p : ℕ × ℕ) (ω : ℕ × ℕ → ℝ) => ω p - f p.1) μ := by
    rw [hμdef, tapeMeasure]
    exact iIndepFun_infinitePi (P := fun p : ℕ × ℕ => M.law p.1)
      (X := fun p y => y - f p.1) (fun p => by fun_prop)
  have hind : iIndepFun X μ := by
    have := hind0.precomp (g := fun j : ℕ => (x, j)) (fun a b h => by simpa using h)
    exact this
  have hindneg : iIndepFun (fun j => (fun y : ℝ => -y) ∘ X j) μ :=
    hind.comp (fun _ y => -y) (fun _ => by fun_prop)
  have hsub : ∀ j, HasSubgaussianMGF (X j) ((σ ^ 2 : ℝ≥0)) μ := by
    intro j
    have h1 := hM.2 x hx
    have hmap : μ.map (fun ω : ℕ × ℕ → ℝ => ω (x, j)) = M.law x := by
      rw [hμdef, tapeMeasure]
      exact Measure.infinitePi_map_eval (fun p : ℕ × ℕ => M.law p.1) (x, j)
    rw [← hmap] at h1
    have hY : AEMeasurable (fun ω : ℕ × ℕ → ℝ => ω (x, j)) μ :=
      (measurable_pi_apply (x, j)).aemeasurable
    have h2 := HasSubgaussianMGF.of_map (μ := μ) (Y := fun ω : ℕ × ℕ → ℝ => ω (x, j))
      (X := fun y => y - meanFn M x) hY h1
    exact h2
  have hsubneg : ∀ j, HasSubgaussianMGF ((fun y : ℝ => -y) ∘ X j) ((σ ^ 2 : ℝ≥0)) μ := by
    intro j; exact (hsub j).neg
  have hε0 : 0 ≤ (n:ℝ) * hw := by positivity
  have hexp : Real.exp (-((n:ℝ) * hw) ^ 2 / (2 * n * ((σ ^ 2 : ℝ≥0) : ℝ))) = α / 2 := by
    have : -((n:ℝ) * hw) ^ 2 / (2 * n * ((σ ^ 2 : ℝ≥0) : ℝ)) = -L := by
      rw [mul_pow, hwsq]; push_cast; field_simp
    rw [this, Real.exp_neg, hLdef, Real.exp_log (by positivity)]
    field_simp
  have hA := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun (n := n) hind (fun i _ => hsub i) hε0
  have hB := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun (n := n) hindneg (fun i _ => hsubneg i) hε0
  rw [hexp] at hA hB
  have hsubset : {ω | ¬ |sampleMean (fun x j => ω (x, j)) x n - f x| ≤ hw} ⊆
      {ω | (n:ℝ) * hw ≤ ∑ i ∈ Finset.range n, X i ω} ∪
      {ω | (n:ℝ) * hw ≤ ∑ i ∈ Finset.range n, ((fun y : ℝ => -y) ∘ X i) ω} := by
    intro ω hω
    simp only [Set.mem_setOf_eq, not_le] at hω
    have hS : sampleMean (fun x j => ω (x, j)) x n - f x = (∑ i ∈ Finset.range n, X i ω) / n := by
      simp only [sampleMean, hXdef, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      field_simp
    rw [hS] at hω
    simp only [Set.mem_union, Set.mem_setOf_eq, Function.comp, Finset.sum_neg_distrib]
    rcases lt_abs.1 hω with h | h
    · left; rw [lt_div_iff₀ hnR] at h; linarith
    · right
      have : hw < (-∑ i ∈ Finset.range n, X i ω) / n := by rw [neg_div]; exact h
      rw [lt_div_iff₀ hnR] at this; linarith
  calc μ {ω | ¬ |sampleMean (fun x j => ω (x, j)) x n - f x| ≤ hw}
      ≤ μ ({ω | (n:ℝ) * hw ≤ ∑ i ∈ Finset.range n, X i ω} ∪
      {ω | (n:ℝ) * hw ≤ ∑ i ∈ Finset.range n, ((fun y : ℝ => -y) ∘ X i) ω}) := measure_mono hsubset
    _ ≤ μ {ω | (n:ℝ) * hw ≤ ∑ i ∈ Finset.range n, X i ω} +
      μ {ω | (n:ℝ) * hw ≤ ∑ i ∈ Finset.range n, ((fun y : ℝ => -y) ∘ X i) ω} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (α / 2) + ENNReal.ofReal (α / 2) := by
      gcongr
      · rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal hA
      · rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal hB
    _ = ENNReal.ofReal α := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

set_option maxHeartbeats 1000000 in
theorem solution (N : ℕ) (hN : 2 ≤ N) (σ : ℝ≥0) (hσ : 0 < σ) (ε : ℝ) (hε : 0 < ε)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (M : Model) (hM : InMC N σ M) :
    tapeMeasure M (GoodEvent N σ ε δ (meanFn M))ᶜ ≤ ENNReal.ofReal (δ / 2) := by
  obtain ⟨hα, hL⟩ := sus_logpos N hN δ hδ0 hδ1
  have hσR : (0:ℝ) < (σ:ℝ) := by exact_mod_cast hσ
  have hpos : ∀ n ∈ sampleSizes N σ ε δ, 1 ≤ n := by
    intro n hn
    simp only [sampleSizes, Finset.mem_union, Finset.mem_image, Finset.mem_Icc,
      Finset.mem_singleton] at hn
    rcases hn with ⟨m, ⟨hm3, _⟩, rfl⟩ | rfl
    · unfold nLook
      have hm : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      exact Nat.one_le_iff_ne_zero.2 (Nat.pos_iff_ne_zero.1 (Nat.ceil_pos.2 (by positivity)))
    · unfold nFin; omega
  have hsub : (GoodEvent N σ ε δ (meanFn M))ᶜ ⊆ ⋃ x ∈ Finset.Icc 1 N, ⋃ n ∈ sampleSizes N σ ε δ,
      {ω : ℕ × ℕ → ℝ | ¬ |sampleMean (fun x j => ω (x, j)) x n - meanFn M x| ≤
        halfWidth σ (alphaSUS N δ) n} := by
    intro ω hω
    simp only [GoodEvent, Set.mem_compl_iff, Set.mem_setOf_eq, not_forall] at hω
    obtain ⟨x, hx, n, hn, h⟩ := hω
    simp only [Set.mem_iUnion, Set.mem_setOf_eq]
    exact ⟨x, hx, n, hn, h⟩
  have hcard : (sampleSizes N σ ε δ).card ≤ N - 1 := by
    unfold sampleSizes
    calc _ ≤ ((Finset.Icc 3 N).image (nLook N σ ε δ)).card + ({nFin N σ ε δ} : Finset ℕ).card :=
          Finset.card_union_le _ _
      _ ≤ (Finset.Icc 3 N).card + 1 := by
          rw [Finset.card_singleton]; exact Nat.add_le_add_right Finset.card_image_le _
      _ = N - 1 := by simp; omega
  calc tapeMeasure M (GoodEvent N σ ε δ (meanFn M))ᶜ
      ≤ tapeMeasure M (⋃ x ∈ Finset.Icc 1 N, ⋃ n ∈ sampleSizes N σ ε δ,
      {ω : ℕ × ℕ → ℝ | ¬ |sampleMean (fun x j => ω (x, j)) x n - meanFn M x| ≤
        halfWidth σ (alphaSUS N δ) n}) := measure_mono hsub
    _ ≤ ∑ x ∈ Finset.Icc 1 N, tapeMeasure M (⋃ n ∈ sampleSizes N σ ε δ,
      {ω : ℕ × ℕ → ℝ | ¬ |sampleMean (fun x j => ω (x, j)) x n - meanFn M x| ≤
        halfWidth σ (alphaSUS N δ) n}) := measure_biUnion_finset_le _ _
    _ ≤ ∑ x ∈ Finset.Icc 1 N, ∑ n ∈ sampleSizes N σ ε δ, tapeMeasure M
      {ω : ℕ × ℕ → ℝ | ¬ |sampleMean (fun x j => ω (x, j)) x n - meanFn M x| ≤
        halfWidth σ (alphaSUS N δ) n} := by
      gcongr with x hx; exact measure_biUnion_finset_le _ _
    _ ≤ ∑ x ∈ Finset.Icc 1 N, ∑ n ∈ sampleSizes N σ ε δ, ENNReal.ofReal (alphaSUS N δ) := by
      gcongr with x hx n hn
      exact sus_pair_bound N hN σ hσ δ hδ0 hδ1 M hM x hx n (hpos n hn)
    _ = ENNReal.ofReal ((N : ℝ) * (sampleSizes N σ ε δ).card * alphaSUS N δ) := by
      simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
      simp [mul_assoc]
    _ ≤ ENNReal.ofReal (δ / 2) := by
      apply ENNReal.ofReal_le_ofReal
      have hc : ((sampleSizes N σ ε δ).card : ℝ) ≤ (N:ℝ) - 1 := by
        have : (sampleSizes N σ ε δ).card + 1 ≤ N := by omega
        have : ((sampleSizes N σ ε δ).card : ℝ) + 1 ≤ N := by exact_mod_cast this
        linarith
      have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN
      unfold alphaSUS
      rw [show (N:ℝ) * (sampleSizes N σ ε δ).card * (δ / (2 * (N:ℝ) ^ 2)) =
          ((sampleSizes N σ ε δ).card / N) * (δ / 2) by field_simp]
      have : ((sampleSizes N σ ε δ).card : ℝ) / N ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      nlinarith

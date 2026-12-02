-- Prove2me | solution 1 for BOLDSelect.Balance.bold_normal_total_balance_proportions
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T09:02:10.420769+00:00
-- url     : https://prove2.me/submissions/3df0371b-5308-4d74-b684-66294ed50e70

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions
import Theorems.hex_86.hex_e6.Thm_BOLDSelect_Balance_rateI_gaussian
import Theorems.hex_75.hex_76.Thm_BOLDSelect_Balance_bold_consistency_of_regular
import Theorems.hex_a2.hex_7c.Thm_BOLDSelect_Balance_bold_ties_finitely_often
import Theorems.hex_34.hex_80.Thm_BOLDSelect_Balance_bold_total_balance_rate_gaussian_ae
import Theorems.hex_d2.hex_6c.Thm_BOLDSelect_Balance_balanceSum_gaussian

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

lemma g4_spos {M : ℕ} (s : Fin M → ℝ≥0) (hs : ∀ x, s x ≠ 0) (x : Fin M) : 0 < (s x : ℝ) :=
  lt_of_le_of_ne (s x).2 (fun h => hs x (by exact_mod_cast h.symm))

lemma g4_rateD {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0)
    (hs : ∀ x, s x ≠ 0) (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x)) (x : Fin M) (u θ : ℝ) :
    rateD Fam x u θ = (u - θ) / (s x : ℝ) := by
  unfold rateD
  have hf : (fun v => (rateI Fam x v θ).toReal) = fun v => (v - θ) ^ 2 / (2 * (s x : ℝ)) := by
    funext v; rw [rateI_gaussian Fam s hs hFam, EReal.toReal_coe]
  rw [hf]
  have hd : HasDerivAt (fun v => (v - θ) ^ 2 / (2 * (s x : ℝ)))
      ((2 : ℕ) * (u - θ) ^ (2 - 1) * 1 / (2 * (s x : ℝ))) u :=
    (((hasDerivAt_id u).sub_const θ).pow 2).div_const _
  rw [hd.deriv]
  have hv := g4_spos s hs x
  field_simp
  push_cast
  ring

lemma g4_effDom {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0)
    (hs : ∀ x, s x ≠ 0) (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x)) (x : Fin M) (p : ℝ × ℝ) :
    p ∈ effDom Fam x := by
  unfold effDom
  have : {p : ℝ × ℝ | rateI Fam x p.1 p.2 ≠ ⊤} = Set.univ := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rw [rateI_gaussian Fam s hs hFam]
    exact EReal.coe_ne_top _
  rw [this, interior_univ]
  trivial


lemma g4_conditions {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0) (hs : ∀ x, s x ≠ 0)
    (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x)) (μ : Fin M → ℝ) :
    ParameterSpace Fam μ (fun _ => Set.univ) (fun x => μ x - 1) (fun x => μ x + 1) ∧
    Assumption1 Fam (fun x => μ x - 1) (fun x => μ x + 1) ∧
    Assumption2 Fam (fun x => μ x - 1) (fun x => μ x + 1) ∧ Assumption3 Fam ∧
    (∀ x, ∀ q ∈ (fun _ => (Set.univ : Set ℝ)) x, ∃ ρ > 0, ∃ κ > 0, ∃ L : ℝ, ∀ θ v : ℝ,
      |θ - q| < ρ → |v - q| < ρ →
      κ * |v - θ| ≤ |rateD Fam x v θ| ∧ |rateD Fam x v θ| ≤ L * |v - θ|) := by
  have hI := rateI_gaussian Fam s hs hFam
  have hD := g4_rateD Fam s hs hFam
  have hE := g4_effDom Fam s hs hFam
  have hsp := g4_spos s hs
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- ParameterSpace
    refine ⟨fun x => ⟨isOpen_univ, Set.ordConnected_univ, Set.subset_univ _, by simp⟩,
      fun x θ _ => ⟨?_, ?_⟩, fun x y θ _ θ' _ u _ => hE x _⟩
    · rw [hFam]
      exact (memLp_one_iff_integrable).1 (memLp_id_gaussianReal (μ := θ) (v := s x) 1)
    · rw [hFam]; exact integral_id_gaussianReal
  · -- Assumption 1
    intro x ε hε
    have hv := hsp x
    refine ⟨min (ε ^ 2 / (2 * (s x : ℝ))) (ε / s x), lt_min (by positivity) (by positivity),
      fun θ _ u hu => ⟨?_, fun _ => ?_⟩⟩
    · rw [hI]
      refine EReal.coe_le_coe_iff.mpr ((min_le_left _ _).trans ?_)
      have h1 : ε ^ 2 ≤ (u - θ) ^ 2 := by
        have := sq_abs (u - θ)
        nlinarith [abs_nonneg (u - θ)]
      exact div_le_div_of_nonneg_right h1 (by positivity)
    · rw [hD, abs_div, abs_of_pos hv]
      exact (min_le_right _ _).trans (div_le_div_of_nonneg_right hu.le hv.le)
  · -- Assumption 2
    intro x
    have hv := hsp x
    refine ⟨fun θ _ u _ => ⟨?_, ?_⟩, fun ε hε => ?_⟩
    · have hf : (fun p : ℝ × ℝ => rateI Fam x p.1 p.2)
          = fun p : ℝ × ℝ => (((p.1 - p.2) ^ 2 / (2 * (s x : ℝ)) : ℝ) : EReal) := by
        funext p; exact hI x p.1 p.2
      rw [hf]
      exact (continuous_coe_real_ereal.comp (by fun_prop)).continuousAt
    · have hf : (fun p : ℝ × ℝ => rateD Fam x p.1 p.2)
          = fun p : ℝ × ℝ => (p.1 - p.2) / (s x : ℝ) := by
        funext p; exact hD x p.1 p.2
      rw [hf]
      exact (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 - p.2) / (s x : ℝ)).continuousAt
    · refine ⟨min 1 (ε * s x), lt_min one_pos (by positivity), fun θ _ u hu => ⟨?_, ?_⟩⟩
      · rw [hI]
        refine EReal.coe_lt_coe_iff.mpr ?_
        rw [div_lt_iff₀ (by positivity)]
        have h1 : |u - θ| < 1 := hu.trans_le (min_le_left _ _)
        have h2 : |u - θ| < ε * s x := hu.trans_le (min_le_right _ _)
        have h3 : (u - θ) ^ 2 ≤ |u - θ| := by
          rw [← sq_abs]; nlinarith [abs_nonneg (u - θ)]
        nlinarith
      · rw [hD, abs_div, abs_of_pos hv, div_lt_iff₀ hv]
        exact hu.trans_le (min_le_right _ _)
  · -- Assumption 3
    intro x y
    refine ⟨(s y : ℝ) / s x, div_pos (hsp y) (hsp x), fun u θ _ _ _ => le_of_eq ?_⟩
    rw [hD, hD, abs_div, abs_div, abs_of_pos (hsp x), abs_of_pos (hsp y), abs_sub_comm θ u]
    have := hsp x; have := hsp y
    field_simp
  · -- local non-degeneracy
    intro x q _
    refine ⟨1, one_pos, 1 / s x, by have := hsp x; positivity, 1 / s x, fun θ v _ _ => ?_⟩
    rw [hD, abs_div, abs_of_pos (hsp x)]
    constructor <;> apply le_of_eq <;> ring



end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0) (hs : ∀ x, s x ≠ 0)
    (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      |((sampleCount (fun m => X m ω) n xstar : ℝ) / n) ^ 2 / s xstar -
        ∑ x ∈ Finset.univ.erase xstar, ((sampleCount (fun m => X m ω) n x : ℝ) / n) ^ 2 / s x|
        ≤ C / n := by
  have hFamP : ∀ x θ, IsProbabilityMeasure (Fam x θ) := by
    intro x θ; rw [hFam]; infer_instance
  have hsp : ∀ x, (0 : ℝ) < s x := fun x =>
    lt_of_le_of_ne (s x).2 (fun h => hs x (by exact_mod_cast h.symm))
  obtain ⟨h1, h2, h3, h4, h5⟩ := g4_conditions Fam s hs hFam μ
  have hH : ∀ x, μ x - 1 < μ x + 1 ∧ μ x ∈ Set.Ioo (μ x - 1) (μ x + 1) :=
    fun x => ⟨by linarith, by constructor <;> linarith⟩
  have hcons := bold_consistency_of_regular hM P Fam hFamP μ hμ _ _ hH _ h1 h2 h3 h4 h5 W hW θ0
    (fun _ => Set.mem_univ _) X hX
  have hties := bold_ties_finitely_often hM P Fam hFamP μ hμ xstar hxstar _ _ hH _ h1 h2 h3 h4 h5
    W hW θ0 (fun _ => Set.mem_univ _) X hX
  have hrate := bold_total_balance_rate_gaussian_ae hM P Fam s hs hFam μ hμ xstar hxstar W hW θ0
    X hX
  filter_upwards [hcons, hties, hrate] with ω hc ht hr
  obtain ⟨C, hC⟩ := hr
  refine ⟨|C| / s xstar, ?_⟩
  have hpos : ∀ᶠ n in atTop, ∀ x, 0 < sampleCount (fun m => X m ω) n x := by
    rw [eventually_all]; intro x; exact (hc x).eventually_gt_atTop 0
  filter_upwards [hC, hpos, ht.2, eventually_ge_atTop 1] with n hn hp harg hn1
  set N : Fin M → ℕ := sampleCount (fun m => X m ω) n with hN
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hθne : ∀ x, x ≠ xstar → sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n x ≠
      sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n xstar := by
    intro x hx he
    have hbm : xstar ∈ argmaxSet (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n) := by
      rw [harg]; exact Finset.mem_singleton_self _
    have hxm : x ∈ argmaxSet (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n) := by
      unfold argmaxSet at hbm ⊢
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hbm ⊢
      intro z; rw [he]; exact hbm z
    rw [harg, Finset.mem_singleton] at hxm
    exact hx hxm
  rw [balanceSum_gaussian Fam s hs hFam _ _ xstar hp hθne] at hn
  set S : ℝ := ∑ x ∈ Finset.univ.erase xstar, (N x : ℝ) ^ 2 / s x with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun x _ => by have := hsp x; positivity)
  have hNb : (0 : ℝ) < N xstar := by exact_mod_cast hp xstar
  rw [ENNReal.toReal_ofReal (by have := hsp xstar; positivity)] at hn
  have hNle : (N xstar : ℝ) ≤ n := by
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  have hsum : ∑ x ∈ Finset.univ.erase xstar, ((N x : ℝ) / n) ^ 2 / s x = S / (n : ℝ) ^ 2 := by
    rw [hS, Finset.sum_div]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    field_simp
  rw [hsum]
  have hid : ((N xstar : ℝ) / n) ^ 2 / s xstar - S / (n : ℝ) ^ 2 =
      -((N xstar : ℝ) ^ 2 / (s xstar * (n : ℝ) ^ 2)) *
        ((s xstar : ℝ) / (N xstar : ℝ) ^ 2 * S - 1) := by
    have := hsp xstar
    field_simp
    ring
  rw [hid, abs_mul, abs_neg, abs_of_nonneg (by have := hsp xstar; positivity)]
  have hfrac : (N xstar : ℝ) ^ 2 / (s xstar * (n : ℝ) ^ 2) ≤ 1 / s xstar := by
    rw [div_le_div_iff₀ (by have := hsp xstar; positivity) (hsp xstar)]
    have : (N xstar : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ hNb.le hNle 2
    nlinarith [hsp xstar]
  have hC' : |(s xstar : ℝ) / (N xstar : ℝ) ^ 2 * S - 1| ≤ |C| / n :=
    hn.trans (div_le_div_of_nonneg_right (le_abs_self C) hnpos.le)
  calc (N xstar : ℝ) ^ 2 / (s xstar * (n : ℝ) ^ 2) * |(s xstar : ℝ) / (N xstar : ℝ) ^ 2 * S - 1|
      ≤ 1 / s xstar * (|C| / n) :=
        mul_le_mul hfrac hC' (abs_nonneg _) (by have := hsp xstar; positivity)
    _ = |C| / s xstar / n := by ring



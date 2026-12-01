-- Prove2me | solution 1 for BOLDSelect.Balance.bold_learns_normal_optimality_conditions
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T02:35:36.149286+00:00
-- url     : https://prove2.me/submissions/fae88c2b-ece7-4380-b53d-0e350f247721

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions
import Theorems.hex_86.hex_e6.Thm_BOLDSelect_Balance_rateI_gaussian
import Theorems.hex_9f.hex_d3.Thm_BOLDSelect_Balance_gammaRate_gaussian
import Theorems.hex_06.hex_94.Thm_BOLDSelect_Balance_bold_learns_optimality_conditions_gaussian
import Theorems.hex_b9.hex_93.Thm_BOLDSelect_Balance_bold_consistency_gaussian
import Theorems.hex_f0.hex_c6.Thm_BOLDSelect_Balance_sampleMean_tendsto

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

lemma gau_spos {M : ℕ} (s : Fin M → ℝ≥0) (hs : ∀ x, s x ≠ 0) (x : Fin M) : 0 < (s x : ℝ) :=
  lt_of_le_of_ne (s x).2 (fun h => hs x (by exact_mod_cast h.symm))

lemma gau_toReal {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0)
    (hs : ∀ x, s x ≠ 0) (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x)) (x : Fin M) (u θ : ℝ) :
    (rateI Fam x u θ).toReal = (u - θ) ^ 2 / (2 * (s x : ℝ)) := by
  rw [rateI_gaussian Fam s hs hFam, EReal.toReal_coe]

lemma gau_rateE {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0)
    (hs : ∀ x, s x ≠ 0) (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x)) (x : Fin M) (u θ : ℝ) :
    rateE Fam x u θ = ENNReal.ofReal ((u - θ) ^ 2 / (2 * (s x : ℝ))) := by
  unfold rateE
  rw [rateI_gaussian Fam s hs hFam, EReal.toENNReal_of_ne_top (EReal.coe_ne_top _),
    EReal.toReal_coe]

lemma gau_rateD {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0)
    (hs : ∀ x, s x ≠ 0) (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x)) (x : Fin M) (u θ : ℝ) :
    rateD Fam x u θ = (u - θ) / (s x : ℝ) := by
  have hv := gau_spos s hs x
  unfold rateD
  have hf : (fun v => (rateI Fam x v θ).toReal) = fun v => (v - θ) ^ 2 / (2 * (s x : ℝ)) := by
    funext v; exact gau_toReal Fam s hs hFam x v θ
  rw [hf]
  have hd : HasDerivAt (fun v => (v - θ) ^ 2 / (2 * (s x : ℝ)))
      ((2 : ℕ) * (u - θ) ^ (2 - 1) * 1 / (2 * (s x : ℝ))) u :=
    (((hasDerivAt_id u).sub_const θ).pow 2).div_const _
  rw [hd.deriv]
  field_simp
  push_cast
  ring

lemma gau_root {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0)
    (hs : ∀ x, s x ≠ 0) (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x))
    (N : Fin M → ℕ) (θ : Fin M → ℝ) (x y : Fin M) (hx : 0 < N x) (hy : 0 < N y) :
    root Fam N θ x y = ((N x : ℝ) / s x * θ x + (N y : ℝ) / s y * θ y) /
      ((N x : ℝ) / s x + (N y : ℝ) / s y) := by
  have hvx := gau_spos s hs x
  have hvy := gau_spos s hs y
  have hNx : (0 : ℝ) < N x := by exact_mod_cast hx
  have hNy : (0 : ℝ) < N y := by exact_mod_cast hy
  set A : ℝ := (N x : ℝ) / s x with hA
  set B : ℝ := (N y : ℝ) / s y with hB
  have hApos : 0 < A := div_pos hNx hvx
  have hBpos : 0 < B := div_pos hNy hvy
  have key : ∀ c : ℝ, (N x : ℝ) * rateD Fam x c (θ x) + (N y : ℝ) * rateD Fam y c (θ y) = 0 ↔
      c = (A * θ x + B * θ y) / (A + B) := by
    intro c
    rw [gau_rateD Fam s hs hFam, gau_rateD Fam s hs hFam]
    have e : (N x : ℝ) * ((c - θ x) / s x) + (N y : ℝ) * ((c - θ y) / s y)
        = A * (c - θ x) + B * (c - θ y) := by rw [hA, hB]; ring
    rw [e, eq_div_iff (by positivity)]
    constructor <;> intro h <;> linarith
  have hmem : (A * θ x + B * θ y) / (A + B) ∈ Set.uIcc (θ x) (θ y) := by
    rcases le_total (θ x) (θ y) with h | h
    · rw [Set.uIcc_of_le h]
      constructor
      · rw [le_div_iff₀ (by positivity)]; nlinarith
      · rw [div_le_iff₀ (by positivity)]; nlinarith
    · rw [Set.uIcc_of_ge h]
      constructor
      · rw [le_div_iff₀ (by positivity)]; nlinarith
      · rw [div_le_iff₀ (by positivity)]; nlinarith
  have hex : ∃ u ∈ Set.uIcc (θ x) (θ y),
      (N x : ℝ) * rateD Fam x u (θ x) + (N y : ℝ) * rateD Fam y u (θ y) = 0 :=
    ⟨_, hmem, (key _).2 rfl⟩
  unfold root
  rw [dif_pos hex]
  exact (key _).1 hex.choose_spec.2

lemma gau_term {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0)
    (hs : ∀ x, s x ≠ 0) (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x))
    (N : Fin M → ℕ) (θ : Fin M → ℝ) (b x : Fin M) (hb : 0 < N b) (hx : 0 < N x)
    (hθ : θ x ≠ θ b) :
    rateE Fam b (root Fam N θ b x) (θ b) / rateE Fam x (root Fam N θ b x) (θ x)
      = ENNReal.ofReal ((N x : ℝ) ^ 2 * s b / ((s x : ℝ) * (N b : ℝ) ^ 2)) := by
  have hvx := gau_spos s hs x
  have hvb := gau_spos s hs b
  have hNx : (0 : ℝ) < N x := by exact_mod_cast hx
  have hNb : (0 : ℝ) < N b := by exact_mod_cast hb
  have hd : θ x - θ b ≠ 0 := sub_ne_zero.mpr hθ
  rw [gau_root Fam s hs hFam N θ b x hb hx, gau_rateE Fam s hs hFam, gau_rateE Fam s hs hFam]
  have hApos : 0 < (N b : ℝ) / s b := div_pos hNb hvb
  have hBpos : 0 < (N x : ℝ) / s x := div_pos hNx hvx
  have e1 : ((N b : ℝ) / s b * θ b + (N x : ℝ) / s x * θ x) / ((N b : ℝ) / s b + (N x : ℝ) / s x)
      - θ x = (N b : ℝ) / s b * (θ b - θ x) / ((N b : ℝ) / s b + (N x : ℝ) / s x) := by
    field_simp; ring
  have hq : 0 < (((N b : ℝ) / s b * θ b + (N x : ℝ) / s x * θ x) /
      ((N b : ℝ) / s b + (N x : ℝ) / s x) - θ x) ^ 2 / (2 * (s x : ℝ)) := by
    rw [e1]
    have : (θ b - θ x) ≠ 0 := fun h => hd (by linarith)
    positivity
  rw [← ENNReal.ofReal_div_of_pos hq]
  congr 1
  rw [e1]
  have e2 : ((N b : ℝ) / s b * θ b + (N x : ℝ) / s x * θ x) / ((N b : ℝ) / s b + (N x : ℝ) / s x)
      - θ b = (N x : ℝ) / s x * (θ x - θ b) / ((N b : ℝ) / s b + (N x : ℝ) / s x) := by
    field_simp; ring
  rw [e2]
  have : (θ b - θ x) ≠ 0 := fun h => hd (by linarith)
  field_simp
  ring


/-- pathwise translation of the limits of Theorems 3–4 into the normal forms (7)–(8) -/
lemma gau_path {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0)
    (hs : ∀ x, s x ≠ 0) (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ) (xstar : Fin M)
    (N : ℕ → Fin M → ℕ) (θ : ℕ → Fin M → ℝ)
    (hN : ∀ x, Tendsto (fun n => N n x) atTop atTop)
    (hθ : ∀ x, Tendsto (fun n => θ n x) atTop (𝓝 (μ x)))
    (hbal : Tendsto (fun n => balanceSum Fam (N n) (θ n) xstar) atTop (𝓝 1))
    (hgam : ∀ y z : Fin M, y ≠ xstar → z ≠ xstar →
      Tendsto (fun n => gammaRate Fam (N n) (θ n) xstar y / gammaRate Fam (N n) (θ n) xstar z)
        atTop (𝓝 1)) :
    Tendsto (fun n => (∑ x ∈ Finset.univ.erase xstar, ((N n x : ℝ) ^ 2 / s x)) /
        ((N n xstar : ℝ) ^ 2 / s xstar)) atTop (𝓝 1) ∧
      ∀ y z : Fin M, y ≠ xstar → z ≠ xstar →
        Tendsto (fun n =>
          ((θ n y - θ n xstar) ^ 2 / ((s xstar : ℝ) / N n xstar + (s y : ℝ) / N n y)) /
          ((θ n z - θ n xstar) ^ 2 / ((s xstar : ℝ) / N n xstar + (s z : ℝ) / N n z)))
          atTop (𝓝 1) := by
  have hpos : ∀ᶠ n in atTop, ∀ x, 0 < N n x := by
    rw [eventually_all]; intro x
    exact (hN x).eventually (eventually_ge_atTop 1)
  have hne : ∀ᶠ n in atTop, ∀ x, x ≠ xstar → θ n x ≠ θ n xstar := by
    rw [eventually_all]; intro x
    by_cases hx : x = xstar
    · exact Eventually.of_forall (fun _ h => absurd hx h)
    · have hlim : Tendsto (fun n => θ n x - θ n xstar) atTop (𝓝 (μ x - μ xstar)) :=
        (hθ x).sub (hθ xstar)
      have hd : μ x - μ xstar ≠ 0 := sub_ne_zero.mpr (fun h => hx (hμ h))
      filter_upwards [hlim.eventually_ne hd] with n hn _ h
      exact hn (by rw [h, sub_self])
  have hsb := gau_spos s hs xstar
  refine ⟨?_, fun y z hy hz => ?_⟩
  · have hT : Tendsto (fun n => (balanceSum Fam (N n) (θ n) xstar).toReal) atTop (𝓝 1) := by
      have := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hbal
      exact this
    refine hT.congr' ?_
    filter_upwards [hpos, hne] with n hp hn
    unfold balanceSum
    rw [Finset.sum_congr rfl (fun x hx => gau_term Fam s hs hFam (N n) (θ n) xstar x (hp xstar) (hp x)
      (hn x (Finset.ne_of_mem_erase hx)))]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => by
      have := gau_spos s hs x; positivity), ENNReal.toReal_ofReal (Finset.sum_nonneg (fun x _ => by
      have := gau_spos s hs x; positivity))]
    have hNb : (0 : ℝ) < N n xstar := by exact_mod_cast hp xstar
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have := gau_spos s hs x
    field_simp
  · have hT : Tendsto (fun n => (gammaRate Fam (N n) (θ n) xstar y /
        gammaRate Fam (N n) (θ n) xstar z).toReal) atTop (𝓝 1) := by
      have := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp (hgam y z hy hz)
      exact this
    refine hT.congr' ?_
    filter_upwards [hpos, hne] with n hp hn
    have hNb : (0 : ℝ) < N n xstar := by exact_mod_cast hp xstar
    have hNy : (0 : ℝ) < N n y := by exact_mod_cast hp y
    have hNz : (0 : ℝ) < N n z := by exact_mod_cast hp z
    have hvy := gau_spos s hs y
    have hvz := gau_spos s hs z
    have hdz : θ n z - θ n xstar ≠ 0 := sub_ne_zero.mpr (hn z hz)
    rw [gammaRate_gaussian Fam s hs hFam (N n) (θ n) xstar y (hp xstar) (hp y),
      gammaRate_gaussian Fam s hs hFam (N n) (θ n) xstar z (hp xstar) (hp z)]
    have hq : 0 < (θ n xstar - θ n z) ^ 2 / (2 * ((s xstar : ℝ) / N n xstar + (s z : ℝ) / N n z)) := by
      have : θ n xstar - θ n z ≠ 0 := fun h => hdz (by linarith)
      positivity
    rw [← ENNReal.ofReal_div_of_pos hq, ENNReal.toReal_ofReal (by positivity)]
    have e1 : (θ n xstar - θ n y) ^ 2 = (θ n y - θ n xstar) ^ 2 := by ring
    have e2 : (θ n xstar - θ n z) ^ 2 = (θ n z - θ n xstar) ^ 2 := by ring
    rw [e1, e2]
    have : (θ n z - θ n xstar) ^ 2 ≠ 0 := pow_ne_zero 2 hdz
    field_simp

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
    ∀ᵐ ω ∂P,
      Tendsto (fun n =>
        (∑ x ∈ Finset.univ.erase xstar, ((sampleCount (fun m => X m ω) n x : ℝ) ^ 2 / s x)) /
          ((sampleCount (fun m => X m ω) n xstar : ℝ) ^ 2 / s xstar)) atTop (𝓝 1) ∧
      ∀ y z : Fin M, y ≠ xstar → z ≠ xstar →
        Tendsto (fun n =>
          ((sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n y -
              sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n xstar) ^ 2 /
            ((s xstar : ℝ) / sampleCount (fun m => X m ω) n xstar +
              (s y : ℝ) / sampleCount (fun m => X m ω) n y)) /
          ((sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n z -
              sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n xstar) ^ 2 /
            ((s xstar : ℝ) / sampleCount (fun m => X m ω) n xstar +
              (s z : ℝ) / sampleCount (fun m => X m ω) n z))) atTop (𝓝 1) := by
  have hmain := bold_learns_optimality_conditions_gaussian hM P Fam s hs hFam μ hμ xstar hxstar
    W hW θ0 X hX
  have hcons := bold_consistency_gaussian hM P Fam s hs hFam μ hμ W hW θ0 X hX
  have hslln : ∀ᵐ ω ∂P, ∀ x, Tendsto (fun k : ℕ => (∑ j ∈ Finset.range k, W x j ω) / (k : ℝ))
      atTop (𝓝 (μ x)) := by
    rw [ae_all_iff]; intro x
    have hint : Integrable (W x 0) P := by
      have h1 : Integrable id (P.map (W x 0)) := by
        rw [hW.law x 0, hFam]
        exact (memLp_one_iff_integrable).1 (memLp_id_gaussianReal (μ := μ x) (v := s x) 1)
      exact (integrable_map_measure aestronglyMeasurable_id
        (hW.meas x 0).aemeasurable).1 h1
    have hindep : Pairwise (Function.onFun (fun f g => IndepFun f g P) (fun k => W x k)) := by
      intro i j hij
      have := hW.indep.indepFun (i := (x, i)) (j := (x, j)) (by simpa using hij)
      exact this
    have hident : ∀ i, IdentDistrib (W x i) (W x 0) P P := fun i =>
      { aemeasurable_fst := (hW.meas x i).aemeasurable
        aemeasurable_snd := (hW.meas x 0).aemeasurable
        map_eq := by rw [hW.law x i, hW.law x 0] }
    have hmean : P[W x 0] = μ x := by
      have : ∫ ω, W x 0 ω ∂P = ∫ t, t ∂(P.map (W x 0)) := by
        exact (integral_map (f := fun t : ℝ => t) (hW.meas x 0).aemeasurable
          aestronglyMeasurable_id).symm
      rw [this, hW.law x 0, hFam]
      exact integral_id_gaussianReal
    filter_upwards [strong_law_ae (fun k => W x k) hint hindep hident] with ω hω
    rw [hmean] at hω
    refine hω.congr (fun k => ?_)
    simp [smul_eq_mul, div_eq_inv_mul]
  filter_upwards [hmain, hcons, hslln] with ω h1 h2 h3
  exact gau_path Fam s hs hFam μ hμ xstar (fun n => sampleCount (fun m => X m ω) n)
    (fun n => sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n) h2
    (fun x => sampleMean_tendsto θ0 _ _ x (μ x) (h3 x) (h2 x)) h1.1 h1.2

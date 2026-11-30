-- Prove2me | solution 1 for EthierKurtz.K2aux.pathwise_main
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T19:32:37.363284+00:00
-- url     : https://prove2.me/submissions/54a54527-05b2-4078-a816-1cbfde36f562

import Theorems.hex_db.hex_1f.Thm_EthierKurtz_rightCont_martingale_stopped
import Theorems.hex_93.hex_21.Thm_EthierKurtz_diffusionExit_isStoppingTime
import Theorems.hex_29.hex_4e.Thm_EthierKurtz_path_integral_measurable
import Theorems.hex_63.hex_b7.Thm_EthierKurtz_diffusion_stopped_modulus
import Definitions.hex_34.hex_f7.Def_EthierKurtz_HasCadlagPaths
import Definitions.hex_67.hex_f1.Def_EthierKurtz_IsSourceLocalMartingale
import Definitions.hex_46.hex_83.Def_EthierKurtz_expectedStoppedMaxJump
import Definitions.hex_31.hex_ed.Def_EthierKurtz_diffusionExit
import Definitions.hex_8a.hex_3e.Def_EthierKurtz_diffusionDiscrepancy
import Definitions.hex_3a.hex_84.Def_EthierKurtz_diffusionMatrixOperator
import Definitions.hex_3e.hex_bb.Def_EthierKurtz_K2grid
import Theorems.hex_40.hex_d3.Thm_EthierKurtz_K2aux_intervalIntegrable_path

set_option autoImplicit true
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.K2aux
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- stopped càdlàg processes are càdlàg -/
lemma stopped_cadlag {E : Type*} [TopologicalSpace E] {X : ℝ≥0 → Ω → E}
    (hXpath : HasCadlagPaths X) (τ : Ω → WithTop ℝ≥0) :
    HasCadlagPaths (stoppedProcess X τ) := by
  intro w
  cases h : τ w with
  | top =>
    have : (fun s => stoppedProcess X τ s w) = fun s => X s w := by
      funext s
      show X (min (s : WithTop ℝ≥0) (τ w)).untopA w = X s w
      rw [h, min_top_right]; rfl
    rw [this]
    exact hXpath w
  | coe x =>
    have : (fun s => stoppedProcess X τ s w) = fun s => X (min s x) w := by
      funext s
      show X (min (s : WithTop ℝ≥0) (τ w)).untopA w = X (min s x) w
      rw [h, ← WithTop.coe_min]; rfl
    rw [this]
    refine ⟨fun v => ?_, fun v hv => ?_⟩
    · exact ContinuousWithinAt.comp (f := fun s => min s x) (g := fun u => X u w)
        ((hXpath w).1 (min v x))
        ((Continuous.min continuous_id continuous_const :
          Continuous fun v' : ℝ≥0 => min v' x).continuousWithinAt)
        (fun v' (hv' : v ≤ v') => (min_le_min_right x hv' : min v x ≤ min v' x))
    · by_cases hvx : v ≤ x
      · obtain ⟨a, ha⟩ := (hXpath w).2 v hv
        refine ⟨a, ha.congr' ?_⟩
        filter_upwards [self_mem_nhdsWithin] with v' hv'
        show X v' w = X (min v' x) w
        rw [min_eq_left (le_trans (le_of_lt hv') hvx)]
      · push Not at hvx
        refine ⟨X x w, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [Ioo_mem_nhdsLT hvx] with v' hv'
        show X x w = X (min v' x) w
        rw [min_eq_right hv'.1.le]

section gen
variable {E : Type*} [NormedAddCommGroup E]

variable [MeasurableSpace E] [BorelSpace E]

end gen

section incr
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [ProperSpace E]

lemma ae_lt_of_le (u' : ℝ) : ∀ᵐ x : ℝ, x ≠ u' := by
  have : ({u'}ᶜ : Set ℝ) ∈ ae volume := compl_mem_ae_iff.2 (measure_singleton u')
  exact Filter.mem_of_superset this fun x hx => hx

end incr

section extra
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

lemma gp_zero (s t : ℝ≥0) (N : ℕ) : gp s t N 0 = s := by simp [gp]

lemma gp_N (s t : ℝ≥0) (hst : s ≤ t) (N : ℕ) (hN : 0 < N) : gp s t N N = t := by
  rw [gp, mul_div_cancel₀ _ (by exact_mod_cast hN.ne')]
  exact add_tsub_cancel_of_le hst

lemma gp_mono (s t : ℝ≥0) (N : ℕ) {k l : ℕ} (h : k ≤ l) : gp s t N k ≤ gp s t N l := by
  unfold gp; gcongr

lemma gp_le (s t : ℝ≥0) (hst : s ≤ t) (N : ℕ) (hN : 0 < N) {k : ℕ} (hk : k ≤ N) :
    gp s t N k ≤ t :=
  (gp_mono s t N hk).trans (gp_N s t hst N hN).le

lemma gp_succ_sub (s t : ℝ≥0) (N k : ℕ) :
    ((gp s t N (k + 1) : ℝ) - gp s t N k) = ((t - s : ℝ≥0) : ℝ) / N := by
  simp only [gp, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_div]
  push_cast; ring

end extra

section k2h
variable {d : ℕ}

lemma sum_single_eq (Δ : EuclideanSpace ℝ (Fin d)) :
    Δ = ∑ i, Δ i • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [Pi.single_apply, mul_ite, Finset.sum_ite_eq]

lemma fderiv_eq_sum (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (Δ : EuclideanSpace ℝ (Fin d)) :
    L Δ = ∑ i, Δ i * L (EuclideanSpace.single i 1) := by
  conv_lhs => rw [sum_single_eq Δ]
  simp [map_sum, map_smul, smul_eq_mul]

lemma fderiv_single_apply (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ContDiff ℝ 2 f)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1) =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  rw [fderiv_clm_apply (hd x) (differentiableAt_const _)]
  simp

lemma fderiv2_eq_sum (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ContDiff ℝ 2 f)
    (z Δ Δ' : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fderiv ℝ f) z Δ Δ' = ∑ i, ∑ j, Δ i * Δ' j *
      fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single j 1)) z
        (EuclideanSpace.single i 1) := by
  simp_rw [fderiv_single_apply f hf]
  conv_lhs => rw [sum_single_eq Δ]
  simp only [map_sum, map_smul, ContinuousLinearMap.coe_sum', Finset.sum_apply,
    ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_eq_sum (fderiv ℝ (fderiv ℝ f) z (EuclideanSpace.single i 1)) Δ', Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma taylor2 (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ContDiff ℝ 2 f)
    (z Δ : EuclideanSpace ℝ (Fin d)) (c : ℝ)
    (hc : ∀ s ∈ Set.Icc (0:ℝ) 1,
      ‖fderiv ℝ (fderiv ℝ f) (z + s • Δ) - fderiv ℝ (fderiv ℝ f) z‖ ≤ c) :
    |f (z + Δ) - f z - fderiv ℝ f z Δ - (1/2) * fderiv ℝ (fderiv ℝ f) z Δ Δ| ≤ c * ‖Δ‖ ^ 2 := by
  set f1 := fderiv ℝ f with hf1
  set f2 := fderiv ℝ f1 with hf2
  have hd1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hd2 : Differentiable ℝ f1 :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hc0 : 0 ≤ c := (norm_nonneg (f2 (z + (0:ℝ) • Δ) - f2 z)).trans (hc 0 (by simp))
  set p : ℝ → EuclideanSpace ℝ (Fin d) := fun s => z + s • Δ with hpdef
  have hp : ∀ s, HasDerivAt p Δ s := fun s => by
    have : HasDerivAt (fun x : ℝ => z + x • Δ) Δ s := by
      simpa using ((hasDerivAt_id s).smul_const Δ).const_add z
    exact this
  have hfp : ∀ s, HasDerivAt (fun s => f (p s)) (f1 (p s) Δ) s := fun s =>
    (hd1 (p s)).hasFDerivAt.comp_hasDerivAt s (hp s)
  have hf1p : ∀ s, HasDerivAt (fun s => f1 (p s) Δ) (f2 (p s) Δ Δ) s := fun s => by
    have h1 := (hd2 (p s)).hasFDerivAt.clm_apply (hasFDerivAt_const Δ (p s))
    have := h1.comp_hasDerivAt s (hp s)
    exact this.congr_deriv (by simp [f2])
  set φ : ℝ → ℝ := fun s => f1 (p s) Δ - f1 z Δ - s * f2 z Δ Δ with hφdef
  have hφ : ∀ s, HasDerivAt φ (f2 (p s) Δ Δ - f2 z Δ Δ) s := fun s => by
    have := ((hf1p s).sub_const (f1 z Δ)).sub ((hasDerivAt_id s).mul_const (f2 z Δ Δ))
    exact this.congr_deriv (by simp)
  have hφb : ∀ s ∈ Set.Icc (0:ℝ) 1, |f2 (p s) Δ Δ - f2 z Δ Δ| ≤ c * ‖Δ‖ ^ 2 := by
    intro s hs
    have : f2 (p s) Δ Δ - f2 z Δ Δ = (f2 (p s) - f2 z) Δ Δ := by simp
    rw [this, ← Real.norm_eq_abs]
    calc ‖(f2 (p s) - f2 z) Δ Δ‖ ≤ ‖(f2 (p s) - f2 z) Δ‖ * ‖Δ‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖f2 (p s) - f2 z‖ * ‖Δ‖ * ‖Δ‖ := by
          gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ c * ‖Δ‖ * ‖Δ‖ := by gcongr; exact hc s hs
      _ = c * ‖Δ‖ ^ 2 := by ring
  have hφ1 := norm_image_sub_le_of_norm_deriv_le_segment' (f := φ) (a := 0) (b := 1)
    (fun s _ => (hφ s).hasDerivWithinAt)
    (fun s hs => by rw [Real.norm_eq_abs]; exact hφb s (Set.Ico_subset_Icc_self hs))
  have hφ0 : φ 0 = 0 := by simp [φ, p]
  set ψ : ℝ → ℝ := fun s => f (p s) - f z - s * f1 z Δ - s ^ 2 / 2 * f2 z Δ Δ with hψdef
  have hψ : ∀ s, HasDerivAt ψ (φ s) s := fun s => by
    have := (((hfp s).sub_const (f z)).sub ((hasDerivAt_id s).mul_const (f1 z Δ))).sub
      (((hasDerivAt_pow 2 s).div_const 2).mul_const (f2 z Δ Δ))
    exact this.congr_deriv (by simp only [hφdef]; norm_num <;> ring)
  have hψ1 := norm_image_sub_le_of_norm_deriv_le_segment' (f := ψ) (a := 0) (b := 1)
    (C := c * ‖Δ‖ ^ 2) (fun s _ => (hψ s).hasDerivWithinAt) (fun s hs => by
      have := hφ1 s (Set.Ico_subset_Icc_self hs)
      rw [hφ0, sub_zero, sub_zero] at this
      refine this.trans ?_
      have h1 : s ≤ 1 := hs.2.le
      have : 0 ≤ c * ‖Δ‖ ^ 2 := by positivity
      nlinarith) 1 (by simp)
  have hψ0 : ψ 0 = 0 := by simp [ψ, p]
  rw [hψ0, sub_zero, sub_zero, mul_one, Real.norm_eq_abs] at hψ1
  have : ψ 1 = f (z + Δ) - f z - f1 z Δ - (1/2) * f2 z Δ Δ := by
    simp only [ψ, p, one_smul]; ring
  rw [← this]; exact hψ1

section mart
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ}

end mart

end k2h

end EthierKurtz.K2aux

set_option autoImplicit true
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.K2aux

section path
variable {d : ℕ}

lemma stp_of_le {β : Type*} (x : ℝ≥0 → β) (θ : WithTop ℝ≥0) (u : ℝ≥0)
    (h : (u : WithTop ℝ≥0) ≤ θ) : stp x θ u = x u := by
  simp only [stp, min_eq_left h]; rfl

lemma stp_of_ge {β : Type*} (x : ℝ≥0 → β) (θ : WithTop ℝ≥0) (u c : ℝ≥0) (hc : θ = c)
    (h : c ≤ u) : stp x θ u = x c := by
  simp only [stp, hc, min_eq_right (WithTop.coe_le_coe.2 h)]; rfl

lemma Gf_eq (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    diffusionMatrixOperator a b f z =
      (1 / 2) * ∑ i, ∑ j, a z i j * pd2 f i j z + ∑ i, b z i * pd f i z := by
  unfold diffusionMatrixOperator pd pd2
  rw [fderiv_eq_sum (fderiv ℝ f z) (b z)]

lemma abs_pd_sub_le (f : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d) (z z' : EuclideanSpace ℝ (Fin d)) :
    |pd f i z - pd f i z'| ≤ ‖fderiv ℝ f z - fderiv ℝ f z'‖ := by
  unfold pd
  rw [← ContinuousLinearMap.sub_apply, ← Real.norm_eq_abs]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [EuclideanSpace.norm_single, norm_one, mul_one]

lemma abs_pd_le (f : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d) (z : EuclideanSpace ℝ (Fin d)) :
    |pd f i z| ≤ ‖fderiv ℝ f z‖ := by
  unfold pd
  rw [← Real.norm_eq_abs]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [EuclideanSpace.norm_single, norm_one, mul_one]

lemma abs_pd2_sub_le (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ContDiff ℝ 2 f) (i j : Fin d)
    (z z' : EuclideanSpace ℝ (Fin d)) :
    |pd2 f i j z - pd2 f i j z'| ≤ ‖fderiv ℝ (fderiv ℝ f) z - fderiv ℝ (fderiv ℝ f) z'‖ := by
  unfold pd2
  rw [fderiv_single_apply f hf, fderiv_single_apply f hf, ← ContinuousLinearMap.sub_apply,
    ← ContinuousLinearMap.sub_apply, ← Real.norm_eq_abs]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [EuclideanSpace.norm_single, norm_one, mul_one]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [EuclideanSpace.norm_single, norm_one, mul_one]

lemma abs_pd2_le (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ContDiff ℝ 2 f) (i j : Fin d)
    (z : EuclideanSpace ℝ (Fin d)) :
    |pd2 f i j z| ≤ ‖fderiv ℝ (fderiv ℝ f) z‖ := by
  have := abs_pd2_sub_le f hf i j z 0
  have h0 : pd2 f i j z = (pd2 f i j z - pd2 f i j 0) + pd2 f i j 0 := by ring
  unfold pd2 at *
  rw [fderiv_single_apply f hf, ← Real.norm_eq_abs]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [EuclideanSpace.norm_single, norm_one, mul_one]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [EuclideanSpace.norm_single, norm_one, mul_one]

lemma continuous_pd (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ContDiff ℝ 2 f) (i : Fin d) :
    Continuous (pd f i) :=
  (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const

lemma continuous_pd2 (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ContDiff ℝ 2 f) (i j : Fin d) :
    Continuous (pd2 f i j) := by
  have e : pd2 f i j = fun z =>
      fderiv ℝ (fderiv ℝ f) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    funext z; exact fderiv_single_apply f hf z i j
  rw [e]
  have h2 : Continuous (fun z => fderiv ℝ (fderiv ℝ f) z) :=
    (hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  exact (h2.clm_apply continuous_const).clm_apply continuous_const

lemma continuous_Gf (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ha : Continuous a)
    (hb : Continuous b) (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ContDiff ℝ 2 f) :
    Continuous (diffusionMatrixOperator a b f) := by
  have e : diffusionMatrixOperator a b f = fun z =>
      (1 / 2) * ∑ i, ∑ j, a z i j * pd2 f i j z + ∑ i, b z i * pd f i z := by
    funext z; exact Gf_eq a b f z
  rw [e]
  refine (continuous_const.mul (continuous_finset_sum _ fun i _ =>
    continuous_finset_sum _ fun j _ => ?_)).add (continuous_finset_sum _ fun i _ => ?_)
  · exact ((continuous_apply j).comp ((continuous_apply i).comp ha)).mul (continuous_pd2 f hf i j)
  · exact ((PiLp.continuous_apply 2 _ i).comp hb).mul (continuous_pd f hf i)

/-- measurability of the "before θ" set in ℝ -/
lemma measurableSet_before (θ : WithTop ℝ≥0) :
    MeasurableSet {v : ℝ | (v.toNNReal : WithTop ℝ≥0) < θ} := by
  cases θ with
  | top => simp only [WithTop.coe_lt_top, Set.setOf_true, MeasurableSet.univ]
  | coe c =>
    have : {v : ℝ | (v.toNNReal : WithTop ℝ≥0) < (c : WithTop ℝ≥0)} =
        Real.toNNReal ⁻¹' Set.Iio c := by
      ext v; simp only [Set.mem_setOf_eq, WithTop.coe_lt_coe, Set.mem_preimage, Set.mem_Iio]
    rw [this]; exact measurable_real_toNNReal measurableSet_Iio

lemma stp_integral_eq (g : ℝ → ℝ) (hg : ∀ a b : ℝ, IntervalIntegrable g volume a b)
    (θ : WithTop ℝ≥0) (u : ℝ≥0) :
    stp (fun u : ℝ≥0 => ∫ v in (0 : ℝ)..(u : ℝ), g v) θ u =
      ∫ v in (0 : ℝ)..(u : ℝ), {v : ℝ | (v.toNNReal : WithTop ℝ≥0) < θ}.indicator g v := by
  cases θ with
  | top =>
    simp only [stp, min_top_right, WithTop.coe_lt_top, Set.setOf_true, Set.indicator_univ]
    rfl
  | coe c =>
    have hind : ∀ a b : ℝ, IntervalIntegrable
        ({v : ℝ | (v.toNNReal : WithTop ℝ≥0) < (c : WithTop ℝ≥0)}.indicator g) volume a b := by
      intro a b
      have h := hg a b
      rw [intervalIntegrable_iff] at h ⊢
      exact h.indicator (measurableSet_before _)
    rcases le_total u c with huc | hcu
    · rw [stp_of_le _ _ _ (WithTop.coe_le_coe.2 huc)]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_lt_of_le (c : ℝ)] with v hv hvI
      rw [Set.uIoc_of_le (NNReal.coe_nonneg u)] at hvI
      have hv0 : 0 ≤ v := hvI.1.le
      have : (v.toNNReal : WithTop ℝ≥0) < (c : WithTop ℝ≥0) := by
        rw [WithTop.coe_lt_coe, ← NNReal.coe_lt_coe, Real.coe_toNNReal _ hv0]
        exact lt_of_le_of_ne (hvI.2.trans (by exact_mod_cast huc)) hv
      rw [Set.indicator_of_mem (show v ∈ {v : ℝ | (v.toNNReal : WithTop ℝ≥0) < c} from this)]
    · rw [stp_of_ge _ _ _ c rfl hcu]
      rw [← intervalIntegral.integral_add_adjacent_intervals (hind 0 c) (hind c u)]
      have h2 : ∫ v in (c : ℝ)..(u : ℝ),
          {v : ℝ | (v.toNNReal : WithTop ℝ≥0) < (c : WithTop ℝ≥0)}.indicator g v = 0 := by
        refine intervalIntegral.integral_zero_ae ?_
        refine Eventually.of_forall fun v hvI => ?_
        rw [Set.uIoc_of_le (show (c : ℝ) ≤ u from hcu)] at hvI
        have hv0 : 0 ≤ v := le_trans c.2 hvI.1.le
        refine Set.indicator_of_notMem ?_ _
        simp only [Set.mem_setOf_eq, WithTop.coe_lt_coe, not_lt]
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hv0]; exact hvI.1.le
      rw [h2, add_zero]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_lt_of_le (c : ℝ)] with v hv hvI
      rw [Set.uIoc_of_le (NNReal.coe_nonneg c)] at hvI
      have hv0 : 0 ≤ v := hvI.1.le
      have : (v.toNNReal : WithTop ℝ≥0) < (c : WithTop ℝ≥0) := by
        rw [WithTop.coe_lt_coe, ← NNReal.coe_lt_coe, Real.coe_toNNReal _ hv0]
        exact lt_of_le_of_ne hvI.2 hv
      rw [Set.indicator_of_mem (show v ∈ {v : ℝ | (v.toNNReal : WithTop ℝ≥0) < c} from this)]

end path

section riem
variable {d : ℕ}

lemma cadlag_stp {β : Type*} [TopologicalSpace β] {x : ℝ≥0 → β}
    (hxr : ∀ t, ContinuousWithinAt x (Set.Ici t) t)
    (hxl : ∀ t : ℝ≥0, 0 < t → ∃ a, Tendsto x (𝓝[<] t) (𝓝 a)) (θ : WithTop ℝ≥0) :
    (∀ t, ContinuousWithinAt (stp x θ) (Set.Ici t) t) ∧
      ∀ t : ℝ≥0, 0 < t → ∃ a, Tendsto (stp x θ) (𝓝[<] t) (𝓝 a) :=
  stopped_cadlag (Ω := Unit) (X := fun u (_ : Unit) => x u) (fun _ => ⟨hxr, hxl⟩) (fun _ => θ) ()

lemma ii_sum {ι : Type*} (s : Finset ι) {g : ι → ℝ → ℝ} {a b : ℝ}
    (h : ∀ i ∈ s, IntervalIntegrable (g i) volume a b) :
    IntervalIntegrable (fun v => ∑ i ∈ s, g i v) volume a b := by
  have := IntervalIntegrable.sum s h
  rwa [Finset.sum_fn] at this

lemma abs_mul_le_of_le {p q A B : ℝ} (hp : |p| ≤ A) (hq : |q| ≤ B) : |p * q| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul hp hq (abs_nonneg _) ((abs_nonneg _).trans hp)

lemma riemann_bound (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ha : Continuous a)
    (hb : Continuous b) (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ContDiff ℝ 2 f)
    (x : ℝ≥0 → EuclideanSpace ℝ (Fin d)) (hxr : ∀ t, ContinuousWithinAt x (Set.Ici t) t)
    (hxl : ∀ t : ℝ≥0, 0 < t → ∃ a, Tendsto x (𝓝[<] t) (𝓝 a))
    (θ : WithTop ℝ≥0) (r : ℝ) (hxθ : ∀ v : ℝ≥0, (v : WithTop ℝ≥0) < θ → ‖x v‖ < r)
    (s t : ℝ≥0) (hst : s ≤ t) (N : ℕ) (hN : 0 < N) (ε : ℝ)
    (hgrid : ∀ k < N, ∀ v : ℝ≥0, gp s t N k ≤ v → v < gp s t N (k + 1) →
      (v : WithTop ℝ≥0) < θ → ‖x v - x (gp s t N k)‖ ≤ ε)
    (Cb Ca ω1 ω2 G ρ : ℝ) (hCb : ∀ z, ‖z‖ ≤ r → ‖b z‖ ≤ Cb)
    (hCa : ∀ z, ‖z‖ ≤ r → ∀ i j, |a z i j| ≤ Ca)
    (hω1 : ∀ z z', dist z z' ≤ ε → ‖fderiv ℝ f z - fderiv ℝ f z'‖ ≤ ω1)
    (hω2 : ∀ z z', dist z z' ≤ ε →
      ‖fderiv ℝ (fderiv ℝ f) z - fderiv ℝ (fderiv ℝ f) z'‖ ≤ ω2)
    (hCbp : 0 ≤ Cb) (hCap : 0 ≤ Ca) (hω1p : 0 ≤ ω1) (hω2p : 0 ≤ ω2)
    (hG : ∀ z, |diffusionMatrixOperator a b f z| ≤ G)
    (hvan : ∀ z, ρ < ‖z‖ → diffusionMatrixOperator a b f z = 0) :
    |∑ k ∈ Finset.range N,
        (∑ i, pd f i (stp x θ (gp s t N k)) *
            (stp (fun u : ℝ≥0 => ∫ v in (0 : ℝ)..(u : ℝ), b (x v.toNNReal) i) θ (gp s t N (k + 1)) -
              stp (fun u : ℝ≥0 => ∫ v in (0 : ℝ)..(u : ℝ), b (x v.toNNReal) i) θ (gp s t N k)) +
          (1 / 2) * ∑ i, ∑ j, pd2 f i j (stp x θ (gp s t N k)) *
            (stp (fun u : ℝ≥0 => ∫ v in (0 : ℝ)..(u : ℝ), a (x v.toNNReal) i j) θ
                (gp s t N (k + 1)) -
              stp (fun u : ℝ≥0 => ∫ v in (0 : ℝ)..(u : ℝ), a (x v.toNNReal) i j) θ
                (gp s t N k))) -
      ∫ u in (s : ℝ)..(t : ℝ), diffusionMatrixOperator a b f (stp x θ u.toNNReal)| ≤
      ((t : ℝ) - s) * (d * ω1 * Cb + (d : ℝ) ^ 2 * Ca * ω2) +
        ((t : ℝ) - s) * G *
          (if θ < (t : WithTop ℝ≥0) ∧ ‖x θ.untopA‖ ≤ ρ then 1 else 0) := by
  classical
  set S : Set ℝ := {v : ℝ | (v.toNNReal : WithTop ℝ≥0) < θ} with hSdef
  have hSm : MeasurableSet S := measurableSet_before θ
  set gb : Fin d → ℝ → ℝ := fun i v => b (x v.toNNReal) i with hgbdef
  set ga : Fin d → Fin d → ℝ → ℝ := fun i j v => a (x v.toNNReal) i j with hgadef
  set Gz : ℝ → ℝ := fun v => diffusionMatrixOperator a b f (stp x θ v.toNNReal) with hGzdef
  have hgb : ∀ i a' b', IntervalIntegrable (gb i) volume a' b' := fun i a' b' =>
    intervalIntegrable_path hxr hxl ((PiLp.continuous_apply 2 _ i).comp hb) a' b'
  have hga : ∀ i j a' b', IntervalIntegrable (ga i j) volume a' b' := fun i j a' b' =>
    intervalIntegrable_path hxr hxl ((continuous_apply j).comp ((continuous_apply i).comp ha)) a' b'
  have hGz : ∀ a' b', IntervalIntegrable Gz volume a' b' := fun a' b' =>
    intervalIntegrable_path (cadlag_stp hxr hxl θ).1 (cadlag_stp hxr hxl θ).2
      (continuous_Gf a b ha hb f hf) a' b'
  have hgbS : ∀ i a' b', IntervalIntegrable (S.indicator (gb i)) volume a' b' := by
    intro i a' b'; have h := hgb i a' b'; rw [intervalIntegrable_iff] at h ⊢
    exact h.indicator hSm
  have hgaS : ∀ i j a' b', IntervalIntegrable (S.indicator (ga i j)) volume a' b' := by
    intro i j a' b'; have h := hga i j a' b'; rw [intervalIntegrable_iff] at h ⊢
    exact h.indicator hSm
  have hdb : ∀ i (u u' : ℝ≥0),
      stp (fun u : ℝ≥0 => ∫ v in (0 : ℝ)..(u : ℝ), b (x v.toNNReal) i) θ u' -
        stp (fun u : ℝ≥0 => ∫ v in (0 : ℝ)..(u : ℝ), b (x v.toNNReal) i) θ u =
        ∫ v in (u : ℝ)..(u' : ℝ), S.indicator (gb i) v := by
    intro i u u'
    rw [stp_integral_eq (gb i) (hgb i), stp_integral_eq (gb i) (hgb i)]
    exact intervalIntegral.integral_interval_sub_left (hgbS i _ _) (hgbS i _ _)
  have hda : ∀ i j (u u' : ℝ≥0),
      stp (fun u : ℝ≥0 => ∫ v in (0 : ℝ)..(u : ℝ), a (x v.toNNReal) i j) θ u' -
        stp (fun u : ℝ≥0 => ∫ v in (0 : ℝ)..(u : ℝ), a (x v.toNNReal) i j) θ u =
        ∫ v in (u : ℝ)..(u' : ℝ), S.indicator (ga i j) v := by
    intro i j u u'
    rw [stp_integral_eq (ga i j) (hga i j), stp_integral_eq (ga i j) (hga i j)]
    exact intervalIntegral.integral_interval_sub_left (hgaS i j _ _) (hgaS i j _ _)
  have hsplit : ∫ u in (s : ℝ)..(t : ℝ), Gz u =
      ∑ k ∈ Finset.range N, ∫ u in (gp s t N k : ℝ)..(gp s t N (k + 1) : ℝ), Gz u := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun k => (gp s t N k : ℝ))
      (fun k _ => hGz _ _)]
    simp only [gp_zero, gp_N s t hst N hN]
  set φ : ℕ → ℝ → ℝ := fun k v =>
    (∑ i, pd f i (stp x θ (gp s t N k)) * S.indicator (gb i) v +
      (1 / 2) * ∑ i, ∑ j, pd2 f i j (stp x θ (gp s t N k)) * S.indicator (ga i j) v) - Gz v
    with hφdef
  have hφint : ∀ k, (∑ i, pd f i (stp x θ (gp s t N k)) *
        (∫ v in (gp s t N k : ℝ)..(gp s t N (k + 1) : ℝ), S.indicator (gb i) v) +
      (1 / 2) * ∑ i, ∑ j, pd2 f i j (stp x θ (gp s t N k)) *
        (∫ v in (gp s t N k : ℝ)..(gp s t N (k + 1) : ℝ), S.indicator (ga i j) v)) -
      ∫ v in (gp s t N k : ℝ)..(gp s t N (k + 1) : ℝ), Gz v =
      ∫ v in (gp s t N k : ℝ)..(gp s t N (k + 1) : ℝ), φ k v := by
    intro k
    have i1 : IntervalIntegrable (fun v => ∑ i, pd f i (stp x θ (gp s t N k)) *
        S.indicator (gb i) v) volume (gp s t N k) (gp s t N (k + 1)) :=
      ii_sum _ (g := fun i v => pd f i (stp x θ (gp s t N k)) * S.indicator (gb i) v)
        fun i _ => (hgbS i _ _).const_mul _
    have i2 : IntervalIntegrable (fun v => (1 / 2) * ∑ i, ∑ j, pd2 f i j (stp x θ (gp s t N k)) *
        S.indicator (ga i j) v) volume (gp s t N k) (gp s t N (k + 1)) :=
      (ii_sum _ (g := fun i v => ∑ j, pd2 f i j (stp x θ (gp s t N k)) * S.indicator (ga i j) v)
        fun i _ => ii_sum _ (g := fun j v => pd2 f i j (stp x θ (gp s t N k)) *
          S.indicator (ga i j) v) fun j _ => (hgaS i j _ _).const_mul _).const_mul _
    simp only [hφdef]
    rw [intervalIntegral.integral_sub (i1.add i2) (hGz _ _), intervalIntegral.integral_add i1 i2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_finset_sum
        (fun i _ => (hgbS i _ _).const_mul _),
      intervalIntegral.integral_finset_sum (fun i _ => ii_sum _
        (g := fun j v => pd2 f i j (stp x θ (gp s t N k)) * S.indicator (ga i j) v)
        fun j _ => (hgaS i j _ _).const_mul _)]
    congr 2
    · exact Finset.sum_congr rfl fun i _ => (intervalIntegral.integral_const_mul _ _).symm
    · congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_finset_sum (fun j _ => (hgaS i j _ _).const_mul _)]
      exact Finset.sum_congr rfl fun j _ => (intervalIntegral.integral_const_mul _ _).symm
  have hexpr : (∑ k ∈ Finset.range N,
        (∑ i, pd f i (stp x θ (gp s t N k)) *
            (stp (fun u : ℝ≥0 => ∫ v in (0 : ℝ)..(u : ℝ), b (x v.toNNReal) i) θ (gp s t N (k + 1)) -
              stp (fun u : ℝ≥0 => ∫ v in (0 : ℝ)..(u : ℝ), b (x v.toNNReal) i) θ (gp s t N k)) +
          (1 / 2) * ∑ i, ∑ j, pd2 f i j (stp x θ (gp s t N k)) *
            (stp (fun u : ℝ≥0 => ∫ v in (0 : ℝ)..(u : ℝ), a (x v.toNNReal) i j) θ
                (gp s t N (k + 1)) -
              stp (fun u : ℝ≥0 => ∫ v in (0 : ℝ)..(u : ℝ), a (x v.toNNReal) i j) θ
                (gp s t N k))) -
      ∫ u in (s : ℝ)..(t : ℝ), diffusionMatrixOperator a b f (stp x θ u.toNNReal)) =
      ∑ k ∈ Finset.range N, ∫ v in (gp s t N k : ℝ)..(gp s t N (k + 1) : ℝ), φ k v := by
    rw [show (∫ u in (s : ℝ)..(t : ℝ), diffusionMatrixOperator a b f (stp x θ u.toNNReal)) =
      ∫ u in (s : ℝ)..(t : ℝ), Gz u from rfl, hsplit, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hφint k]
    simp only [hdb, hda]
  rw [hexpr]
  set ind : ℝ := if θ < (t : WithTop ℝ≥0) ∧ ‖x θ.untopA‖ ≤ ρ then 1 else 0 with hind
  have hG0 : 0 ≤ G := (abs_nonneg _).trans (hG 0)
  have hind0 : 0 ≤ ind := by rw [hind]; split_ifs <;> norm_num
  set K : ℝ := d * ω1 * Cb + (d : ℝ) ^ 2 * Ca * ω2 + G * ind with hKdef
  have hpt : ∀ k < N, ∀ v : ℝ, (gp s t N k : ℝ) < v → v < gp s t N (k + 1) → |φ k v| ≤ K := by
    intro k hk v hv1 hv2
    have hv0 : 0 ≤ v := le_trans (gp s t N k).2 hv1.le
    set w : ℝ≥0 := v.toNNReal with hw
    have hwv : (w : ℝ) = v := Real.coe_toNNReal _ hv0
    have hw1 : gp s t N k < w := by rw [← NNReal.coe_lt_coe, hwv]; exact hv1
    have hw2 : w < gp s t N (k + 1) := by rw [← NNReal.coe_lt_coe, hwv]; exact hv2
    by_cases hvS : v ∈ S
    · have hwθ : (w : WithTop ℝ≥0) < θ := hvS
      have hk0 : stp x θ (gp s t N k) = x (gp s t N k) :=
        stp_of_le _ _ _ ((WithTop.coe_le_coe.2 hw1.le).trans hwθ.le)
      have hGzv : Gz v = diffusionMatrixOperator a b f (x w) := by
        simp only [hGzdef]; rw [stp_of_le _ _ _ hwθ.le]
      have hxw : ‖x w‖ ≤ r := (hxθ w hwθ).le
      have hdist : dist (x (gp s t N k)) (x w) ≤ ε := by
        rw [dist_eq_norm, norm_sub_rev]; exact hgrid k hk w hw1.le hw2 hwθ
      have he : φ k v = ∑ i, (pd f i (x (gp s t N k)) - pd f i (x w)) * b (x w) i +
          (1 / 2) * ∑ i, ∑ j, (pd2 f i j (x (gp s t N k)) - pd2 f i j (x w)) * a (x w) i j := by
        simp only [hφdef, hGzv, Gf_eq, hk0, Set.indicator_of_mem hvS, hgbdef, hgadef]
        simp only [sub_mul, Finset.sum_sub_distrib, mul_sub]
        rw [show (fun i => b (x w) i * pd f i (x w)) = fun i => pd f i (x w) * b (x w) i from
          funext fun i => mul_comm _ _]
        have : ∀ i j, a (x w) i j * pd2 f i j (x w) = pd2 f i j (x w) * a (x w) i j :=
          fun i j => mul_comm _ _
        simp only [this]
        ring
      rw [he]
      have h1 : |∑ i, (pd f i (x (gp s t N k)) - pd f i (x w)) * b (x w) i| ≤ d * ω1 * Cb := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have : ∀ i ∈ Finset.univ, |(pd f i (x (gp s t N k)) - pd f i (x w)) * b (x w) i| ≤
            ω1 * Cb := fun i _ => abs_mul_le_of_le
          ((abs_pd_sub_le f i _ _).trans (hω1 _ _ hdist))
          ((show |b (x w) i| ≤ ‖b (x w)‖ by
            rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le (b (x w)) i).trans (hCb _ hxw))
        refine (Finset.sum_le_sum this).trans ?_
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring_nf; exact le_rfl
      have h2 : |(1 / 2) * ∑ i, ∑ j, (pd2 f i j (x (gp s t N k)) - pd2 f i j (x w)) *
          a (x w) i j| ≤ (d : ℝ) ^ 2 * Ca * ω2 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have hs : |∑ i, ∑ j, (pd2 f i j (x (gp s t N k)) - pd2 f i j (x w)) * a (x w) i j| ≤
            (d : ℝ) ^ 2 * (ω2 * Ca) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have : ∀ i ∈ Finset.univ, |∑ j, (pd2 f i j (x (gp s t N k)) - pd2 f i j (x w)) *
              a (x w) i j| ≤ d * (ω2 * Ca) := by
            intro i _
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            have : ∀ j ∈ Finset.univ, |(pd2 f i j (x (gp s t N k)) - pd2 f i j (x w)) *
                a (x w) i j| ≤ ω2 * Ca := fun j _ => abs_mul_le_of_le
              ((abs_pd2_sub_le f hf i j _ _).trans (hω2 _ _ hdist)) (hCa _ hxw i j)
            refine (Finset.sum_le_sum this).trans ?_
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            exact le_rfl
          refine (Finset.sum_le_sum this).trans ?_
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring_nf; exact le_rfl
        have hp : 0 ≤ (d : ℝ) ^ 2 * Ca * ω2 := by positivity
        nlinarith
      have h3 : 0 ≤ G * ind := mul_nonneg hG0 hind0
      calc _ ≤ _ := abs_add_le _ _
        _ ≤ d * ω1 * Cb + (d : ℝ) ^ 2 * Ca * ω2 := add_le_add h1 h2
        _ ≤ K := by rw [hKdef]; linarith
    · have hθw : θ ≤ (w : WithTop ℝ≥0) := not_lt.1 hvS
      obtain ⟨c, hc'⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top hθw)
      have hc : θ = c := hc'.symm
      have hcw : c ≤ w := by rw [hc] at hθw; exact_mod_cast hθw
      have hGzv : Gz v = diffusionMatrixOperator a b f (x c) := by
        simp only [hGzdef]; rw [stp_of_ge _ _ _ c hc hcw]
      have he : φ k v = - diffusionMatrixOperator a b f (x c) := by
        simp only [hφdef, hGzv, Set.indicator_of_notMem hvS, mul_zero, Finset.sum_const_zero,
          zero_add]; ring
      rw [he, abs_neg]
      have hct : c < t := lt_of_le_of_lt hcw (lt_of_lt_of_le hw2 (gp_le s t hst N hN hk))
      have hpos : 0 ≤ d * ω1 * Cb + (d : ℝ) ^ 2 * Ca * ω2 := by positivity
      by_cases hρc : ‖x c‖ ≤ ρ
      · have : ind = 1 := by
          rw [hind, if_pos]; refine ⟨?_, ?_⟩
          · rw [hc]; exact_mod_cast hct
          · rw [hc]; exact hρc
        rw [hKdef, this]; linarith [hG (x c)]
      · rw [hvan _ (lt_of_not_ge hρc), abs_zero]
        rw [hKdef]; nlinarith
  have hk : ∀ k ∈ Finset.range N, |∫ v in (gp s t N k : ℝ)..(gp s t N (k + 1) : ℝ), φ k v| ≤
      K * (((t - s : ℝ≥0) : ℝ) / N) := by
    intro k hkN
    have hkN' := Finset.mem_range.1 hkN
    have hle : (gp s t N k : ℝ) ≤ gp s t N (k + 1) := by
      exact_mod_cast gp_mono s t N (Nat.le_succ k)
    have := intervalIntegral.norm_integral_le_of_norm_le_const_ae (a := (gp s t N k : ℝ))
      (b := (gp s t N (k + 1) : ℝ)) (C := K) (f := φ k) (by
        filter_upwards [ae_lt_of_le (gp s t N (k + 1) : ℝ)] with v hv hvI
        rw [Set.uIoc_of_le hle] at hvI
        rw [Real.norm_eq_abs]
        exact hpt k hkN' v hvI.1 (lt_of_le_of_ne hvI.2 hv))
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hle), gp_succ_sub] at this
    exact this
  calc _ ≤ ∑ k ∈ Finset.range N, |∫ v in (gp s t N k : ℝ)..(gp s t N (k + 1) : ℝ), φ k v| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range N, K * (((t - s : ℝ≥0) : ℝ) / N) := Finset.sum_le_sum hk
    _ = ((t : ℝ) - s) * (d * ω1 * Cb + (d : ℝ) ^ 2 * Ca * ω2) + ((t : ℝ) - s) * G * ind := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, NNReal.coe_sub hst, hKdef]
        field_simp

end riem

section incr2
variable {d : ℕ}

lemma rem_bound (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ContDiff ℝ 2 f)
    (z Δ : EuclideanSpace ℝ (Fin d)) (ε j ω2 C2 : ℝ) (hε : 0 < ε) (hj : 0 ≤ j)
    (hΔ : ‖Δ‖ ≤ ε + j)
    (hω2 : ∀ x y, dist x y ≤ 2 * ε →
      ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ ≤ ω2)
    (hC2 : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ C2) :
    |f (z + Δ) - f z - ∑ i, Δ i * pd f i z - (1 / 2) * ∑ i, ∑ j', Δ i * Δ j' * pd2 f i j' z| ≤
      ω2 * ‖Δ‖ ^ 2 + 8 * C2 * j ^ 2 := by
  have e1 : fderiv ℝ f z Δ = ∑ i, Δ i * pd f i z := fderiv_eq_sum _ _
  have e2 : fderiv ℝ (fderiv ℝ f) z Δ Δ = ∑ i, ∑ j', Δ i * Δ j' * pd2 f i j' z :=
    fderiv2_eq_sum f hf z Δ Δ
  rw [← e1, ← e2]
  have hω0 : 0 ≤ ω2 := (norm_nonneg (fderiv ℝ (fderiv ℝ f) z - fderiv ℝ (fderiv ℝ f) z)).trans
    (hω2 z z (by rw [dist_self]; linarith))
  have hC0 : 0 ≤ C2 := (norm_nonneg (fderiv ℝ (fderiv ℝ f) z)).trans (hC2 z)
  by_cases h : ‖Δ‖ ≤ 2 * ε
  · have := taylor2 f hf z Δ ω2 (fun s hs => by
      refine hω2 _ _ ?_
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      nlinarith [norm_nonneg Δ, hs.2])
    nlinarith [sq_nonneg j]
  · push Not at h
    have := taylor2 f hf z Δ (2 * C2) (fun s _ =>
      (norm_sub_le (fderiv ℝ (fderiv ℝ f) (z + s • Δ)) (fderiv ℝ (fderiv ℝ f) z)).trans
        (by linarith [hC2 (z + s • Δ), hC2 z]))
    have hj2 : ‖Δ‖ ^ 2 ≤ 4 * j ^ 2 := by nlinarith [norm_nonneg Δ]
    nlinarith

lemma grid_incr_le (x : ℝ≥0 → EuclideanSpace ℝ (Fin d))
    (hxl : ∀ t : ℝ≥0, 0 < t → ∃ a, Tendsto x (𝓝[<] t) (𝓝 a)) (θ : WithTop ℝ≥0)
    (s t : ℝ≥0) (N k : ℕ) (ε : ℝ) (hε : 0 ≤ ε)
    (hgrid : ∀ v : ℝ≥0, gp s t N k ≤ v → v < gp s t N (k + 1) → (v : WithTop ℝ≥0) < θ →
      ‖x v - x (gp s t N k)‖ ≤ ε) :
    ∃ j : ℝ, 0 ≤ j ∧ (j = 0 ∨ ∃ v : ℝ≥0, 0 < v ∧ v ≤ gp s t N (k + 1) ∧
        (v : WithTop ℝ≥0) ≤ θ ∧ j = ‖x v - Function.leftLim x v‖) ∧
      ‖stp x θ (gp s t N (k + 1)) - stp x θ (gp s t N k)‖ ≤ ε + j := by
  by_cases heq : gp s t N (k + 1) ≤ gp s t N k
  · have : gp s t N (k + 1) = gp s t N k := le_antisymm heq (gp_mono s t N (Nat.le_succ k))
    exact ⟨0, le_rfl, Or.inl rfl, by rw [this, sub_self, norm_zero]; linarith⟩
  push Not at heq
  by_cases hθ : θ ≤ (gp s t N k : WithTop ℝ≥0)
  · obtain ⟨c, hc'⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top hθ)
    have hck : c ≤ gp s t N k := by rw [← hc'] at hθ; exact_mod_cast hθ
    rw [stp_of_ge x θ _ c hc'.symm hck, stp_of_ge x θ _ c hc'.symm (hck.trans heq.le)]
    exact ⟨0, le_rfl, Or.inl rfl, by rw [sub_self, norm_zero]; linarith⟩
  push Not at hθ
  obtain ⟨v, hkv, hv1, hvθ, hstp, hbefore⟩ : ∃ v : ℝ≥0, gp s t N k < v ∧ v ≤ gp s t N (k + 1) ∧
      (v : WithTop ℝ≥0) ≤ θ ∧ stp x θ (gp s t N (k + 1)) = x v ∧
      ∀ u : ℝ≥0, u < v → (u : WithTop ℝ≥0) < θ ∧ u < gp s t N (k + 1) := by
    by_cases h1 : (gp s t N (k + 1) : WithTop ℝ≥0) ≤ θ
    · exact ⟨gp s t N (k + 1), heq, le_rfl, h1, stp_of_le x θ _ h1, fun u hu =>
        ⟨lt_of_lt_of_le (WithTop.coe_lt_coe.2 hu) h1, hu⟩⟩
    · push Not at h1
      obtain ⟨c, hc'⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt h1)
      have hc1 : c < gp s t N (k + 1) := by rw [← hc'] at h1; exact_mod_cast h1
      have hkc : gp s t N k < c := by rw [← hc'] at hθ; exact_mod_cast hθ
      exact ⟨c, hkc, hc1.le, hc'.le, stp_of_ge x θ _ c hc'.symm hc1.le, fun u hu =>
        ⟨by rw [← hc']; exact_mod_cast hu, hu.trans hc1⟩⟩
  have hv0 : 0 < v := lt_of_le_of_lt bot_le hkv
  obtain ⟨L, hL⟩ := hxl v hv0
  have : (𝓝[<] v).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hv0⟩
  have hLl : Function.leftLim x v = L := leftLim_eq_of_tendsto hL
  have hLk : ‖L - x (gp s t N k)‖ ≤ ε := by
    refine le_of_tendsto ((hL.sub_const (x (gp s t N k))).norm) ?_
    filter_upwards [Ioo_mem_nhdsLT hkv] with u hu
    exact hgrid u hu.1.le (hbefore u hu.2).2 (hbefore u hu.2).1
  have hk0 : stp x θ (gp s t N k) = x (gp s t N k) := stp_of_le x θ _ hθ.le
  refine ⟨‖x v - L‖, norm_nonneg _, Or.inr ⟨v, hv0, hv1, hvθ, by rw [hLl]⟩, ?_⟩
  rw [hstp, hk0]
  calc ‖x v - x (gp s t N k)‖ ≤ ‖x v - L‖ + ‖L - x (gp s t N k)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε + ‖x v - L‖ := by linarith

end incr2

section pmain
variable {d : ℕ}

lemma alg_identity (f1 f0 : ℝ) (p : Fin d → ℝ) (q : Fin d → Fin d → ℝ) (z β ιb : Fin d → ℝ)
    (α κ : Fin d → Fin d → ℝ) :
    f1 - f0 - (∑ i, p i * (z i - β i) +
        (1 / 2) * ∑ i, ∑ j, q i j * ((z i - β i) * (z j - β j) - α i j)) =
      (f1 - f0 - ∑ i, z i * p i - (1 / 2) * ∑ i, ∑ j, z i * z j * q i j) +
        (∑ i, p i * ιb i + (1 / 2) * ∑ i, ∑ j, q i j * κ i j) +
        ∑ i, p i * (β i - ιb i) + (1 / 2) * ∑ i, ∑ j, q i j * (α i j - κ i j) +
        (1 / 2) * ∑ i, ∑ j, q i j * (z i * z j - (z i - β i) * (z j - β j)) := by
  have e1 : ∑ i, p i * (z i - β i) =
      ∑ i, z i * p i - ∑ i, p i * ιb i - ∑ i, p i * (β i - ιb i) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, ∑ j, q i j * ((z i - β i) * (z j - β j) - α i j) =
      ∑ i, ∑ j, z i * z j * q i j - ∑ i, ∑ j, q i j * κ i j - ∑ i, ∑ j, q i j * (α i j - κ i j) -
        ∑ i, ∑ j, q i j * (z i * z j - (z i - β i) * (z j - β j)) := by
    simp only [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e1, e2]; ring

end pmain

end EthierKurtz.K2aux

set_option autoImplicit true
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.K2aux

section martz
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}

end martz

end EthierKurtz.K2aux

set_option autoImplicit true
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.K2aux

section k2e
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}

end k2e

end EthierKurtz.K2aux

set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.K2aux

section k2f
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}

end k2f

end EthierKurtz.K2aux

set_option autoImplicit true
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.K2aux

section k2s
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}

end k2s

end EthierKurtz.K2aux

set_option autoImplicit true
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.K2aux

section gen
variable {d : ℕ}

end gen

end EthierKurtz.K2aux

open EthierKurtz EthierKurtz.K2aux
theorem solution {d : ℕ} (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ha : Continuous a)
    (hb : Continuous b) (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ContDiff ℝ 2 f)
    (x y : ℝ≥0 → EuclideanSpace ℝ (Fin d)) (α : ℝ≥0 → Matrix (Fin d) (Fin d) ℝ)
    (hxr : ∀ t, ContinuousWithinAt x (Set.Ici t) t)
    (hxl : ∀ t : ℝ≥0, 0 < t → ∃ a, Tendsto x (𝓝[<] t) (𝓝 a))
    (θ : WithTop ℝ≥0) (r : ℝ) (hxθ : ∀ v : ℝ≥0, (v : WithTop ℝ≥0) < θ → ‖x v‖ < r)
    (s t : ℝ≥0) (hst : s ≤ t) (N : ℕ) (hN : 0 < N) (ε : ℝ) (hε : 0 < ε)
    (hgrid : ∀ k < N, ∀ v : ℝ≥0, gp s t N k ≤ v → v < gp s t N (k + 1) →
      (v : WithTop ℝ≥0) < θ → ‖x v - x (gp s t N k)‖ ≤ ε)
    (J : ℝ) (hJ0 : 0 ≤ J) (hJ : ∀ v : ℝ≥0, 0 < v → v ≤ t → (v : WithTop ℝ≥0) ≤ θ →
      ‖x v - Function.leftLim x v‖ ^ 2 ≤ J)
    (C1 C2 Cb Ca ω1 ω2 G ρ : ℝ) (hC1 : ∀ z, ‖fderiv ℝ f z‖ ≤ C1)
    (hC2 : ∀ z, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ C2) (hCb : ∀ z, ‖z‖ ≤ r → ‖b z‖ ≤ Cb)
    (hCa : ∀ z, ‖z‖ ≤ r → ∀ i j, |a z i j| ≤ Ca)
    (hω1 : ∀ z z', dist z z' ≤ ε → ‖fderiv ℝ f z - fderiv ℝ f z'‖ ≤ ω1)
    (hω2 : ∀ z z', dist z z' ≤ 2 * ε →
      ‖fderiv ℝ (fderiv ℝ f) z - fderiv ℝ (fderiv ℝ f) z'‖ ≤ ω2)
    (hCbp : 0 ≤ Cb) (hCap : 0 ≤ Ca) (hω1p : 0 ≤ ω1)
    (hG : ∀ z, |diffusionMatrixOperator a b f z| ≤ G)
    (hvan : ∀ z, ρ < ‖z‖ → diffusionMatrixOperator a b f z = 0) :
    |(f (stp x θ t) - f (stp x θ s) -
        ∫ u in (s : ℝ)..(t : ℝ), diffusionMatrixOperator a b f (stp x θ u.toNNReal)) -
      ∑ k ∈ Finset.range N, martK f x y α θ s t N k| ≤
      (((t : ℝ) - s) * (d * ω1 * Cb + (d : ℝ) ^ 2 * Ca * ω2) +
        ((t : ℝ) - s) * G * (if θ < (t : WithTop ℝ≥0) ∧ ‖x θ.untopA‖ ≤ ρ then 1 else 0)) +
      ∑ k ∈ Finset.range N, (ω2 * ‖dZ x θ s t N k‖ ^ 2 +
        C1 * ∑ i, |dB y θ s t N k i - dIB b x θ s t N k i| +
        (1 / 2) * C2 * ∑ i, ∑ j, |dA α θ s t N k i j - dIA a x θ s t N k i j| +
        (1 / 2) * C2 * (2 * d * ε * betaK y θ s t N k + (d + 1) * betaK y θ s t N k ^ 2)) +
      N * (8 * C2 + (1 / 2) * C2 * d) * J := by
  have hω2' : ∀ z z', dist z z' ≤ ε →
      ‖fderiv ℝ (fderiv ℝ f) z - fderiv ℝ (fderiv ℝ f) z'‖ ≤ ω2 :=
    fun z z' h => hω2 z z' (by linarith)
  have hω2p : 0 ≤ ω2 := (norm_nonneg (fderiv ℝ (fderiv ℝ f) 0 - fderiv ℝ (fderiv ℝ f) 0)).trans
    (hω2 0 0 (by rw [dist_self]; linarith))
  have hC2p : 0 ≤ C2 := (norm_nonneg (fderiv ℝ (fderiv ℝ f) 0)).trans (hC2 0)
  have hR := riemann_bound a b ha hb f hf x hxr hxl θ r hxθ s t hst N hN ε hgrid Cb Ca ω1 ω2 G ρ
    hCb hCa hω1 hω2' hCbp hCap hω1p hω2p hG hvan
  set Riem := ∑ k ∈ Finset.range N,
        (∑ i, pd f i (stp x θ (gp s t N k)) *
            (stp (fun u : ℝ≥0 => ∫ v in (0 : ℝ)..(u : ℝ), b (x v.toNNReal) i) θ (gp s t N (k + 1)) -
              stp (fun u : ℝ≥0 => ∫ v in (0 : ℝ)..(u : ℝ), b (x v.toNNReal) i) θ (gp s t N k)) +
          (1 / 2) * ∑ i, ∑ j, pd2 f i j (stp x θ (gp s t N k)) *
            (stp (fun u : ℝ≥0 => ∫ v in (0 : ℝ)..(u : ℝ), a (x v.toNNReal) i j) θ
                (gp s t N (k + 1)) -
              stp (fun u : ℝ≥0 => ∫ v in (0 : ℝ)..(u : ℝ), a (x v.toNNReal) i j) θ
                (gp s t N k))) -
      ∫ u in (s : ℝ)..(t : ℝ), diffusionMatrixOperator a b f (stp x θ u.toNNReal) with hRiem
  -- remainder terms
  set Rk : ℕ → ℝ := fun k => f (stp x θ (gp s t N (k + 1))) - f (stp x θ (gp s t N k)) -
    ∑ i, dZ x θ s t N k i * pd f i (stp x θ (gp s t N k)) -
    (1 / 2) * ∑ i, ∑ j, dZ x θ s t N k i * dZ x θ s t N k j * pd2 f i j (stp x θ (gp s t N k))
    with hRk
  set Lk : ℕ → ℝ := fun k => ∑ i, pd f i (stp x θ (gp s t N k)) * dIB b x θ s t N k i +
    (1 / 2) * ∑ i, ∑ j, pd2 f i j (stp x θ (gp s t N k)) * dIA a x θ s t N k i j with hLk
  set Dk : ℕ → ℝ := fun k =>
    ∑ i, pd f i (stp x θ (gp s t N k)) * (dB y θ s t N k i - dIB b x θ s t N k i) +
    (1 / 2) * ∑ i, ∑ j, pd2 f i j (stp x θ (gp s t N k)) *
      (dA α θ s t N k i j - dIA a x θ s t N k i j) +
    (1 / 2) * ∑ i, ∑ j, pd2 f i j (stp x θ (gp s t N k)) *
      (dZ x θ s t N k i * dZ x θ s t N k j -
        (dZ x θ s t N k i - dB y θ s t N k i) * (dZ x θ s t N k j - dB y θ s t N k j)) with hDk
  have hid : ∀ k, f (stp x θ (gp s t N (k + 1))) - f (stp x θ (gp s t N k)) -
      martK f x y α θ s t N k = Rk k + Lk k + Dk k := by
    intro k
    simp only [martK, hRk, hLk, hDk]
    rw [alg_identity _ _ _ _ _ _ (fun i => dIB b x θ s t N k i)]
    ring
  have htel : f (stp x θ t) - f (stp x θ s) =
      ∑ k ∈ Finset.range N, (f (stp x θ (gp s t N (k + 1))) - f (stp x θ (gp s t N k))) := by
    rw [Finset.sum_range_sub (fun k => f (stp x θ (gp s t N k))), gp_zero, gp_N s t hst N hN]
  have hLsum : ∑ k ∈ Finset.range N, Lk k -
      ∫ u in (s : ℝ)..(t : ℝ), diffusionMatrixOperator a b f (stp x θ u.toNNReal) = Riem := by
    rw [hRiem]; rfl
  have hmain : (f (stp x θ t) - f (stp x θ s) -
        ∫ u in (s : ℝ)..(t : ℝ), diffusionMatrixOperator a b f (stp x θ u.toNNReal)) -
      ∑ k ∈ Finset.range N, martK f x y α θ s t N k =
      Riem + ∑ k ∈ Finset.range N, (Rk k + Dk k) := by
    rw [htel, ← hLsum]
    have : ∑ k ∈ Finset.range N, (f (stp x θ (gp s t N (k + 1))) - f (stp x θ (gp s t N k))) -
        ∑ k ∈ Finset.range N, martK f x y α θ s t N k =
        ∑ k ∈ Finset.range N, (Rk k + Lk k + Dk k) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ => hid k
    have h2 : ∑ k ∈ Finset.range N, (Rk k + Lk k + Dk k) =
        ∑ k ∈ Finset.range N, Lk k + ∑ k ∈ Finset.range N, (Rk k + Dk k) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
    calc _ = (∑ k ∈ Finset.range N, (f (stp x θ (gp s t N (k + 1))) - f (stp x θ (gp s t N k))) -
          ∑ k ∈ Finset.range N, martK f x y α θ s t N k) -
          ∫ u in (s : ℝ)..(t : ℝ), diffusionMatrixOperator a b f (stp x θ u.toNNReal) := by ring
      _ = _ := by rw [this, h2]; ring
  rw [hmain]
  -- per-k bound
  have hperk : ∀ k ∈ Finset.range N, |Rk k + Dk k| ≤
      (ω2 * ‖dZ x θ s t N k‖ ^ 2 +
        C1 * ∑ i, |dB y θ s t N k i - dIB b x θ s t N k i| +
        (1 / 2) * C2 * ∑ i, ∑ j, |dA α θ s t N k i j - dIA a x θ s t N k i j| +
        (1 / 2) * C2 * (2 * d * ε * betaK y θ s t N k + (d + 1) * betaK y θ s t N k ^ 2)) +
      (8 * C2 + (1 / 2) * C2 * d) * J := by
    intro k hk
    have hkN := Finset.mem_range.1 hk
    obtain ⟨j, hj0, hjv, hΔ⟩ := grid_incr_le x hxl θ s t N k ε hε.le (hgrid k hkN)
    have hj2 : j ^ 2 ≤ J := by
      rcases hjv with h0 | ⟨v, hv0, hv1, hvθ, hjeq⟩
      · rw [h0]; simpa using hJ0
      · rw [hjeq]
        exact hJ v hv0 (hv1.trans (gp_le s t hst N hN hkN)) hvθ
    set z := stp x θ (gp s t N k) with hz
    set Δ := dZ x θ s t N k with hΔdef
    have hzΔ : z + Δ = stp x θ (gp s t N (k + 1)) := by rw [hΔdef, dZ]; abel
    have hR' : |Rk k| ≤ ω2 * ‖Δ‖ ^ 2 + 8 * C2 * j ^ 2 := by
      have := rem_bound f hf z Δ ε j ω2 C2 hε hj0 hΔ hω2 hC2
      rw [hzΔ] at this
      simpa only [hRk] using this
    set B := betaK y θ s t N k with hB
    have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ => abs_nonneg _
    have hD1 : |∑ i, pd f i z * (dB y θ s t N k i - dIB b x θ s t N k i)| ≤
        C1 * ∑ i, |dB y θ s t N k i - dIB b x θ s t N k i| := by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right ((abs_pd_le f i z).trans (hC1 z)) (abs_nonneg _)
    have hD2 : |(1 / 2) * ∑ i, ∑ j, pd2 f i j z * (dA α θ s t N k i j - dIA a x θ s t N k i j)| ≤
        (1 / 2) * C2 * ∑ i, ∑ j, |dA α θ s t N k i j - dIA a x θ s t N k i j| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right ((abs_pd2_le f hf i j z).trans (hC2 z)) (abs_nonneg _)
    have hzi : ∀ i, |Δ i| ≤ ‖Δ‖ := fun i => by
      rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le Δ i
    have hcross : ∑ i, ∑ j, |Δ i * Δ j - (Δ i - dB y θ s t N k i) * (Δ j - dB y θ s t N k j)| ≤
        2 * d * ε * B + d * j ^ 2 + (d + 1) * B ^ 2 := by
      have h1 : ∀ i j, |Δ i * Δ j - (Δ i - dB y θ s t N k i) * (Δ j - dB y θ s t N k j)| ≤
          |Δ i| * |dB y θ s t N k j| + |dB y θ s t N k i| * |Δ j| +
            |dB y θ s t N k i| * |dB y θ s t N k j| := by
        intro i j
        have : Δ i * Δ j - (Δ i - dB y θ s t N k i) * (Δ j - dB y θ s t N k j) =
            Δ i * dB y θ s t N k j + dB y θ s t N k i * Δ j -
              dB y θ s t N k i * dB y θ s t N k j := by ring
        rw [this, ← abs_mul, ← abs_mul, ← abs_mul]
        have e1 := abs_sub (Δ i * dB y θ s t N k j + dB y θ s t N k i * Δ j)
          (dB y θ s t N k i * dB y θ s t N k j)
        have e2 := abs_add_le (Δ i * dB y θ s t N k j) (dB y θ s t N k i * Δ j)
        linarith
      have hZs : ∑ i, |Δ i| ≤ d * ‖Δ‖ := by
        refine (Finset.sum_le_sum fun i _ => hzi i).trans ?_
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; exact le_rfl
      have hsum : ∑ i, ∑ j, (|Δ i| * |dB y θ s t N k j| + |dB y θ s t N k i| * |Δ j| +
            |dB y θ s t N k i| * |dB y θ s t N k j|) =
          2 * (∑ i, |Δ i|) * B + B ^ 2 := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hB, betaK]
        ring
      have hnorm : ‖Δ‖ ≤ ε + j := hΔ
      calc _ ≤ ∑ i, ∑ j, (|Δ i| * |dB y θ s t N k j| + |dB y θ s t N k i| * |Δ j| +
            |dB y θ s t N k i| * |dB y θ s t N k j|) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j
        _ = 2 * (∑ i, |Δ i|) * B + B ^ 2 := hsum
        _ ≤ 2 * (d * (ε + j)) * B + B ^ 2 := by
            gcongr; exact hZs.trans (mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _))
        _ ≤ 2 * d * ε * B + d * j ^ 2 + (d + 1) * B ^ 2 := by
            have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
            nlinarith [sq_nonneg (j - B), mul_nonneg hd0 (sq_nonneg (j - B))]
    have hD3 : |(1 / 2) * ∑ i, ∑ j, pd2 f i j z *
        (Δ i * Δ j - (Δ i - dB y θ s t N k i) * (Δ j - dB y θ s t N k j))| ≤
        (1 / 2) * C2 * (2 * d * ε * B + d * j ^ 2 + (d + 1) * B ^ 2) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hcross hC2p)
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right ((abs_pd2_le f hf i j z).trans (hC2 z)) (abs_nonneg _)
    have hDk' : |Dk k| ≤ C1 * ∑ i, |dB y θ s t N k i - dIB b x θ s t N k i| +
        (1 / 2) * C2 * ∑ i, ∑ j, |dA α θ s t N k i j - dIA a x θ s t N k i j| +
        (1 / 2) * C2 * (2 * d * ε * B + d * j ^ 2 + (d + 1) * B ^ 2) := by
      simp only [hDk]
      exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hD1 hD2)) hD3)
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    calc |Rk k + Dk k| ≤ |Rk k| + |Dk k| := abs_add_le _ _
      _ ≤ _ := add_le_add hR' hDk'
      _ ≤ _ := by
        have h8 : 8 * C2 * j ^ 2 ≤ 8 * C2 * J :=
          mul_le_mul_of_nonneg_left hj2 (by linarith)
        have h9 : (1 / 2) * C2 * (d * j ^ 2) ≤ (1 / 2) * C2 * (d * J) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj2 hd0) (by linarith)
        linarith
  calc |Riem + ∑ k ∈ Finset.range N, (Rk k + Dk k)| ≤
        |Riem| + ∑ k ∈ Finset.range N, |Rk k + Dk k| :=
        (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
    _ ≤ _ := add_le_add hR (Finset.sum_le_sum hperk)
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring


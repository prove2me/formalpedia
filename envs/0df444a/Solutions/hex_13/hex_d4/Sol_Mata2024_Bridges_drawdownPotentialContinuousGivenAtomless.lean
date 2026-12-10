-- Prove2me | solution 1 for Mata2024.Bridges.drawdownPotentialContinuousGivenAtomless
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:21:55.175881+00:00
-- url     : https://prove2.me/submissions/324d2a04-6ebd-4c22-88cb-b536d91fd152

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (θ C : ℝ) (hθ : 0 < θ) (f : ℝ → ℝ) (hf : Measurable f)
    (hF : ∀ x, 0 ≤ f x ∧ f x ≤ C) (a : ℝ) (ha : 0 ≤ a)
    (D : ℝ≥0→Ω→ℝ)
    (hDJ : Measurable (fun p : Ω×ℝ => D p.2.toNNReal p.1))
    (hTm : ∀ a, Measurable (fun ω => (Noba2021.firstAbove D a ω : ℝ≥0∞)))
    (hData : ∀ᵐ ω ∂P, ∀ b ≥ 0, (∀ t,upper M b b t ω = b-D t ω) ∧
        strictBelow (upper M b b) 0 ω = Noba2021.firstAbove D b ω)
    (hCont : ∀ᵐ ω ∂P, ContinuousAt (fun b => (Noba2021.firstAbove D b ω : ℝ≥0∞)) a)
    (hSample : ∀ᵐ p ∂(P.prod (volume.restrict (Ici (0:ℝ)))),
      (p.2.toNNReal : WithTop ℝ≥0) < Noba2021.firstAbove D a p.1 →
        ContinuousAt f (a-D p.2.toNNReal p.1)) :
    ContinuousWithinAt (fun b => Hres M θ b f b) (Ici (0:ℝ)) a := by
  let T (a : ℝ) (ω : Ω) := Noba2021.firstAbove D a ω
  let μ := volume.restrict (Ici (0:ℝ))
  let G (a : ℝ) (p : Ω×ℝ) :=
    if (p.2.toNNReal : WithTop ℝ≥0) < T a p.1 then Real.exp (-θ*p.2)*f (a-D p.2.toNNReal p.1) else 0
  have hG (a : ℝ) : Measurable (G a) := by
    have hTj : Measurable (fun p : Ω×ℝ => (T a p.1 : ℝ≥0∞)) := (hTm a).comp measurable_fst
    have hτ : Measurable (fun p : Ω×ℝ => (p.2.toNNReal : ℝ≥0∞)) :=
      measurable_coe_nnreal_ennreal.comp measurable_snd.real_toNNReal
    have hlt : MeasurableSet {p : Ω×ℝ | (p.2.toNNReal : ℝ≥0∞) < (T a p.1 : ℝ≥0∞)} :=
      measurableSet_lt hτ hTj
    exact Measurable.ite hlt
      ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_snd)).mul
          (hf.comp (measurable_const.sub hDJ))) measurable_const
  have hBound (a : ℝ) (p : Ω×ℝ) : ‖G a p‖ ≤ Real.exp (-θ*p.2)*C := by
    rw [Real.norm_eq_abs]
    unfold G
    split_ifs
    · rw [abs_mul,abs_of_nonneg (Real.exp_nonneg _),abs_of_nonneg (hF _).1]
      exact mul_le_mul_of_nonneg_left (hF _).2 (Real.exp_nonneg _)
    · rw [abs_zero]
      exact mul_nonneg (Real.exp_nonneg _) ((hF 0).1.trans (hF 0).2)
  have he : Integrable (fun t : ℝ => Real.exp (-θ*t)) μ :=
    (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr (integrableOn_exp_mul_Ioi (neg_neg_of_pos hθ) 0)
  have hBoundI : Integrable (fun p : Ω×ℝ => Real.exp (-θ*p.2)*C) (P.prod μ) :=
    (he.mul_const C).comp_snd P
  have hGi (a : ℝ) : Integrable (G a) (P.prod μ) :=
    hBoundI.mono' (hG a).aestronglyMeasurable (ae_of_all _ (hBound a))
  have hEq (a : ℝ) (ha : 0 ≤ a) : Hres M θ a f a = ∫ p, G a p ∂(P.prod μ) := by
    rw [integral_prod _ (hGi a)]
    unfold Hres occupation
    apply integral_congr_ae
    filter_upwards [hData] with ω ho
    obtain ⟨hU,hT⟩ := ho a ha
    apply setIntegral_congr_fun measurableSet_Ici
    intro t ht
    simp only [G, hU, hT, T]
  have htAll : ∀ᵐ p ∂P.prod μ, ContinuousAt (fun b => (T b p.1 : ℝ≥0∞)) a :=
    (Measure.quasiMeasurePreserving_fst.ae hCont)
  have hNE : ∀ᵐ p ∂(P.prod μ), (p.2.toNNReal : ℝ≥0∞) ≠ T a p.1 := by
    have hTj : Measurable (fun p : Ω×ℝ => (T a p.1 : ℝ≥0∞)) := (hTm a).comp measurable_fst
    have hτ : Measurable (fun p : Ω×ℝ => (p.2.toNNReal : ℝ≥0∞)) :=
      measurable_coe_nnreal_ennreal.comp measurable_snd.real_toNNReal
    apply (Measure.ae_prod_iff_ae_ae ((measurableSet_eq_fun hτ hTj).compl)).mpr
    apply Eventually.of_forall
    intro ω
    cases hω : T a ω with
    | top =>
      exact Eventually.of_forall (fun t he => by
        change (t.toNNReal : WithTop ℝ≥0) = T a ω at he
        rw [hω] at he
        exact WithTop.coe_ne_top he)
    | coe s =>
      have hn : ∀ᵐ t : ℝ ∂μ, t ≠ (s:ℝ) := by
        have hn0 : μ ({(s:ℝ)} : Set ℝ) = 0 := measure_singleton _
        exact (measure_eq_zero_iff_ae_notMem.mp hn0).mono (fun t ht => fun he => ht (Set.mem_singleton_iff.mpr he))
      filter_upwards [hn,ae_restrict_mem measurableSet_Ici] with t ht ht0
      intro he
      change (t.toNNReal : WithTop ℝ≥0) = T a ω at he
      rw [hω] at he
      have h := WithTop.coe_injective he
      exact ht (by simpa only [Real.coe_toNNReal _ ht0] using congrArg (fun z : ℝ≥0 => (z:ℝ)) h)
  have hc : ∀ᵐ p ∂(P.prod μ), Tendsto (fun b => G b p) (𝓝[Ici (0:ℝ)] a) (𝓝 (G a p)) := by
    filter_upwards [hNE,htAll,hSample] with p hp ht hs
    have hTa : Tendsto (fun b => (T b p.1 : ℝ≥0∞)) (𝓝[Ici (0:ℝ)] a) (𝓝 (T a p.1 : ℝ≥0∞)) :=
      ht.tendsto.mono_left nhdsWithin_le_nhds
    rcases lt_or_gt_of_ne hp with hp | hp
    · have hEventually := hTa.eventually (Ioi_mem_nhds hp)
      rw [show G a p = Real.exp (-θ*p.2)*f (a-D p.2.toNNReal p.1) from if_pos hp]
      have hshift : Tendsto (fun b : ℝ => b-D p.2.toNNReal p.1) (𝓝[Ici (0:ℝ)] a)
          (𝓝 (a-D p.2.toNNReal p.1)) :=
        (show Tendsto (fun b : ℝ => b) (𝓝[Ici (0:ℝ)] a) (𝓝 a) from nhdsWithin_le_nhds).sub_const _
      have hcont : Tendsto (fun b => Real.exp (-θ*p.2)*f (b-D p.2.toNNReal p.1))
          (𝓝[Ici (0:ℝ)] a) (𝓝 (Real.exp (-θ*p.2)*f (a-D p.2.toNNReal p.1))) :=
        tendsto_const_nhds.mul ((hs hp).tendsto.comp hshift)
      refine hcont.congr' ?_
      filter_upwards [hEventually] with b hb
      exact (if_pos hb).symm
    · have hEventually := hTa.eventually (Iio_mem_nhds hp)
      rw [show G a p = 0 from if_neg hp.not_gt]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hEventually] with b hb
      exact (if_neg (mem_Iio.mp hb).not_gt).symm
  have hVm := tendsto_integral_filter_of_dominated_convergence (fun p : Ω×ℝ => Real.exp (-θ*p.2)*C)
    (Eventually.of_forall (fun a => (hG a).aestronglyMeasurable))
    (Eventually.of_forall (fun a => ae_of_all _ (hBound a))) hBoundI hc
  change Tendsto (fun b => Hres M θ b f b) (𝓝[Ici (0:ℝ)] a) (𝓝 (Hres M θ a f a))
  rw [hEq a ha]
  refine hVm.congr' ?_
  filter_upwards [self_mem_nhdsWithin (a := a) (s := Ici (0:ℝ))] with b hb
  exact (hEq b hb).symm

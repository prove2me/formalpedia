-- Prove2me | solution 1 for Mata2024.Bridges.drawdownPotentialLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T15:28:42.362543+00:00
-- url     : https://prove2.me/submissions/533daf33-6a06-4e66-9c96-b248baa500cb

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Theorems.hex_b6.hex_1a.Thm_Noba2021_Bridges_drawdownRegularVersion
import Theorems.hex_b2.hex_32.Thm_Noba2021_Bridges_measurableCadlagPathEvaluation
import Theorems.hex_51.hex_72.Thm_Noba2021_Bridges_strictPositivePassageMeasurable
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

-- PROVE2ME TARGET PREAMBLE END
private theorem drawdownOccupationData {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) :
    ∃ D : ℝ≥0 → Ω → ℝ,
      Measurable (fun p : Ω×ℝ => D p.2.toNNReal p.1) ∧
      (∀ a, Measurable (fun ω => (Noba2021.firstAbove D a ω : ℝ≥0∞))) ∧
      (∀ ω T, ∃ B, ∀ t ≤ T, D t ω ≤ B) ∧
      ∀ᵐ ω ∂P, ∀ a ≥ 0, (∀ t, upper M a a t ω = a-D t ω) ∧
        strictBelow (upper M a a) 0 ω = Noba2021.firstAbove D a ω := by
  let N : Noba2021.Model P F := ⟨M.X,M.γ,M.σ2,M.ν,M.levy,M.adapted,M.triplet,M.natural,M.rightContinuous⟩
  obtain ⟨D,hM,hC,hB,hEq⟩ := Noba2021.Bridges.drawdownRegularVersion N
  obtain ⟨Ev,hEm,hE⟩ := Noba2021.Bridges.measurableCadlagPathEvaluation
  have hQ : Measurable (fun ω => fun t => D t ω) := measurable_pi_lambda _ hM
  have hDJ : Measurable (fun p : Ω×ℝ => D p.2.toNNReal p.1) := by
    have H := hEm.comp ((hQ.comp measurable_fst).prodMk measurable_snd.real_toNNReal)
    convert H using 1
    funext p
    exact (hE (fun t => D t p.1) (hC p.1) p.2.toNNReal).symm
  refine ⟨D,hDJ,fun a => Noba2021.Bridges.strictPositivePassageMeasurable D a hM hC,hB,?_⟩
  filter_upwards [hEq] with ω ho
  intro a ha
  have hU (t : ℝ≥0) : upper M a a t ω = a-D t ω := by
    simp [upper,ho t,N]
  have hZ : upper M a a 0 ω = a := by
    simp [upper,Kyprianou.Ch03.reflectedSup,LevyExtrema.SBA.runSup,congrFun M.levy.start_zero ω]
  refine ⟨hU,?_⟩
  unfold strictBelow Noba2021.firstAbove
  congr 1
  ext s
  constructor
  · rintro ⟨t,ht,rfl⟩
    have ht0 : 0 < t := by
      by_contra hn
      have hh : t = 0 := le_antisymm (le_of_not_gt hn) bot_le
      rw [hh,hZ] at ht
      exact ht.not_ge ha
    rw [hU] at ht
    exact ⟨t,ht0,sub_neg.mp ht,rfl⟩
  · rintro ⟨t,ht0,ht,rfl⟩
    exact ⟨t,by rw [hU]; exact sub_neg.mpr ht,rfl⟩

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (θ C l : ℝ) (hθ : 0 < θ) (f : ℝ → ℝ) (hf : Measurable f)
    (hF : ∀ x, 0 ≤ f x ∧ f x ≤ C) (hMon : Monotone f) (hLim : Tendsto f atTop (𝓝 l)) :
    MonotoneOn (fun a => Hres M θ a f a) (Ici 0) ∧ Tendsto (fun a => Hres M θ a f a) atTop (𝓝 (l/θ)) := by
  obtain ⟨D,hDJ,hTm,hLocal,hData⟩ := drawdownOccupationData M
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
  have hTm' (ω : Ω) : Monotone (fun a : ℝ => T a ω) := by
    intro a b hab
    unfold T Noba2021.firstAbove
    apply sInf_le_sInf
    rintro z ⟨t,ht,ht',rfl⟩
    exact ⟨t,ht,hab.trans_lt ht',rfl⟩
  constructor
  · intro a ha b hb hab
    change Hres M θ a f a ≤ Hres M θ b f b
    rw [hEq a ha,hEq b hb]
    apply integral_mono (hGi a) (hGi b)
    intro p
    have hAB : a-D p.2.toNNReal p.1 ≤ b-D p.2.toNNReal p.1 := by linarith
    have hH := mul_le_mul_of_nonneg_left (hMon hAB) (Real.exp_nonneg (-θ*p.2))
    unfold G
    by_cases h : (p.2.toNNReal : WithTop ℝ≥0) < T a p.1
    · rw [if_pos h,if_pos (h.trans_le (hTm' p.1 hab))]
      exact hH
    · rw [if_neg h]
      split_ifs
      · exact mul_nonneg (Real.exp_nonneg _) (hF _).1
      · exact le_rfl
  · have hEventually (p : Ω×ℝ) : ∀ᶠ b : ℝ in atTop, (p.2.toNNReal : WithTop ℝ≥0) < T b p.1 := by
      obtain ⟨A,hA⟩ := hLocal p.1 (p.2.toNNReal+1)
      filter_upwards [eventually_ge_atTop A] with b hb
      have hTLower : (((p.2.toNNReal+1 : ℝ≥0)) : WithTop ℝ≥0) ≤ T b p.1 := by
        unfold T Noba2021.firstAbove
        apply le_sInf
        rintro s ⟨t,ht,htb,rfl⟩
        simp only [WithTop.coe_le_coe]
        by_contra! h
        exact (htb.not_ge ((hA t h.le).trans hb))
      exact (WithTop.coe_lt_coe.mpr (lt_add_of_pos_right _ zero_lt_one)).trans_le hTLower
    have hConv (p : Ω×ℝ) : Tendsto (fun b => G b p) atTop (𝓝 (Real.exp (-θ*p.2)*l)) := by
      have H : Tendsto (fun b : ℝ => b - D p.2.toNNReal p.1) atTop atTop :=
        tendsto_atTop_add_const_right atTop _ tendsto_id
      have Hl : Tendsto (fun b : ℝ => Real.exp (-θ*p.2)*f (b-D p.2.toNNReal p.1)) atTop
          (𝓝 (Real.exp (-θ*p.2)*l)) := tendsto_const_nhds.mul (hLim.comp H)
      refine Hl.congr' ?_
      filter_upwards [hEventually p] with b hb
      change Real.exp (-θ*p.2)*f (b-D p.2.toNNReal p.1) = G b p
      unfold G
      rw [if_pos hb]
    have H := tendsto_integral_filter_of_dominated_convergence (fun p : Ω×ℝ => Real.exp (-θ*p.2)*C)
      (Eventually.of_forall (fun a => (hG a).aestronglyMeasurable))
      (Eventually.of_forall (fun a => ae_of_all _ (hBound a))) hBoundI (ae_of_all _ hConv)
    have hIl : Integrable (fun p : Ω×ℝ => Real.exp (-θ*p.2)*l) (P.prod μ) :=
      (he.mul_const l).comp_snd P
    have hid : (∫ p : Ω×ℝ, Real.exp (-θ*p.2)*l ∂(P.prod μ)) = l/θ := by
      rw [integral_prod _ hIl]
      change (∫ _ : Ω, ∫ t : ℝ, Real.exp (-θ*t)*l ∂μ ∂P) = _
      rw [integral_const,probReal_univ,one_smul,integral_mul_const]
      unfold μ
      rw [integral_Ici_eq_integral_Ioi,integral_exp_mul_Ioi (neg_neg_of_pos hθ)]
      simp [div_eq_mul_inv,mul_comm]
    rw [hid] at H
    refine H.congr' ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with b hb
    exact (hEq b hb).symm

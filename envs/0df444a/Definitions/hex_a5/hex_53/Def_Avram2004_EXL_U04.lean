-- Prove2me | Definitions.hex_a5.hex_53.Def_Avram2004_EXL_U04
-- name    : Avram2004_EXL_U04
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T17:51:48.110635+00:00
-- url     : https://prove2.me/theorems/a55374c7-e8af-4a6d-968c-61c51f7cf2f0
-- title:
--   Spectrally negative Lévy library, unit 04
-- statement:
--   Unit 04 of the supporting library for the exit-problem results of Avram, Kyprianou and Pistorius (2004) on spectrally negative Lévy processes $X$. Together the units establish: the strong Markov property of $X$ at stopping times; the Wiener–Hopf factorisation, i.e. the joint law of the running supremum $S_{e_q}$ and the reflected value $S_{e_q}-X_{e_q}$ at an independent exponential time $e_q$; the Laplace exponent $\psi$ and its right inverse $\Phi(q)$; the existence and uniqueness of the $q$-scale function $W^{(q)}$ characterised by $\int_0^\infty e^{-\beta x}W^{(q)}(x)\,dx = 1/(\psi(\beta)-q)$ for $\beta>\Phi(q)$; and first-passage and reflected-exit times as stopping times.
--
--   This unit contains only definitions and auxiliary lemmas used by later results; it states no theorem of the paper by itself.
-- source:
--   Avram, Kyprianou, Pistorius (2004), Ann. Appl. Probab. 14(1), 215-238; https://arxiv.org/abs/math/0402034

import Definitions.hex_a0.hex_67.Def_Avram2004_EXL_U03
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open Filter Topology

namespace Avram2004.Markov92562e40

open Filter Topology

lemma lintegral_Ioc_shift (f : ℝ → ℝ≥0∞) (s δ : ℝ) :
    ∫⁻ t in Set.Ioc s (s + δ), f t = ∫⁻ h in Set.Ioc 0 δ, f (s + h) := by
  rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc,
    ← lintegral_add_right_eq_self (μ := (volume : Measure ℝ)) _ s]
  refine lintegral_congr fun h => ?_
  have hiff : h + s ∈ Set.Ioc s (s + δ) ↔ h ∈ Set.Ioc 0 δ := by
    simp only [Set.mem_Ioc]
    constructor
    · rintro ⟨a, b⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨a, b⟩
      exact ⟨by linarith, by linarith⟩
  by_cases hh : h ∈ Set.Ioc 0 δ
  · rw [Set.indicator_of_mem (hiff.2 hh), Set.indicator_of_mem hh, add_comm]
  · rw [Set.indicator_of_notMem (fun h' => hh (hiff.1 h')), Set.indicator_of_notMem hh]

lemma pair_bound {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {y : ℝ} (hy : 0 < y) (n : ℕ) {s h : ℝ} (hs : 0 < s)
    (hh : h ∈ Set.Ioc 0 (1 / (((2 * n + 1 : ℕ) : ℝ) + 1)))
    (h0 : P {ω | X (Real.toNNReal h) ω = 0} = 0) :
    P ({ω | Ynr X (s, ω) = -y} ∩ {ω | Ynr X (s + h, ω) = -y}) ≤
      P {ω | ∃ u, u < 1 / ((n : ℝ≥0) + 1) ∧ y / 2 < X u ω} := by
  have hδ : Real.toNNReal h < 1 / ((n : ℝ≥0) + 1) := by
    have h2 : 1 / (((2 * n + 1 : ℕ) : ℝ) + 1) < 1 / ((n : ℝ) + 1) :=
      one_div_lt_one_div_of_lt (by positivity)
        (by push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    have h3 : ((1 / ((n : ℝ≥0) + 1) : ℝ≥0) : ℝ) = 1 / ((n : ℝ) + 1) := by
      rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
    rw [Real.toNNReal_lt_iff_lt_coe hh.1.le, h3]
    exact lt_of_le_of_lt hh.2 h2
  have hM := markov_pair 𝓕 P X hX hy (Real.toNNReal s) (Real.toNNReal h) _ hδ
  have e1 : ((Real.toNNReal s : ℝ≥0) : ℝ) = s := Real.coe_toNNReal _ hs.le
  have e2 : ((Real.toNNReal s + Real.toNNReal h : ℝ≥0) : ℝ) = s + h := by
    rw [NNReal.coe_add, Real.coe_toNNReal _ hs.le, Real.coe_toNNReal _ hh.1.le]
  rw [e2, e1, h0, zero_add] at hM
  calc _ ≤ _ := hM
    _ ≤ 1 * P {ω | ∃ u, u < 1 / ((n : ℝ≥0) + 1) ∧ y / 2 < X u ω} := by
        gcongr
        exact prob_le_one
    _ = _ := one_mul _

theorem hat {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q : ℝ} (hq : 0 < q) :
    ∀ x : ℝ, 0 < x → ((nuq q).prod P) {p | -Ynr X p = x} = 0 := by
  intro y hy
  have hXL := hX.isSNLevy
  haveI := nuq_finite hq
  set D : Set (ℝ × Ω) := {p | Ynr X p = -y} with hDdef
  have hDeq : {p : ℝ × Ω | -Ynr X p = y} = D := by
    ext p
    simp only [hDdef, Set.mem_setOf_eq]
    constructor <;> intro h <;> linarith
  rw [hDeq]
  have hD : MeasurableSet D := measurable_Ynr hXL (measurableSet_singleton _)
  have h1m : Measurable (D.indicator (fun _ => (1 : ℝ≥0∞))) := measurable_const.indicator hD
  set δ : ℕ → ℝ := fun n => 1 / (((2 * n + 1 : ℕ) : ℝ) + 1) with hδdef
  set c : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (((2 * n + 1 : ℕ) : ℝ) + 1) with hcdef
  set fJ : (ℝ × Ω) × ℝ → ℝ≥0∞ := fun z =>
    D.indicator (fun _ => (1 : ℝ≥0∞)) z.1 * D.indicator (fun _ => (1 : ℝ≥0∞)) (z.1.1 + z.2, z.1.2)
    with hfJdef
  have hJ : Measurable fJ :=
    (h1m.comp measurable_fst).mul
      (h1m.comp ((measurable_fst.fst.add measurable_snd).prodMk measurable_fst.snd))
  set G : ℕ → ℝ × Ω → ℝ≥0∞ := fun n p => c n * ∫⁻ h in Set.Ioc 0 (δ n), fJ (p, h) with hGdef
  have hGm : ∀ n, Measurable (G n) := fun n => (hJ.lintegral_prod_right').const_mul _
  set e : ℕ → ℝ≥0∞ := fun n => P {ω | ∃ u, u < 1 / ((n : ℝ≥0) + 1) ∧ y / 2 < X u ω} with hedef
  have hac0 : nuq q ≪ volume.restrict (Set.Ioi (0 : ℝ)) := withDensity_absolutelyContinuous _ _
  have hac : nuq q ≪ volume :=
    hac0.trans (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  have hk : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n : ℕ => (by omega : n ≤ 2 * n + 1)) tendsto_id

  have hprodInd : ∀ s h : ℝ, ∫⁻ ω, fJ ((s, ω), h) ∂P =
      P ({ω | Ynr X (s, ω) = -y} ∩ {ω | Ynr X (s + h, ω) = -y}) := by
    intro s h
    have hm : MeasurableSet ({ω | Ynr X (s, ω) = -y} ∩ {ω | Ynr X (s + h, ω) = -y}) :=
      ((measurable_const.prodMk measurable_id) hD).inter
        ((measurable_const.prodMk measurable_id) hD)
    calc ∫⁻ ω, fJ ((s, ω), h) ∂P
        = ∫⁻ ω, ({ω | Ynr X (s, ω) = -y} ∩ {ω | Ynr X (s + h, ω) = -y}).indicator
            (fun _ => (1 : ℝ≥0∞)) ω ∂P := by
          refine lintegral_congr fun ω => ?_
          show D.indicator (fun _ => (1 : ℝ≥0∞)) (s, ω) *
            D.indicator (fun _ => (1 : ℝ≥0∞)) (s + h, ω) = _
          by_cases ha : (s, ω) ∈ D
          · by_cases hb : (s + h, ω) ∈ D
            · rw [Set.indicator_of_mem ha, Set.indicator_of_mem hb,
                Set.indicator_of_mem (show ω ∈ {ω | Ynr X (s, ω) = -y} ∩
                  {ω | Ynr X (s + h, ω) = -y} from ⟨ha, hb⟩), one_mul]
            · rw [Set.indicator_of_notMem hb, Set.indicator_of_notMem (show ω ∉
                {ω | Ynr X (s, ω) = -y} ∩ {ω | Ynr X (s + h, ω) = -y} from fun h' => hb h'.2),
                mul_zero]
          · rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem (show ω ∉
              {ω | Ynr X (s, ω) = -y} ∩ {ω | Ynr X (s + h, ω) = -y} from fun h' => ha h'.1),
              zero_mul]
      _ = _ := by rw [lintegral_indicator_const hm, one_mul]

  have hpt : ∀ ω, nuq q ((fun s => (s, ω)) ⁻¹' D) ≤
      liminf (fun n => ∫⁻ s, G n (s, ω) ∂(nuq q)) atTop := by
    intro ω
    set S := (fun s => (s, ω)) ⁻¹' D with hSdef
    have hS : MeasurableSet S := (measurable_id.prodMk measurable_const) hD
    have hind : ∀ t, D.indicator (fun _ => (1 : ℝ≥0∞)) (t, ω) = S.indicator (fun _ => 1) t := by
      intro t
      by_cases ht : (t, ω) ∈ D
      · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (show t ∈ S from ht)]
      · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem (show t ∉ S from ht)]
    calc nuq q S = ∫⁻ s, S.indicator (fun _ => (1 : ℝ≥0∞)) s ∂(nuq q) := by
          rw [lintegral_indicator_const hS, one_mul]
      _ ≤ ∫⁻ s, liminf (fun n => G n (s, ω)) atTop ∂(nuq q) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hac.ae_le (density_tendsto hS)] with s hs
          by_cases hsS : s ∈ S
          · have hlim : Tendsto (fun n => G n (s, ω)) atTop (𝓝 1) := by
              have h2 := hs.comp hk
              rw [Set.indicator_of_mem hsS] at h2
              refine h2.congr fun n => ?_
              show c n * volume (S ∩ Set.Ioc s (s + δ n)) = c n * ∫⁻ h in Set.Ioc 0 (δ n), fJ ((s, ω), h)
              congr 1
              rw [show volume (S ∩ Set.Ioc s (s + δ n)) =
                  ∫⁻ t in Set.Ioc s (s + δ n), S.indicator (fun _ => (1 : ℝ≥0∞)) t by
                    rw [lintegral_indicator_const hS, one_mul, Measure.restrict_apply hS],
                lintegral_Ioc_shift]
              refine lintegral_congr fun h => ?_
              show S.indicator (fun _ => (1 : ℝ≥0∞)) (s + h) =
                D.indicator (fun _ => (1 : ℝ≥0∞)) (s, ω) * D.indicator (fun _ => (1 : ℝ≥0∞)) (s + h, ω)
              rw [Set.indicator_of_mem (show (s, ω) ∈ D from hsS), one_mul, hind]
            rw [Set.indicator_of_mem hsS, hlim.liminf_eq]
          · rw [Set.indicator_of_notMem hsS]
            exact zero_le
      _ ≤ liminf (fun n => ∫⁻ s, G n (s, ω) ∂(nuq q)) atTop :=
          lintegral_liminf_le fun n => (hGm n).comp (measurable_id.prodMk measurable_const)

  have hatom := ae_atom_zero 𝓕 P X hX
  have hC : ∀ n, ∫⁻ ω, ∫⁻ s, G n (s, ω) ∂(nuq q) ∂P ≤ e n * nuq q Set.univ := by
    intro n
    have hcδ : c n * ENNReal.ofReal (δ n) = 1 := by
      rw [hcdef, hδdef]
      simp only
      rw [← ENNReal.ofReal_mul (by positivity), mul_one_div_cancel (by positivity),
        ENNReal.ofReal_one]
    calc ∫⁻ ω, ∫⁻ s, G n (s, ω) ∂(nuq q) ∂P = ∫⁻ s, ∫⁻ ω, G n (s, ω) ∂P ∂(nuq q) :=
          lintegral_lintegral_swap ((hGm n).comp measurable_swap).aemeasurable
      _ ≤ ∫⁻ _s, e n ∂(nuq q) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hac0.ae_le (ae_restrict_mem measurableSet_Ioi)] with s hs
          have hs0 : (0 : ℝ) < s := hs
          have hmeas : Measurable (fun ω => ∫⁻ h in Set.Ioc 0 (δ n), fJ ((s, ω), h)) :=
            hJ.lintegral_prod_right'.comp (measurable_const.prodMk measurable_id)
          calc ∫⁻ ω, G n (s, ω) ∂P
              = c n * ∫⁻ ω, (∫⁻ h in Set.Ioc 0 (δ n), fJ ((s, ω), h)) ∂P :=
                lintegral_const_mul _ hmeas
            _ = c n * ∫⁻ h in Set.Ioc 0 (δ n), (∫⁻ ω, fJ ((s, ω), h) ∂P) := by
                rw [lintegral_lintegral_swap (f := fun ω h => fJ ((s, ω), h)) (hJ.comp
                  ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).aemeasurable]
            _ ≤ c n * ∫⁻ _h in Set.Ioc 0 (δ n), e n := by
                refine mul_le_mul' le_rfl (lintegral_mono_ae ?_)
                filter_upwards [ae_restrict_mem measurableSet_Ioc,
                  ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Ioi_self hatom] with h hI h0
                rw [hprodInd s h]
                exact pair_bound 𝓕 P X hX hy n hs0 hI h0
            _ = e n := by
                rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
                  Real.volume_Ioc, sub_zero, mul_left_comm, hcδ, mul_one]
      _ = e n * nuq q Set.univ := lintegral_const _

  have hlim0 : Tendsto (fun n => e n * nuq q Set.univ) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.mul_const (tendsto_exceed_small P hXL (half_pos hy))
      (Or.inr (measure_ne_top (nuq q) Set.univ))
    simpa only [zero_mul] using this
  rw [Measure.prod_apply_symm hD]
  refine le_antisymm ?_ zero_le
  calc ∫⁻ ω, nuq q ((fun s => (s, ω)) ⁻¹' D) ∂P
      ≤ ∫⁻ ω, liminf (fun n => ∫⁻ s, G n (s, ω) ∂(nuq q)) atTop ∂P := lintegral_mono hpt
    _ ≤ liminf (fun n => ∫⁻ ω, ∫⁻ s, G n (s, ω) ∂(nuq q) ∂P) atTop :=
        lintegral_liminf_le fun n => (hGm n).lintegral_prod_left'
    _ ≤ liminf (fun n => e n * nuq q Set.univ) atTop :=
        liminf_le_liminf (Eventually.of_forall hC)
    _ = 0 := hlim0.liminf_eq

theorem isScaleFun_Wq' {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q : ℝ} (hq : 0 < q) :
    Shared.IsScaleFun (Shared.tilt P X 0) q (Wq P X q) :=
  isScaleFun_Wq 𝓕 P X hX hq (hat 𝓕 P X hX hq)

end Avram2004.Markov92562e40
namespace Avram2004.Markov92562e40

open Filter Topology

lemma scaleFun_measure {φ : ℝ → ℝ} {q : ℝ} {W : ℝ → ℝ} (hW : Shared.IsScaleFun φ q W)
    {θ0 : ℝ} (hθ0 : Shared.Phi φ q < θ0) :
    IsFiniteMeasure (((volume.restrict (Set.Ioi (0 : ℝ))).withDensity
        (fun x => ENNReal.ofReal (Real.exp (-θ0 * x) * W x))).map Neg.neg) ∧
      (((volume.restrict (Set.Ioi (0 : ℝ))).withDensity
        (fun x => ENNReal.ofReal (Real.exp (-θ0 * x) * W x))).map Neg.neg) (Set.Ioi 0) = 0 ∧
      ∀ θ : ℝ, 0 < θ → ∫ y, Real.exp (θ * y) ∂(((volume.restrict (Set.Ioi (0 : ℝ))).withDensity
        (fun x => ENNReal.ofReal (Real.exp (-θ0 * x) * W x))).map Neg.neg) = (φ (θ + θ0) - q)⁻¹ := by
  set μ := (volume.restrict (Set.Ioi (0 : ℝ))).withDensity
    (fun x => ENNReal.ofReal (Real.exp (-θ0 * x) * W x)) with hμ
  have hint := (hW.2.2.2 θ0 hθ0).1
  have hWm : AEMeasurable W (volume.restrict (Set.Ioi (0 : ℝ))) :=
    hW.2.2.1.aemeasurable measurableSet_Ioi
  have hgm : AEMeasurable (fun x => ENNReal.ofReal (Real.exp (-θ0 * x) * W x))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).aemeasurable.mul hWm)
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_withDensity hint.lintegral_lt_top.ne
  refine ⟨inferInstance, ?_, fun θ hθ => ?_⟩
  · rw [Measure.map_apply measurable_neg measurableSet_Ioi]
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioi 0 = Set.Iio 0 := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio, neg_pos]
    rw [hpre]
    refine withDensity_absolutelyContinuous _ _ ?_
    rw [Measure.restrict_apply measurableSet_Iio, Set.Iio_inter_Ioi, Set.Ioo_self, measure_empty]
  · rw [integral_map measurable_neg.aemeasurable
      (f := fun y => Real.exp (θ * y))
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable,
      hμ, integral_withDensity_eq_integral_toReal_smul₀ hgm
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have h2 := (hW.2.2.2 (θ + θ0) (by linarith)).2
    rw [← h2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show (ENNReal.ofReal (Real.exp (-θ0 * x) * W x)).toReal • Real.exp (θ * -x) =
      Real.exp (-(θ + θ0) * x) * W x
    rw [ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le (hW.1 x)), smul_eq_mul]
    have : -(θ + θ0) * x = -θ0 * x + θ * -x := by ring
    rw [this, Real.exp_add]
    ring

theorem isScaleFun_unique {φ : ℝ → ℝ} {q : ℝ} {W₁ W₂ : ℝ → ℝ}
    (h₁ : Shared.IsScaleFun φ q W₁) (h₂ : Shared.IsScaleFun φ q W₂) : W₁ = W₂ := by
  have hθ0 : Shared.Phi φ q < Shared.Phi φ q + 1 := by linarith
  obtain ⟨hf₁, hs₁, hl₁⟩ := scaleFun_measure h₁ hθ0
  obtain ⟨hf₂, hs₂, hl₂⟩ := scaleFun_measure h₂ hθ0
  set θ0 := Shared.Phi φ q + 1
  have hν := ext_of_laplace hs₁ hs₂ fun θ hθ => (hl₁ θ hθ).trans (hl₂ θ hθ).symm
  have hinv : ∀ μ : Measure ℝ, (μ.map Neg.neg).map Neg.neg = μ := fun μ => by
    rw [Measure.map_map measurable_neg measurable_neg, neg_involutive.comp_self, Measure.map_id]
  have hμ := congrArg (fun ν : Measure ℝ => ν.map Neg.neg) hν
  simp only [hinv] at hμ
  have hm : ∀ W : ℝ → ℝ, Shared.IsScaleFun φ q W →
      AEMeasurable (fun x => ENNReal.ofReal (Real.exp (-θ0 * x) * W x))
        (volume.restrict (Set.Ioi (0 : ℝ))) := fun W hW =>
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).aemeasurable.mul
        (hW.2.2.1.aemeasurable measurableSet_Ioi))
  rw [withDensity_eq_iff (hm W₁ h₁) (hm W₂ h₂)
    ((h₁.2.2.2 θ0 hθ0).1.lintegral_lt_top.ne)] at hμ
  have hae : W₁ =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] W₂ := by
    filter_upwards [hμ] with x hx
    rw [ENNReal.ofReal_eq_ofReal_iff (mul_nonneg (Real.exp_pos _).le (h₁.1 x))
      (mul_nonneg (Real.exp_pos _).le (h₂.1 x))] at hx
    exact mul_left_cancel₀ (Real.exp_pos _).ne' hx
  have hEq := Measure.eqOn_open_of_ae_eq hae isOpen_Ioi h₁.2.2.1 h₂.2.2.1
  funext x
  by_cases hx : x ≤ 0
  · rw [h₁.2.1 x hx, h₂.2.1 x hx]
  · exact hEq (show x ∈ Set.Ioi 0 from lt_of_not_ge hx)

theorem W_eq_Wq {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q : ℝ} (hq : 0 < q) : Shared.W P X 0 q = Wq P X q := by
  have h := isScaleFun_Wq' 𝓕 P X hX hq
  have hex : ∃ W, Shared.IsScaleFun (Shared.tilt P X 0) q W := ⟨_, h⟩
  have hW : Shared.W P X 0 q = Shared.scaleFun (Shared.tilt P X 0) q := by
    funext x
    simp [Shared.W, Shared.scaleFunExt, hq.le]
  rw [hW]
  unfold Shared.scaleFun
  rw [dif_pos hex]
  exact isScaleFun_unique hex.choose_spec h

end Avram2004.Markov92562e40

namespace Avram2004.Markov92562e40

noncomputable def essD {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (r : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (X t ω - r * (t : ℝ)))

lemma measurable_essD {Ω : Type*} [MeasurableSpace Ω] {X : ℝ≥0 → Ω → ℝ}
    (hXm : ∀ t, Measurable (X t)) (r : ℝ) (t : ℝ≥0) : Measurable (essD X r t) :=
  ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ((hXm t).sub_const _))

lemma meas_ind_one {Ω : Type*} {M : MeasurableSpace Ω} {S : Set Ω} (hS : MeasurableSet[M] S) :
    Measurable[M] (S.indicator (1 : Ω → ℝ≥0∞)) :=
  measurable_const.indicator hS

lemma esscher_lintegral {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}
    {P Q : Measure Ω} {X : ℝ≥0 → Ω → ℝ} {r : ℝ} (hQ : Shared.IsEsscher 𝓕 P Q X r)
    (hXm : ∀ t, Measurable (X t)) (t : ℝ≥0) {f : Ω → ℝ≥0∞} (hf : Measurable[𝓕 t] f) :
    ∫⁻ ω, f ω ∂Q = ∫⁻ ω, essD X r t ω * f ω ∂P := by
  rw [← lintegral_trim (𝓕.le t) hf, hQ t, lintegral_trim (𝓕.le t) hf]
  exact lintegral_withDensity_eq_lintegral_mul _ (measurable_essD hXm r t) (hf.mono (𝓕.le t) le_rfl)

lemma esscher_one {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}
    {P Q : Measure Ω} [IsProbabilityMeasure Q] {X : ℝ≥0 → Ω → ℝ} {r : ℝ}
    (hQ : Shared.IsEsscher 𝓕 P Q X r) (hXm : ∀ t, Measurable (X t)) (t : ℝ≥0) :
    ∫⁻ ω, essD X r t ω ∂P = 1 := by
  have h := esscher_lintegral hQ hXm t (f := fun _ => 1) measurable_const
  rw [lintegral_const, measure_univ, one_mul] at h
  simpa only [mul_one] using h.symm

lemma esscher_split {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}
    {P Q : Measure Ω} [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} {r : ℝ}
    (hX : Shared.IsSNLevyWrt 𝓕 P X) (hQ : Shared.IsEsscher 𝓕 P Q X r) (s t : ℝ≥0)
    {A : Set Ω} (hA : MeasurableSet[𝓕 s] A) {C : Set ℝ} (hC : MeasurableSet C) :
    Q (A ∩ (fun ω => X (s + t) ω - X s ω) ⁻¹' C) =
      Q A * ∫⁻ ω, C.indicator (fun z => ENNReal.ofReal (Real.exp (z - r * (t : ℝ))))
        (X (s + t) ω - X s ω) ∂P := by
  have hXm := hX.isSNLevy.measurable
  have hadm : ∀ u v : ℝ≥0, u ≤ v → Measurable[𝓕 v] (X u) := fun u v huv =>
    (hX.adapted u).mono (𝓕.mono huv) le_rfl
  set Δ : Ω → ℝ := fun ω => X (s + t) ω - X s ω with hΔ
  have hΔm : Measurable[𝓕 (s + t)] Δ :=
    (hadm _ _ le_rfl).sub (hadm _ _ le_self_add)
  have hAB : MeasurableSet[𝓕 (s + t)] (A ∩ Δ ⁻¹' C) :=
    (𝓕.mono le_self_add _ hA).inter (hΔm hC)
  set φ : ℝ → ℝ≥0∞ := C.indicator (fun z => ENNReal.ofReal (Real.exp (z - r * (t : ℝ)))) with hφ
  have hφm : Measurable φ :=
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_id.sub_const _))).indicator hC
  have h1 : Q (A ∩ Δ ⁻¹' C) = ∫⁻ ω, (A ∩ Δ ⁻¹' C).indicator 1 ω ∂Q :=
    (lintegral_indicator_one (𝓕.le _ _ hAB)).symm
  have h2 : ∀ ω, essD X r (s + t) ω * (A ∩ Δ ⁻¹' C).indicator 1 ω =
      (essD X r s ω * A.indicator 1 ω) * φ (Δ ω) := by
    intro ω
    have hexp : essD X r (s + t) ω =
        essD X r s ω * ENNReal.ofReal (Real.exp (Δ ω - r * (t : ℝ))) := by
      simp only [essD, hΔ]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      push_cast
      ring
    by_cases ha : ω ∈ A
    · by_cases hc : Δ ω ∈ C
      · rw [Set.indicator_of_mem (show ω ∈ A ∩ Δ ⁻¹' C from ⟨ha, hc⟩), Set.indicator_of_mem ha,
          hφ, Set.indicator_of_mem hc, hexp]
        simp only [Pi.one_apply, mul_one]
      · rw [Set.indicator_of_notMem (show ω ∉ A ∩ Δ ⁻¹' C from fun h => hc h.2), hφ,
          Set.indicator_of_notMem hc]
        simp
    · rw [Set.indicator_of_notMem (show ω ∉ A ∩ Δ ⁻¹' C from fun h => ha h.1),
        Set.indicator_of_notMem ha]
      simp
  have hind : Indep (𝓕 s) (MeasurableSpace.comap Δ (inferInstance : MeasurableSpace ℝ)) P :=
    (hX.indep_past s t).symm
  have hf1 : Measurable[𝓕 s] (fun ω => essD X r s ω * A.indicator 1 ω) := by
    refine Measurable.mul ?_ (meas_ind_one hA)
    exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ((hadm s s le_rfl).sub_const _))
  have hf2 : Measurable[MeasurableSpace.comap Δ (inferInstance : MeasurableSpace ℝ)]
      (fun ω => φ (Δ ω)) := hφm.comp (comap_measurable Δ)
  have hΔP : Measurable Δ := (hXm _).sub (hXm _)
  rw [h1, esscher_lintegral hQ hXm (s + t) (meas_ind_one hAB)]
  simp_rw [h2]
  rw [lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace (𝓕.le s)
    hΔP.comap_le hind hf1 hf2]
  congr 1
  rw [← esscher_lintegral hQ hXm s (meas_ind_one hA), lintegral_indicator_one (𝓕.le _ _ hA)]

theorem esscher_indep_past {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {X : ℝ≥0 → Ω → ℝ} {r : ℝ}
    (hX : Shared.IsSNLevyWrt 𝓕 P X) (hQ : Shared.IsEsscher 𝓕 P Q X r) (s t : ℝ≥0) :
    Indep (MeasurableSpace.comap (fun ω => X (s + t) ω - X s ω) (inferInstance : MeasurableSpace ℝ))
      (𝓕 s) Q := by
  rw [Indep_iff]
  rintro B A ⟨C, hC, rfl⟩ hA
  rw [Set.inter_comm, esscher_split hX hQ s t hA hC]
  have hU := esscher_split hX hQ s t (A := Set.univ) MeasurableSet.univ hC
  rw [Set.univ_inter, measure_univ, one_mul] at hU
  rw [hU, mul_comm]

theorem esscher_stationary {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {X : ℝ≥0 → Ω → ℝ} {r : ℝ}
    (hX : Shared.IsSNLevyWrt 𝓕 P X) (hQ : Shared.IsEsscher 𝓕 P Q X r) (s t : ℝ≥0) :
    IdentDistrib (fun ω => X (s + t) ω - X s ω) (X t) Q Q := by
  have hXm := hX.isSNLevy.measurable
  have hΔP : Measurable (fun ω => X (s + t) ω - X s ω) := (hXm _).sub (hXm _)
  refine ⟨hΔP.aemeasurable, (hXm t).aemeasurable, ?_⟩
  ext C hC
  rw [Measure.map_apply hΔP hC, Measure.map_apply (hXm t) hC]
  have hU := esscher_split hX hQ s t (A := Set.univ) MeasurableSet.univ hC
  rw [Set.univ_inter, measure_univ, one_mul] at hU
  rw [hU]
  set φ : ℝ → ℝ≥0∞ := C.indicator (fun z => ENNReal.ofReal (Real.exp (z - r * (t : ℝ)))) with hφ
  have hφm : Measurable φ :=
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_id.sub_const _))).indicator hC
  have hst := hX.isSNLevy.stationary_increments s t
  rw [← lintegral_map hφm hΔP, hst.map_eq, lintegral_map hφm (hXm t)]
  have hadm : Measurable[𝓕 t] (X t) := hX.adapted t
  rw [← lintegral_indicator_one ((hXm t) hC),
    esscher_lintegral hQ hXm t (meas_ind_one (hadm hC))]
  refine lintegral_congr fun ω => ?_
  by_cases hc : X t ω ∈ C
  · rw [hφ, Set.indicator_of_mem hc, Set.indicator_of_mem (show ω ∈ X t ⁻¹' C from hc)]
    simp [essD]
  · rw [hφ, Set.indicator_of_notMem hc, Set.indicator_of_notMem (show ω ∉ X t ⁻¹' C from hc)]
    simp

lemma iIndepFun_of_filtration {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}
    {Q : Measure Ω} [IsProbabilityMeasure Q] {n : ℕ} (Y : Fin n → Ω → ℝ) (τ : Fin (n + 1) → ℝ≥0)
    (hτ : Monotone τ) (hYm : ∀ i, Measurable[𝓕 (τ i.succ)] (Y i))
    (hYi : ∀ i, Indep (MeasurableSpace.comap (Y i) (inferInstance : MeasurableSpace ℝ))
      (𝓕 (τ i.castSucc)) Q) :
    iIndepFun Y Q := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  have key : ∀ k, k ≤ n → Q (⋂ i ∈ S.filter (fun i => i.val < k), Y i ⁻¹' sets i) =
      ∏ i ∈ S.filter (fun i => i.val < k), Q (Y i ⁻¹' sets i) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have ih' := ih (Nat.le_of_succ_le hk)
      set i0 : Fin n := ⟨k, hk⟩ with hi0def
      by_cases hi0 : i0 ∈ S
      · have hF : S.filter (fun i => i.val < k + 1) = insert i0 (S.filter (fun i => i.val < k)) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨hiS, hik⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 hik with h | h
            · exact Or.inr ⟨hiS, h⟩
            · exact Or.inl (Fin.ext h)
          · rintro (rfl | ⟨hiS, hik⟩)
            · exact ⟨hi0, Nat.lt_succ_self k⟩
            · exact ⟨hiS, Nat.lt_succ_of_lt hik⟩
        have hnot : i0 ∉ S.filter (fun i => i.val < k) := by simp [i0]
        rw [hF, Finset.prod_insert hnot, Finset.set_biInter_insert, ← ih']
        have hA : MeasurableSet[𝓕 (τ i0.castSucc)]
            (⋂ i ∈ S.filter (fun i => i.val < k), Y i ⁻¹' sets i) := by
          refine Finset.measurableSet_biInter _ fun i hi => ?_
          have hik : i.val < k := (Finset.mem_filter.1 hi).2
          have hle : τ i.succ ≤ τ i0.castSucc := hτ (by rw [Fin.le_iff_val_le_val]; simp [i0]; omega)
          exact 𝓕.mono hle _ (hYm i (hsets i (Finset.mem_filter.1 hi).1))
        exact (Indep_iff _ _ Q).1 (hYi i0) _ _ ⟨sets i0, hsets i0 hi0, rfl⟩ hA
      · have hF : S.filter (fun i => i.val < k + 1) = S.filter (fun i => i.val < k) := by
          ext i
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hiS, hik⟩
            refine ⟨hiS, lt_of_le_of_ne (Nat.lt_succ_iff.1 hik) fun h => hi0 ?_⟩
            have : i = i0 := Fin.ext h
            exact this ▸ hiS
          · rintro ⟨hiS, hik⟩
            exact ⟨hiS, Nat.lt_succ_of_lt hik⟩
        rw [hF]
        exact ih'
  have hS : S.filter (fun i => i.val < n) = S := Finset.filter_true_of_mem fun i _ => i.isLt
  simpa [hS] using key n le_rfl

theorem esscher_indepIncrements {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {X : ℝ≥0 → Ω → ℝ} {r : ℝ}
    (hX : Shared.IsSNLevyWrt 𝓕 P X) (hQ : Shared.IsEsscher 𝓕 P Q X r) :
    HasIndepIncrements X Q := by
  intro n t ht
  have hadm : ∀ u v : ℝ≥0, u ≤ v → Measurable[𝓕 v] (X u) := fun u v huv =>
    (hX.adapted u).mono (𝓕.mono huv) le_rfl
  refine iIndepFun_of_filtration (𝓕 := 𝓕) _ t ht (fun i => ?_) (fun i => ?_)
  · exact (hadm _ _ le_rfl).sub (hadm _ _ (ht (by rw [Fin.le_iff_val_le_val]; simp)))
  · have h := esscher_indep_past hX hQ (t i.castSucc) (t i.succ - t i.castSucc)
    rwa [add_tsub_cancel_of_le (ht (by rw [Fin.le_iff_val_le_val]; simp))] at h

lemma esscher_null {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}
    {P Q : Measure Ω} {X : ℝ≥0 → Ω → ℝ} {r : ℝ} (hQ : Shared.IsEsscher 𝓕 P Q X r)
    (hXm : ∀ t, Measurable (X t)) (t : ℝ≥0) {A : Set Ω} (hA : MeasurableSet[𝓕 t] A)
    (h : Q A = 0) : P A = 0 := by
  have hI : Measurable (A.indicator (1 : Ω → ℝ≥0∞)) := (meas_ind_one hA).mono (𝓕.le t) le_rfl
  have h1 := esscher_lintegral hQ hXm t (meas_ind_one hA)
  rw [lintegral_indicator_one (𝓕.le t _ hA), h, eq_comm,
    lintegral_eq_zero_iff (show Measurable (fun ω => essD X r t ω * A.indicator 1 ω) from
      (measurable_essD hXm r t).mul hI)] at h1
  rw [← lintegral_indicator_one (𝓕.le t _ hA), lintegral_eq_zero_iff hI]
  filter_upwards [h1] with ω hω
  have hpos : essD X r t ω ≠ 0 := by
    simp only [essD, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact Real.exp_pos _
  simp only [Pi.zero_apply] at hω ⊢
  exact (mul_eq_zero.1 hω).resolve_left hpos

lemma exists_rat_near (f : ℝ≥0 → ℝ) (hrc : ∀ t, ContinuousWithinAt f (Set.Ici t) t) {t b : ℝ≥0}
    {S : Set ℝ} (hS : S ∈ nhds (f t)) (htb : t < b) :
    ∃ q : ℚ, t ≤ Real.toNNReal q ∧ Real.toNNReal q < b ∧ f (Real.toNNReal q) ∈ S := by
  have hev : ∀ᶠ r in nhdsWithin t (Set.Ici t), f r ∈ S := (hrc t).eventually hS
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp hev
  have hlt : (t : ℝ) < ((min u b : ℝ≥0) : ℝ) := by exact_mod_cast lt_min hu htb
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
  have hq0 : (0 : ℝ) ≤ q := le_trans t.2 hq1.le
  have hqe : ((Real.toNNReal q : ℝ≥0) : ℝ) = q := Real.coe_toNNReal _ hq0
  have h1 : t ≤ Real.toNNReal q := by rw [← NNReal.coe_le_coe, hqe]; exact hq1.le
  have h2 : Real.toNNReal q < min u b := by rw [← NNReal.coe_lt_coe, hqe]; exact hq2
  exact ⟨q, h1, lt_of_lt_of_le h2 (min_le_right _ _), hsub ⟨h1, lt_of_lt_of_le h2 (min_le_left _ _)⟩⟩

lemma monotone_of_rat (f : ℝ≥0 → ℝ) (hrc : ∀ t, ContinuousWithinAt f (Set.Ici t) t)
    (h : ∀ q r : ℚ, Real.toNNReal q ≤ Real.toNNReal r → f (Real.toNNReal q) ≤ f (Real.toNNReal r)) :
    Monotone f := by
  intro s u hsu
  by_contra hlt'
  have hlt := not_le.1 hlt'
  rcases eq_or_lt_of_le hsu with rfl | hsu'
  · exact lt_irrefl _ hlt
  set c := (f u + f s) / 2
  obtain ⟨q, hq1, hq2, hq3⟩ := exists_rat_near f hrc (S := Set.Ioi c) (Ioi_mem_nhds (by
    simp only [c]; linarith)) hsu'
  obtain ⟨r, hr1, -, hr3⟩ := exists_rat_near f hrc (S := Set.Iio c) (Iio_mem_nhds (by
    simp only [c]; linarith)) (lt_add_one u)
  have := h q r (le_trans hq2.le hr1)
  simp only [Set.mem_Ioi, Set.mem_Iio] at hq3 hr3
  linarith

theorem esscher_not_ae_monotone {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}
    {P Q : Measure Ω} {X : ℝ≥0 → Ω → ℝ} {r : ℝ}
    (hX : Shared.IsSNLevyWrt 𝓕 P X) (hQ : Shared.IsEsscher 𝓕 P Q X r) :
    ¬ (∀ᵐ ω ∂Q, Monotone fun t => X t ω) := by
  intro hmono
  apply hX.isSNLevy.not_ae_monotone
  have hXm := hX.isSNLevy.measurable
  have hpair : ∀ q r : ℚ, ∀ᵐ ω ∂P, Real.toNNReal q ≤ Real.toNNReal r →
      X (Real.toNNReal q) ω ≤ X (Real.toNNReal r) ω := by
    intro q r
    by_cases hqr : Real.toNNReal q ≤ Real.toNNReal r
    · have hA : MeasurableSet[𝓕 (Real.toNNReal r)]
          {ω | ¬ (X (Real.toNNReal q) ω ≤ X (Real.toNNReal r) ω)} :=
        (measurableSet_le ((hX.adapted _).mono (𝓕.mono hqr) le_rfl) (hX.adapted _)).compl
      have h1 : ∀ᵐ ω ∂Q, X (Real.toNNReal q) ω ≤ X (Real.toNNReal r) ω := by
        filter_upwards [hmono] with ω hω using hω hqr
      have h2 : ∀ᵐ ω ∂P, X (Real.toNNReal q) ω ≤ X (Real.toNNReal r) ω :=
        ae_iff.2 (esscher_null hQ hXm _ hA (ae_iff.1 h1))
      filter_upwards [h2] with ω hω _ using hω
    · exact Filter.Eventually.of_forall fun ω h => absurd h hqr
  have hall : ∀ᵐ ω ∂P, ∀ q r : ℚ, Real.toNNReal q ≤ Real.toNNReal r →
      X (Real.toNNReal q) ω ≤ X (Real.toNNReal r) ω := by
    rw [ae_all_iff]; intro q; rw [ae_all_iff]; exact hpair q
  filter_upwards [hall] with ω hω
  exact monotone_of_rat _ (hX.isSNLevy.right_continuous ω) hω

theorem esscher_not_ae_antitone {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}
    {P Q : Measure Ω} {X : ℝ≥0 → Ω → ℝ} {r : ℝ}
    (hX : Shared.IsSNLevyWrt 𝓕 P X) (hQ : Shared.IsEsscher 𝓕 P Q X r) :
    ¬ (∀ᵐ ω ∂Q, Antitone fun t => X t ω) := by
  intro hanti
  apply hX.isSNLevy.not_ae_antitone
  have hXm := hX.isSNLevy.measurable
  have hpair : ∀ q r : ℚ, ∀ᵐ ω ∂P, Real.toNNReal q ≤ Real.toNNReal r →
      -X (Real.toNNReal q) ω ≤ -X (Real.toNNReal r) ω := by
    intro q r
    by_cases hqr : Real.toNNReal q ≤ Real.toNNReal r
    · have hA : MeasurableSet[𝓕 (Real.toNNReal r)]
          {ω | ¬ (X (Real.toNNReal r) ω ≤ X (Real.toNNReal q) ω)} :=
        (measurableSet_le (hX.adapted _) ((hX.adapted _).mono (𝓕.mono hqr) le_rfl)).compl
      have h1 : ∀ᵐ ω ∂Q, X (Real.toNNReal r) ω ≤ X (Real.toNNReal q) ω := by
        filter_upwards [hanti] with ω hω using hω hqr
      have h2 : ∀ᵐ ω ∂P, X (Real.toNNReal r) ω ≤ X (Real.toNNReal q) ω :=
        ae_iff.2 (esscher_null hQ hXm _ hA (ae_iff.1 h1))
      filter_upwards [h2] with ω hω _ using neg_le_neg hω
    · exact Filter.Eventually.of_forall fun ω h => absurd h hqr
  have hall : ∀ᵐ ω ∂P, ∀ q r : ℚ, Real.toNNReal q ≤ Real.toNNReal r →
      -X (Real.toNNReal q) ω ≤ -X (Real.toNNReal r) ω := by
    rw [ae_all_iff]; intro q; rw [ae_all_iff]; exact hpair q
  filter_upwards [hall] with ω hω
  have hm := monotone_of_rat (fun t => -X t ω)
    (fun t => (hX.isSNLevy.right_continuous ω t).neg) hω
  exact fun a b hab => neg_le_neg_iff.1 (hm hab)

theorem esscher_isSNLevyWrt {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {X : ℝ≥0 → Ω → ℝ} {r : ℝ}
    (hX : Shared.IsSNLevyWrt 𝓕 P X) (hQ : Shared.IsEsscher 𝓕 P Q X r) :
    Shared.IsSNLevyWrt 𝓕 Q X where
  isSNLevy :=
    { measurable := hX.isSNLevy.measurable
      start_zero := hX.isSNLevy.start_zero
      indep_increments := esscher_indepIncrements hX hQ
      stationary_increments := esscher_stationary hX hQ
      right_continuous := hX.isSNLevy.right_continuous
      left_limits := hX.isSNLevy.left_limits
      no_positive_jumps := hX.isSNLevy.no_positive_jumps
      not_ae_monotone := esscher_not_ae_monotone hX hQ
      not_ae_antitone := esscher_not_ae_antitone hX hQ }
  adapted := hX.adapted
  indep_past := esscher_indep_past hX hQ
  right_continuous_filtration := hX.right_continuous_filtration

theorem esscher_psi {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {X : ℝ≥0 → Ω → ℝ} {r : ℝ}
    (hX : Shared.IsSNLevyWrt 𝓕 P X) (hQ : Shared.IsEsscher 𝓕 P Q X r)
    (hψ : Shared.psi P X 1 = r) {θ : ℝ} (hθ : 0 ≤ θ) :
    Shared.psi Q X θ = Shared.tilt P X 1 θ := by
  have hXQ := esscher_isSNLevyWrt hX hQ
  have hXm := hX.isSNLevy.measurable
  have h1 := mgf_exp 𝓕 Q X hXQ hθ 1
  have h2 := mgf_exp 𝓕 P X hX (show 0 ≤ θ + 1 by linarith) 1
  have hm : Measurable[𝓕 1] (fun ω => ENNReal.ofReal (Real.exp (θ * X 1 ω))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ((hX.adapted 1).const_mul θ))
  rw [esscher_lintegral hQ hXm 1 hm] at h1
  have h3 : ∫⁻ ω, essD X r 1 ω * ENNReal.ofReal (Real.exp (θ * X 1 ω)) ∂P =
      ENNReal.ofReal (Real.exp (-r)) * ∫⁻ ω, ENNReal.ofReal (Real.exp ((θ + 1) * X 1 ω)) ∂P := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun ω => ?_
    simp only [essD, NNReal.coe_one, mul_one]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add, ← Real.exp_add]
    congr 2
    ring
  rw [h3, h2, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add] at h1
  have h4 := (ENNReal.ofReal_eq_ofReal_iff (Real.exp_pos _).le (Real.exp_pos _).le).1 h1
  have h5 := Real.exp_injective h4
  simp only [NNReal.coe_one, one_mul] at h5
  unfold Shared.tilt
  rw [hψ]
  linarith

end Avram2004.Markov92562e40

namespace Avram2004.Markov92562e40

open Filter Topology

noncomputable def supP {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (p : ℝ × Ω) : ℝ :=
  X (Real.toNNReal p.1) p.2 - Ynr X p

lemma supP_eq {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (p : ℝ × Ω) :
    supP X p = sSup ((fun u => X u p.2) '' Set.Iic (Real.toNNReal p.1)) := by
  unfold supP Ynr; ring

lemma measurable_supP {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Shared.IsSNLevy P X) : Measurable (supP X) := by
  have hj := measurable_joint_of_rc X hX.measurable (fun ω t => hX.right_continuous ω t)
  have hc : Measurable (fun p : ℝ × Ω => X (Real.toNNReal p.1) p.2) :=
    hj.comp (measurable_real_toNNReal.prodMap measurable_id)
  exact hc.sub (measurable_Ynr hX)

lemma supP_bdd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Shared.IsSNLevy P X) (t : ℝ≥0) (ω : Ω) : BddAbove ((fun u => X u ω) '' Set.Iic t) :=
  bddAbove_of_cadlag (fun r => X r ω) (hX.right_continuous ω) (hX.left_limits ω) t

lemma supP_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Shared.IsSNLevy P X) (p : ℝ × Ω) : 0 ≤ supP X p := by
  rw [supP_eq]
  exact le_csSup_of_le (supP_bdd hX _ _) ⟨0, Set.mem_Iic.2 (by simp), rfl⟩
    (hX.start_zero p.2).symm.le

lemma supP_gt_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Shared.IsSNLevy P X) {a : ℝ} (ha : 0 ≤ a) (p : ℝ × Ω) :
    a < supP X p ↔ p ∈ Ex X a := by
  rw [supP_eq, lt_csSup_iff (supP_bdd hX _ _)
    ⟨_, Real.toNNReal p.1, Set.mem_Iic.2 le_rfl, rfl⟩]
  have h := (exceed_before (fun u => X u p.2) (hX.start_zero p.2) (hX.left_limits p.2)
    (fun s hs => hX.no_positive_jumps p.2 s hs) ha (Real.toNNReal p.1)).symm
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, hb⟩
    exact h.1 ⟨u, Set.mem_Iic.1 hu, hb⟩
  · intro hp
    obtain ⟨u, hu, hb⟩ := h.2 hp
    exact ⟨_, ⟨u, Set.mem_Iic.2 hu, rfl⟩, hb⟩

lemma refl_eq_decomp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Shared.IsSNLevy P X) (s x : ℝ) (p : ℝ × Ω) :
    Shared.refl s x X (Real.toNNReal p.1) p.2 = max (s - x - supP X p) 0 - Ynr X p := by
  have hY : Ynr X p = X (Real.toNNReal p.1) p.2 - supP X p := by unfold supP; ring
  set t := Real.toNNReal p.1
  have hI : Set.Icc (0 : ℝ≥0) t = Set.Iic t := by
    ext u; simp only [Set.mem_Icc, Set.mem_Iic, zero_le, true_and]
  have himg : (fun u => x + X u p.2) '' Set.Iic t =
      (fun z => x + z) '' ((fun u => X u p.2) '' Set.Iic t) := (Set.image_image _ _ _).symm
  have hsup : sSup ((fun u => x + X u p.2) '' Set.Icc 0 t) = x + supP X p := by
    rw [hI, himg, supP_eq]
    exact ((monotone_id.const_add x).map_csSup_of_continuousAt
      (continuous_const.add continuous_id).continuousAt
      (⟨X t p.2, t, Set.mem_Iic.2 le_rfl, rfl⟩ : ((fun u => X u p.2) '' Set.Iic t).Nonempty)
      (supP_bdd hX t p.2)).symm
  unfold Shared.refl Shared.runMax
  rw [hsup, hY]
  simp only [max_def]
  split_ifs <;> linarith

noncomputable abbrev expLaw (κ : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ioi (0 : ℝ))).withDensity (fun a => ENNReal.ofReal (κ * Real.exp (-(κ * a))))

lemma expLaw_Ioi {κ : ℝ} (hκ : 0 < κ) (a : ℝ) :
    expLaw κ (Set.Ioi a) = ENNReal.ofReal (Real.exp (-(κ * max a 0))) := by
  rw [withDensity_apply _ measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    Set.Ioi_inter_Ioi]
  have h : ∀ z : ℝ, ENNReal.ofReal (κ * Real.exp (-(κ * z))) =
      ENNReal.ofReal κ * ENNReal.ofReal (Real.exp ((-κ) * z)) := by
    intro z; rw [← ENNReal.ofReal_mul hκ.le]; congr 2; ring
  simp_rw [h]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_exp_Ioi_c (by linarith : -κ < 0), ← ENNReal.ofReal_mul hκ.le]
  congr 1
  rw [neg_div_neg_eq, neg_mul]
  field_simp

lemma expLaw_lt_top {κ : ℝ} (hκ : 0 < κ) (a : ℝ) : expLaw κ (Set.Ioi a) < ⊤ := by
  rw [expLaw_Ioi hκ]; exact ENNReal.ofReal_lt_top

theorem joint_rect {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q : ℝ} (hq : 0 < q) (a : ℝ) {B : Set ℝ} (hB : MeasurableSet B) :
    ((nuq q).prod P) ({p | a < supP X p} ∩ Ynr X ⁻¹' B) =
      ENNReal.ofReal (Real.exp (-(kap P X q * max a 0))) * ((nuq q).prod P) (Ynr X ⁻¹' B) := by
  have hXL := hX.isSNLevy
  haveI := nuq_finite hq
  set μ := (nuq q).prod P with hμ
  have hpos : ∀ b : ℝ, 0 < b → μ ({p | b < supP X p} ∩ Ynr X ⁻¹' B) =
      ENNReal.ofReal (Real.exp (-(kap P X q * b))) * μ (Ynr X ⁻¹' B) := by
    intro b hb
    have hE : {p | b < supP X p} = Ex X b := by
      ext p; exact supP_gt_iff hXL hb.le p
    rw [hE]
    exact law_Ex 𝓕 P X hX hq hb hB
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have hU : {p | a < supP X p} = Set.univ := by
      ext p; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      exact lt_of_lt_of_le ha (supP_nonneg hXL p)
    rw [hU, Set.univ_inter, max_eq_right ha.le]
    simp
  · set s : ℕ → Set (ℝ × Ω) := fun n => {p | 1 / ((n : ℝ) + 1) < supP X p} ∩ Ynr X ⁻¹' B
    have hmono : Monotone s := by
      intro i j hij p hp
      have h1 : 1 / ((i : ℝ) + 1) < supP X p := hp.1
      have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
      have hle : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
        one_div_le_one_div_of_le hi (by exact_mod_cast Nat.add_le_add_right hij 1)
      exact ⟨show 1 / ((j : ℝ) + 1) < supP X p from lt_of_le_of_lt hle h1, hp.2⟩
    have hU : (⋃ n, s n) = {p | 0 < supP X p} ∩ Ynr X ⁻¹' B := by
      ext p
      simp only [s, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_preimage]
      constructor
      · rintro ⟨n, h1, h2⟩
        exact ⟨lt_trans (by positivity) h1, h2⟩
      · rintro ⟨h1, h2⟩
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt h1
        exact ⟨n, hn, h2⟩
    have hl1 := tendsto_measure_iUnion_atTop (μ := μ) hmono
    rw [hU] at hl1
    have hfun : (μ ∘ s) = fun n : ℕ =>
        ENNReal.ofReal (Real.exp (-(kap P X q * (1 / ((n : ℝ) + 1))))) * μ (Ynr X ⁻¹' B) := by
      funext n; exact hpos _ (by positivity)
    rw [hfun] at hl1
    have hl2 : Tendsto (fun n : ℕ =>
        ENNReal.ofReal (Real.exp (-(kap P X q * (1 / ((n : ℝ) + 1))))) * μ (Ynr X ⁻¹' B)) atTop
        (𝓝 (ENNReal.ofReal (Real.exp (-(kap P X q * 0))) * μ (Ynr X ⁻¹' B))) := by
      refine ENNReal.Tendsto.mul_const ?_ (Or.inr (measure_ne_top _ _))
      refine ENNReal.tendsto_ofReal ((Real.continuous_exp.tendsto _).comp ?_)
      exact ((tendsto_one_div_add_atTop_nhds_zero_nat.const_mul _).neg)
    rw [tendsto_nhds_unique hl1 hl2, max_self]
  · rw [max_eq_left ha.le]
    exact hpos a ha

theorem joint_law {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q : ℝ} (hq : 0 < q) :
    (expLaw (kap P X q)).prod (((nuq q).prod P).map (Ynr X)) =
      ((nuq q).prod P).map (fun p => (supP X p, Ynr X p)) := by
  have hXL := hX.isSNLevy
  haveI := nuq_finite hq
  have hκ := kap_pos 𝓕 P X hX hq
  have hpair : Measurable (fun p : ℝ × Ω => (supP X p, Ynr X p)) :=
    (measurable_supP hXL).prodMk (measurable_Ynr hXL)
  have hC : MeasurableSpace.generateFrom (Set.range (Set.Ioi : ℝ → Set ℝ)) =
      (inferInstance : MeasurableSpace ℝ) :=
    (borel_eq_generateFrom_Ioi ℝ).symm.trans BorelSpace.measurable_eq.symm
  have h3C : (expLaw (kap P X q)).FiniteSpanningSetsIn (Set.range (Set.Ioi : ℝ → Set ℝ)) :=
    { set := fun n => Set.Ioi (-(n : ℝ))
      set_mem := fun n => ⟨_, rfl⟩
      finite := fun n => expLaw_lt_top hκ _
      spanning := by
        ext z
        simp only [Set.mem_iUnion, Set.mem_Ioi, Set.mem_univ, iff_true]
        obtain ⟨n, hn⟩ := exists_nat_gt (-z)
        exact ⟨n, by linarith⟩ }
  refine Measure.prod_eq_generateFrom hC MeasurableSpace.generateFrom_measurableSet isPiSystem_Ioi
    MeasurableSpace.isPiSystem_measurableSet h3C (Measure.toFiniteSpanningSetsIn _) ?_
  rintro _ ⟨a, rfl⟩ B hB
  rw [Measure.map_apply hpair (measurableSet_Ioi.prod hB),
    Measure.map_apply (measurable_Ynr hXL) hB, expLaw_Ioi hκ, Set.mk_preimage_prod]
  exact joint_rect 𝓕 P X hX hq a hB

theorem refl_resolvent {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q : ℝ} (hq : 0 < q) (s x : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p, g (Shared.refl s x X (Real.toNNReal p.1) p.2) ∂((nuq q).prod P) =
      ∫⁻ p, ∫⁻ a, g (max (s - x - a) 0 - Ynr X p) ∂(expLaw (kap P X q)) ∂((nuq q).prod P) := by
  have hXL := hX.isSNLevy
  haveI := nuq_finite hq
  set G : ℝ × ℝ → ℝ≥0∞ := fun z => g (max (s - x - z.1) 0 - z.2) with hG
  have hGm : Measurable G :=
    hg.comp (((measurable_const.sub measurable_fst).max measurable_const).sub measurable_snd)
  have hpair : Measurable (fun p : ℝ × Ω => (supP X p, Ynr X p)) :=
    (measurable_supP hXL).prodMk (measurable_Ynr hXL)
  have h1 : ∫⁻ p, g (Shared.refl s x X (Real.toNNReal p.1) p.2) ∂((nuq q).prod P) =
      ∫⁻ p, G (supP X p, Ynr X p) ∂((nuq q).prod P) := by
    refine lintegral_congr fun p => ?_
    simp only [hG, refl_eq_decomp hXL s x p]
  have hF : Measurable fun z : ℝ => ∫⁻ a, G (a, z) ∂(expLaw (kap P X q)) :=
    (hGm.comp (measurable_snd.prodMk measurable_fst)).lintegral_prod_right'
  rw [h1, ← lintegral_map hGm hpair, ← joint_law 𝓕 P X hX hq, lintegral_prod_symm _ hGm.aemeasurable,
    lintegral_map hF (measurable_Ynr hXL)]

end Avram2004.Markov92562e40

namespace Avram2004.Markov92562e40

open Filter Topology

theorem kap_esscher {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {X : ℝ≥0 → Ω → ℝ} {r : ℝ}
    (hX : Shared.IsSNLevyWrt 𝓕 P X) (hQ : Shared.IsEsscher 𝓕 P Q X r)
    (hψ : Shared.psi P X 1 = r) (hr : 0 ≤ r) {β : ℝ} (hβ : 0 < β) :
    kap Q X β = kap P X (β + r) - 1 := by
  have hXQ := esscher_isSNLevyWrt hX hQ
  have hp : 0 < β + r := by linarith
  have key : ∀ θ : ℝ, 0 ≤ θ → (θ < kap Q X β ↔ θ + 1 < kap P X (β + r)) := by
    intro θ hθ
    rw [← psi_lt_iff 𝓕 Q X hXQ hβ hθ, ← psi_lt_iff 𝓕 P X hX hp (by linarith),
      esscher_psi hX hQ hψ hθ]
    unfold Shared.tilt
    rw [hψ]
    constructor <;> intro h <;> linarith
  have hκQ := kap_pos 𝓕 Q X hXQ hβ
  have h1 : 1 < kap P X (β + r) := by
    rw [← psi_lt_iff 𝓕 P X hX hp zero_le_one, hψ]
    linarith
  apply le_antisymm
  · by_contra hc
    have hc' := not_le.1 hc
    have := (key _ (by linarith)).1 hc'
    linarith
  · by_contra hc
    have hc' := not_le.1 hc
    have := (key _ hκQ.le).2 (by linarith)
    exact lt_irrefl _ this

theorem Wq_esscher {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {X : ℝ≥0 → Ω → ℝ} {r : ℝ}
    (hX : Shared.IsSNLevyWrt 𝓕 P X) (hQ : Shared.IsEsscher 𝓕 P Q X r)
    (hψ : Shared.psi P X 1 = r) (hr : 0 ≤ r) {β : ℝ} (hβ : 0 < β) :
    Wq Q X β = fun x => Real.exp (-x) * Wq P X (β + r) x := by
  have hXQ := esscher_isSNLevyWrt hX hQ
  have hp : 0 < β + r := by linarith
  have hT : Shared.tilt Q X 0 = Shared.psi Q X := by
    funext θ
    simp [Shared.tilt, Shared.psi]
  have hPhi : Shared.Phi (Shared.tilt Q X 0) β = kap Q X β := by
    rw [hT]; exact Phi_eq_kap 𝓕 Q X hXQ hβ
  refine isScaleFun_unique (isScaleFun_Wq' 𝓕 Q X hXQ hβ) ⟨?_, ?_, ?_, ?_⟩
  · intro x
    exact mul_nonneg (Real.exp_pos _).le (Wq_nonneg 𝓕 P X hX hp x)
  · intro x hx
    simp [Wq, hx]
  · exact (Real.continuous_exp.comp continuous_neg).continuousOn.mul
      (isScaleFun_Wq' 𝓕 P X hX hp).2.2.1
  · intro θ hθ
    have hθ0 : 0 ≤ θ := le_of_lt (lt_trans (kap_pos 𝓕 Q X hXQ hβ) (hPhi ▸ hθ))
    rw [hPhi, kap_esscher hX hQ hψ hr hβ] at hθ
    have hθ1 : kap P X (β + r) < θ + 1 := by linarith
    obtain ⟨hint, hval⟩ := laplace_Wq 𝓕 P X hX hp hθ1
    have hfun : (fun x => Real.exp (-θ * x) * (Real.exp (-x) * Wq P X (β + r) x)) =
        fun x => Real.exp (-(θ + 1) * x) * Wq P X (β + r) x := by
      funext x
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    beta_reduce
    refine ⟨by rw [hfun]; exact hint, ?_⟩
    rw [hfun, hval, hT, esscher_psi hX hQ hψ hθ0]
    unfold Shared.tilt
    rw [hψ]
    congr 1
    ring

end Avram2004.Markov92562e40

namespace Avram2004.Markov92562e40

open Filter Topology

theorem freeze {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    (t : ℝ≥0) {V : Ω → ℝ} (hV : Measurable[𝓕 t] V) {F : ℝ × (ℝ≥0 → ℝ) → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ ω, F (V ω, postPath X t ω) ∂P = ∫⁻ ω, ∫⁻ ω', F (V ω, fun u => X u ω') ∂P ∂P := by
  have hXL := hX.isSNLevy
  have hXm := hXL.measurable
  have hV' : Measurable V := hV.mono (𝓕.le t) le_rfl
  have hpp : Measurable (postPath X t) :=
    measurable_pi_lambda _ fun u => (hXm _).sub (hXm _)
  have hpath : Measurable (fun ω (u : ℝ≥0) => X u ω) := measurable_pi_lambda _ fun u => hXm u
  have hind : IndepFun V (postPath X t) P := by
    have h1 := (indep_postIncrements_past 𝓕 P X hX t).symm
    have h2 : MeasurableSpace.comap (postPath X t) MeasurableSpace.pi =
        ⨆ u, MeasurableSpace.comap (fun ω => X (t + u) ω - X t ω)
          (inferInstance : MeasurableSpace ℝ) := by
      rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
      congr 1
      funext u
      rw [MeasurableSpace.comap_comp]
      rfl
    show Indep (MeasurableSpace.comap V inferInstance)
      (MeasurableSpace.comap (postPath X t) MeasurableSpace.pi) P
    rw [h2]
    exact indep_of_indep_of_le_left h1 hV.comap_le
  have hmap : P.map (fun ω => (V ω, postPath X t ω)) = (P.map V).prod (P.map (postPath X t)) :=
    (indepFun_iff_map_prod_eq_prod_map_map' hV'.aemeasurable hpp.aemeasurable inferInstance
      inferInstance).1 hind
  have hid : P.map (postPath X t) = P.map (fun ω (u : ℝ≥0) => X u ω) :=
    (identDistrib_postIncrements P X hXL t).map_eq
  have hpair : Measurable (fun ω => (V ω, postPath X t ω)) := hV'.prodMk hpp
  calc ∫⁻ ω, F (V ω, postPath X t ω) ∂P
      = ∫⁻ z, F z ∂(P.map (fun ω => (V ω, postPath X t ω))) := (lintegral_map hF hpair).symm
    _ = ∫⁻ z, F z ∂((P.map V).prod (P.map (fun ω (u : ℝ≥0) => X u ω))) := by rw [hmap, hid]
    _ = ∫⁻ v, ∫⁻ w, F (v, w) ∂(P.map (fun ω (u : ℝ≥0) => X u ω)) ∂(P.map V) :=
        lintegral_prod _ hF.aemeasurable
    _ = ∫⁻ ω, ∫⁻ w, F (V ω, w) ∂(P.map (fun ω (u : ℝ≥0) => X u ω)) ∂P :=
        lintegral_map hF.lintegral_prod_right' hV'
    _ = ∫⁻ ω, ∫⁻ ω', F (V ω, fun u => X u ω') ∂P ∂P := by
        refine lintegral_congr fun ω => ?_
        exact lintegral_map (hF.comp (measurable_const.prodMk measurable_id)) hpath

end Avram2004.Markov92562e40

namespace Avram2004.Markov92562e40

open Filter Topology

theorem freezeE {Ω E : Type*} {m : MeasurableSpace Ω} [MeasurableSpace E] (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    (t : ℝ≥0) {V : Ω → E} (hV : Measurable[𝓕 t] V) {F : E × (ℝ≥0 → ℝ) → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ ω, F (V ω, postPath X t ω) ∂P = ∫⁻ ω, ∫⁻ ω', F (V ω, fun u => X u ω') ∂P ∂P := by
  have hXL := hX.isSNLevy
  have hXm := hXL.measurable
  have hV' : Measurable V := hV.mono (𝓕.le t) le_rfl
  have hpp : Measurable (postPath X t) :=
    measurable_pi_lambda _ fun u => (hXm _).sub (hXm _)
  have hpath : Measurable (fun ω (u : ℝ≥0) => X u ω) := measurable_pi_lambda _ fun u => hXm u
  have hind : IndepFun V (postPath X t) P := by
    have h1 := (indep_postIncrements_past 𝓕 P X hX t).symm
    have h2 : MeasurableSpace.comap (postPath X t) MeasurableSpace.pi =
        ⨆ u, MeasurableSpace.comap (fun ω => X (t + u) ω - X t ω)
          (inferInstance : MeasurableSpace ℝ) := by
      rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
      congr 1
      funext u
      rw [MeasurableSpace.comap_comp]
      rfl
    show Indep (MeasurableSpace.comap V inferInstance)
      (MeasurableSpace.comap (postPath X t) MeasurableSpace.pi) P
    rw [h2]
    exact indep_of_indep_of_le_left h1 hV.comap_le
  have hmap : P.map (fun ω => (V ω, postPath X t ω)) = (P.map V).prod (P.map (postPath X t)) :=
    (indepFun_iff_map_prod_eq_prod_map_map' hV'.aemeasurable hpp.aemeasurable inferInstance
      inferInstance).1 hind
  have hid : P.map (postPath X t) = P.map (fun ω (u : ℝ≥0) => X u ω) :=
    (identDistrib_postIncrements P X hXL t).map_eq
  have hpair : Measurable (fun ω => (V ω, postPath X t ω)) := hV'.prodMk hpp
  calc ∫⁻ ω, F (V ω, postPath X t ω) ∂P
      = ∫⁻ z, F z ∂(P.map (fun ω => (V ω, postPath X t ω))) := (lintegral_map hF hpair).symm
    _ = ∫⁻ z, F z ∂((P.map V).prod (P.map (fun ω (u : ℝ≥0) => X u ω))) := by rw [hmap, hid]
    _ = ∫⁻ v, ∫⁻ w, F (v, w) ∂(P.map (fun ω (u : ℝ≥0) => X u ω)) ∂(P.map V) :=
        lintegral_prod _ hF.aemeasurable
    _ = ∫⁻ ω, ∫⁻ w, F (V ω, w) ∂(P.map (fun ω (u : ℝ≥0) => X u ω)) ∂P :=
        lintegral_map hF.lintegral_prod_right' hV'
    _ = ∫⁻ ω, ∫⁻ ω', F (V ω, fun u => X u ω') ∂P ∂P := by
        refine lintegral_congr fun ω => ?_
        exact lintegral_map (hF.comp (measurable_const.prodMk measurable_id)) hpath

lemma freeze_set {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    (t : ℝ≥0) {V : Ω → ℝ} (hV : Measurable[𝓕 t] V) {A : Set Ω} (hA : MeasurableSet[𝓕 t] A)
    {G : ℝ × (ℝ≥0 → ℝ) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω in A, G (V ω, postPath X t ω) ∂P = ∫⁻ ω in A, ∫⁻ ω', G (V ω, fun u => X u ω') ∂P ∂P := by
  have hAm : MeasurableSet A := 𝓕.le t A hA
  have hι𝓕 : Measurable[𝓕 t] (A.indicator (fun _ => (1 : ℝ≥0∞))) :=
    measurable_const.indicator hA
  have hF : Measurable (fun z : (ℝ≥0∞ × ℝ) × (ℝ≥0 → ℝ) => z.1.1 * G (z.1.2, z.2)) :=
    (measurable_fst.comp measurable_fst).mul
      (hG.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have h := freezeE 𝓕 P X hX t (V := fun ω => (A.indicator (fun _ => (1 : ℝ≥0∞)) ω, V ω))
    (hι𝓕.prodMk hV) hF
  have hL : ∀ g : Ω → ℝ≥0∞, ∫⁻ ω in A, g ω ∂P =
      ∫⁻ ω, A.indicator (fun _ => (1 : ℝ≥0∞)) ω * g ω ∂P := by
    intro g
    rw [← lintegral_indicator hAm]
    refine lintegral_congr fun ω => ?_
    by_cases hω : ω ∈ A <;> simp [Set.indicator, hω]
  rw [hL, hL]
  refine h.trans ?_
  refine lintegral_congr fun ω => ?_
  by_cases hω : ω ∈ A <;> simp [Set.indicator, hω]

lemma refl_eq_Yform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Shared.IsSNLevy P X) (y : ℝ) (p : ℝ × Ω) :
    Shared.refl y 0 X (Real.toNNReal p.1) p.2 = max (y - supP X p) 0 - Ynr X p := by
  have h := refl_eq_decomp hX y 0 p
  rw [sub_zero] at h
  exact h

lemma measurable_reflY {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Shared.IsSNLevy P X) :
    Measurable (fun z : ℝ × (ℝ × Ω) => Shared.refl z.1 0 X (Real.toNNReal z.2.1) z.2.2) := by
  have heq : (fun z : ℝ × (ℝ × Ω) => Shared.refl z.1 0 X (Real.toNNReal z.2.1) z.2.2) =
      fun z => max (z.1 - supP X z.2) 0 - Ynr X z.2 :=
    funext fun z => refl_eq_Yform hX z.1 z.2
  rw [heq]
  exact ((measurable_fst.sub ((measurable_supP hX).comp measurable_snd)).max
    measurable_const).sub ((measurable_Ynr hX).comp measurable_snd)

lemma measurable_refl_past {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X) (y : ℝ) (t : ℝ≥0) :
    Measurable[𝓕 t] (fun ω => Shared.refl y 0 X t ω) := by
  have hXL := hX.isSNLevy
  have heq : (fun ω => Shared.refl y 0 X t ω) =
      fun ω => max (y - (X t ω - Ynr X ((t : ℝ), ω))) 0 - Ynr X ((t : ℝ), ω) := by
    funext ω
    have h := refl_eq_Yform hXL y ((t : ℝ), ω)
    simp only [Real.toNNReal_coe] at h
    rw [h]
    unfold supP
    simp only [Real.toNNReal_coe]
  have hY := measurable_Ynr_past 𝓕 P X hX (t : ℝ)
  rw [Real.toNNReal_coe] at hY
  rw [heq]
  exact ((measurable_const.sub ((hX.adapted t).sub hY)).max measurable_const).sub hY

noncomputable def reflQ (r : ℝ≥0) (z : ℝ × (ℝ≥0 → ℝ)) : ℝ :=
  max (z.1 - z.2 r) (-Real.log (rexpQ 1 r z.2).toReal)

lemma measurable_reflQ (r : ℝ≥0) : Measurable (reflQ r) :=
  (measurable_fst.sub ((measurable_pi_apply r).comp measurable_snd)).max
    (Real.measurable_log.comp (ENNReal.measurable_toReal.comp
      ((measurable_rexpQ 1 r).comp measurable_snd))).neg

lemma reflQ_eq (r : ℝ≥0) (v : ℝ) (w : ℝ≥0 → ℝ) (hrc : ∀ t, ContinuousWithinAt w (Set.Ici t) t)
    (hb : BddAbove (w '' Set.Iic r)) :
    reflQ r (v, w) = max v (sSup (w '' Set.Iic r)) - w r := by
  unfold reflQ
  rw [← rexpP_eq_rexpQ 1 r w hrc, rexpP_eq_sup zero_le_one r w hb, one_mul,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp, neg_neg]
  exact max_sub_sub_right v _ (w r)

lemma refl_eq_reflQ {Ω : Type*} (Z : ℝ≥0 → Ω → ℝ) (v : ℝ) (r : ℝ≥0) (ω : Ω)
    (hrc : ∀ t, ContinuousWithinAt (fun u => Z u ω) (Set.Ici t) t)
    (hb : BddAbove ((fun u => Z u ω) '' Set.Iic r)) :
    Shared.refl v 0 Z r ω = reflQ r (v, fun u => Z u ω) := by
  rw [reflQ_eq r v _ hrc hb]
  have hI : Set.Icc (0 : ℝ≥0) r = Set.Iic r := by
    ext u; simp only [Set.mem_Icc, Set.mem_Iic, zero_le, true_and]
  unfold Shared.refl Shared.runMax
  simp only [zero_add]
  rw [hI]

lemma runMax_bdd_G {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Shared.IsSNLevy P X) (x : ℝ) (t : ℝ≥0) (ω : Ω) :
    BddAbove ((fun u => x + X u ω) '' Set.Icc 0 t) := by
  obtain ⟨C, hC⟩ := supP_bdd hX t ω
  refine ⟨x + C, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have := hC ⟨u, Set.mem_Iic.2 hu.2, rfl⟩
  simp only at this ⊢
  linarith

lemma postPath_bdd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Shared.IsSNLevy P X) (t r : ℝ≥0) (ω : Ω) :
    BddAbove ((fun u => X (t + u) ω - X t ω) '' Set.Iic r) := by
  obtain ⟨C, hC⟩ := supP_bdd hX (t + r) ω
  refine ⟨C - X t ω, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have := hC ⟨t + u, Set.mem_Iic.2 (add_le_add le_rfl (Set.mem_Iic.1 hu)), rfl⟩
  simp only at this ⊢
  linarith

lemma refl_shift_G {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Shared.IsSNLevy P X) (s x : ℝ) (t₀ u : ℝ≥0) (ω : Ω) :
    Shared.refl s x X (t₀ + u) ω =
      Shared.refl (Shared.refl s x X t₀ ω) 0 (fun v ω => X (t₀ + v) ω - X t₀ ω) u ω := by
  set S1 := (fun w => x + X w ω) '' Set.Icc 0 (t₀ + u) with hS1
  set A := (fun w => x + X w ω) '' Set.Icc 0 t₀ with hA
  set B := (fun v => X (t₀ + v) ω - X t₀ ω) '' Set.Icc 0 u with hB
  have hbS1 : BddAbove S1 := runMax_bdd_G hX x (t₀ + u) ω
  have hneA : A.Nonempty := ⟨_, ⟨0, ⟨le_refl 0, (zero_le : (0:ℝ≥0) ≤ t₀)⟩, rfl⟩⟩
  have hneB : B.Nonempty := ⟨_, ⟨0, ⟨le_refl 0, (zero_le : (0:ℝ≥0) ≤ u)⟩, rfl⟩⟩
  have hneS1 : S1.Nonempty := ⟨_, ⟨0, ⟨le_refl 0, zero_le⟩, rfl⟩⟩
  have hbA : BddAbove A := runMax_bdd_G hX x t₀ ω
  have hBle : ∀ b ∈ B, b ≤ sSup S1 - x - X t₀ ω := by
    rintro _ ⟨v, hv, rfl⟩
    have : x + X (t₀ + v) ω ≤ sSup S1 :=
      le_csSup hbS1 ⟨t₀ + v, ⟨zero_le, (add_le_add_iff_left t₀).2 hv.2⟩, rfl⟩
    simp only; linarith
  have hbB : BddAbove B := ⟨_, hBle⟩
  have hsup : sSup S1 = max (sSup A) (x + X t₀ ω + sSup B) := by
    apply le_antisymm
    · refine csSup_le hneS1 ?_
      rintro _ ⟨w, hw, rfl⟩
      by_cases hwt : w ≤ t₀
      · exact le_trans (le_csSup hbA ⟨w, ⟨hw.1, hwt⟩, rfl⟩) (le_max_left _ _)
      · have hlt : t₀ ≤ w := le_of_lt (lt_of_not_ge hwt)
        have hv : w - t₀ ∈ Set.Icc (0 : ℝ≥0) u := ⟨zero_le, by
          rw [tsub_le_iff_left]; exact hw.2⟩
        have hb := le_csSup hbB ⟨w - t₀, hv, rfl⟩
        simp only at hb
        rw [add_tsub_cancel_of_le hlt] at hb
        refine le_trans ?_ (le_max_right _ _)
        simp only; linarith
    · refine max_le ?_ ?_
      · exact csSup_le_csSup hbS1 hneA (Set.image_mono (Set.Icc_subset_Icc_right le_self_add))
      · have := csSup_le hneB hBle
        linarith
  unfold Shared.refl Shared.runMax
  simp only [zero_add]
  rw [← hS1, ← hA, ← hB, hsup]
  have key : max (max s (sSup A) - (x + X t₀ ω)) (sSup B)
      = max s (max (sSup A) (x + X t₀ ω + sSup B)) - (x + X t₀ ω) := by
    simp only [max_def]; split_ifs <;> linarith
  rw [key]; ring

lemma refl_post_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Shared.IsSNLevy P X) (y : ℝ) (t : ℝ≥0) {r : ℝ} (hr : 0 < r) (ω : Ω) :
    Shared.refl y 0 X (Real.toNNReal (r + t)) ω =
      reflQ (Real.toNNReal r) (Shared.refl y 0 X t ω, postPath X t ω) := by
  have ht : Real.toNNReal (r + t) = t + Real.toNNReal r := by
    rw [Real.toNNReal_add hr.le t.coe_nonneg, Real.toNNReal_coe, add_comm]
  rw [ht, refl_shift_G hX y 0 t (Real.toNNReal r) ω]
  exact refl_eq_reflQ _ _ _ _ (post_rc hX t ω) (postPath_bdd hX t _ ω)

lemma setLIntegral_Ioi_shift (g : ℝ → ℝ≥0∞) (a : ℝ) :
    ∫⁻ s in Set.Ioi a, g s = ∫⁻ r in Set.Ioi (0 : ℝ), g (r + a) := by
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
  have h2 : ∫⁻ s, (Set.Ioi a).indicator g s =
      ∫⁻ r, (Set.Ioi a).indicator g (r + a) :=
    (lintegral_add_right_eq_self ((Set.Ioi a).indicator g) a).symm
  rw [h2]
  refine lintegral_congr fun r => ?_
  by_cases hr : 0 < r
  · rw [Set.indicator_of_mem (show r + a ∈ Set.Ioi a by simp [hr]),
      Set.indicator_of_mem (show r ∈ Set.Ioi (0 : ℝ) from hr)]
  · rw [Set.indicator_of_notMem (show r + a ∉ Set.Ioi a by simp; linarith),
      Set.indicator_of_notMem (show r ∉ Set.Ioi (0 : ℝ) from hr)]

noncomputable def resU {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ)
    (β : ℝ) (f : ℝ → ℝ≥0∞) (y : ℝ) : ℝ≥0∞ :=
  ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(β * r))) *
    ∫⁻ ω, f (Shared.refl y 0 X (Real.toNNReal r) ω) ∂P

lemma measurable_resK {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P]
    {X : ℝ≥0 → Ω → ℝ} (hX : Shared.IsSNLevy P X) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun z : ℝ × ℝ => ∫⁻ ω, f (Shared.refl z.1 0 X (Real.toNNReal z.2) ω) ∂P) := by
  have h : Measurable (fun q : (ℝ × ℝ) × Ω =>
      f (Shared.refl q.1.1 0 X (Real.toNNReal q.1.2) q.2)) :=
    (hf.comp (measurable_reflY hX)).comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  exact h.lintegral_prod_right'

lemma measurable_resU {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P]
    {X : ℝ≥0 → Ω → ℝ} (hX : Shared.IsSNLevy P X) (β : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    Measurable (resU P X β f) := by
  have hc : Measurable (fun r : ℝ => ENNReal.ofReal (Real.exp (-(β * r)))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul measurable_id).neg)
  have h : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (Real.exp (-(β * z.2))) *
      ∫⁻ ω, f (Shared.refl z.1 0 X (Real.toNNReal z.2) ω) ∂P) :=
    (hc.comp measurable_snd).mul (measurable_resK hX hf)
  exact h.lintegral_prod_right'

theorem markov_resolvent {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    (β y : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) (t : ℝ≥0) {A : Set Ω}
    (hA : MeasurableSet[𝓕 t] A) :
    ∫⁻ ω in A, (∫⁻ s in Set.Ioi (t : ℝ), ENNReal.ofReal (Real.exp (-(β * s))) *
        f (Shared.refl y 0 X (Real.toNNReal s) ω)) ∂P =
      ENNReal.ofReal (Real.exp (-(β * t))) *
        ∫⁻ ω in A, resU P X β f (Shared.refl y 0 X t ω) ∂P := by
  have hXL := hX.isSNLevy
  have hXm := hXL.measurable
  have hYt𝓕 := measurable_refl_past 𝓕 P X hX y t
  have hYtm : Measurable (fun ω => Shared.refl y 0 X t ω) := hYt𝓕.mono (𝓕.le t) le_rfl
  have hc : Measurable (fun r : ℝ => ENNReal.ofReal (Real.exp (-(β * r)))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul measurable_id).neg)
  have hJ : Measurable (fun p : ℝ × Ω => f (Shared.refl y 0 X (Real.toNNReal p.1) p.2)) :=
    (hf.comp (measurable_reflY hXL)).comp (measurable_const.prodMk measurable_id)
  have hK := measurable_resK (P := P) hXL hf
  have hct : ∀ r : ℝ, ENNReal.ofReal (Real.exp (-(β * (r + t)))) =
      ENNReal.ofReal (Real.exp (-(β * t))) * ENNReal.ofReal (Real.exp (-(β * r))) := by
    intro r
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2; ring

  have hinner : ∀ r ∈ Set.Ioi (0 : ℝ),
      ∫⁻ ω in A, f (Shared.refl y 0 X (Real.toNNReal (r + t)) ω) ∂P =
        ∫⁻ ω in A, ∫⁻ ω', f (Shared.refl (Shared.refl y 0 X t ω) 0 X (Real.toNNReal r) ω') ∂P
          ∂P := by
    intro r hr
    have hr' : 0 < r := hr
    have hG : Measurable (fun z : ℝ × (ℝ≥0 → ℝ) => f (reflQ (Real.toNNReal r) z)) :=
      hf.comp (measurable_reflQ _)
    calc ∫⁻ ω in A, f (Shared.refl y 0 X (Real.toNNReal (r + t)) ω) ∂P
        = ∫⁻ ω in A, f (reflQ (Real.toNNReal r) (Shared.refl y 0 X t ω, postPath X t ω)) ∂P := by
          refine lintegral_congr fun ω => ?_
          rw [refl_post_eq hXL y t hr' ω]
      _ = ∫⁻ ω in A, ∫⁻ ω', f (reflQ (Real.toNNReal r)
            (Shared.refl y 0 X t ω, fun u => X u ω')) ∂P ∂P :=
          freeze_set 𝓕 P X hX t hYt𝓕 hA hG
      _ = _ := by
          refine lintegral_congr fun ω => lintegral_congr fun ω' => ?_
          rw [refl_eq_reflQ X _ _ ω' (hXL.right_continuous ω') (supP_bdd hXL _ ω')]
  have hAm : MeasurableSet A := 𝓕.le t A hA
  calc ∫⁻ ω in A, (∫⁻ s in Set.Ioi (t : ℝ), ENNReal.ofReal (Real.exp (-(β * s))) *
        f (Shared.refl y 0 X (Real.toNNReal s) ω)) ∂P
      = ∫⁻ ω in A, (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(β * (r + t)))) *
          f (Shared.refl y 0 X (Real.toNNReal (r + t)) ω)) ∂P := by
        refine lintegral_congr fun ω => ?_
        exact setLIntegral_Ioi_shift
          (fun s => ENNReal.ofReal (Real.exp (-(β * s))) *
            f (Shared.refl y 0 X (Real.toNNReal s) ω)) t
    _ = ∫⁻ r in Set.Ioi (0 : ℝ), ∫⁻ ω in A, ENNReal.ofReal (Real.exp (-(β * (r + t)))) *
          f (Shared.refl y 0 X (Real.toNNReal (r + t)) ω) ∂P := by
        refine lintegral_lintegral_swap ?_
        exact ((hc.comp (measurable_snd.add_const _)).mul
          (hJ.comp ((measurable_snd.add_const _).prodMk measurable_fst))).aemeasurable
    _ = ∫⁻ r in Set.Ioi (0 : ℝ), ∫⁻ ω in A, ENNReal.ofReal (Real.exp (-(β * (r + t)))) *
          ∫⁻ ω', f (Shared.refl (Shared.refl y 0 X t ω) 0 X (Real.toNNReal r) ω') ∂P ∂P := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hinner r hr]
    _ = ∫⁻ ω in A, (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(β * (r + t)))) *
          ∫⁻ ω', f (Shared.refl (Shared.refl y 0 X t ω) 0 X (Real.toNNReal r) ω') ∂P) ∂P := by
        refine lintegral_lintegral_swap ?_
        exact ((hc.comp (measurable_fst.add_const _)).mul
          (hK.comp ((hYtm.comp measurable_snd).prodMk measurable_fst))).aemeasurable
    _ = ∫⁻ ω in A, ENNReal.ofReal (Real.exp (-(β * t))) *
          resU P X β f (Shared.refl y 0 X t ω) ∂P := by
        refine lintegral_congr fun ω => ?_
        simp_rw [hct, mul_assoc]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        rfl
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

lemma resU_eq_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (hX : Shared.IsSNLevy P X) {β : ℝ} (hβ : 0 < β) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) (y : ℝ) :
    resU P X β f y = ∫⁻ p, f (Shared.refl y 0 X (Real.toNNReal p.1) p.2) ∂((nuq β).prod P) := by
  have := nuq_finite hβ
  have hJ : Measurable (fun p : ℝ × Ω => f (Shared.refl y 0 X (Real.toNNReal p.1) p.2)) :=
    (hf.comp (measurable_reflY hX)).comp (measurable_const.prodMk measurable_id)
  have hc : Measurable (fun r : ℝ => ENNReal.ofReal (Real.exp (-(β * r)))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul measurable_id).neg)
  rw [lintegral_prod _ hJ.aemeasurable, lintegral_withDensity_eq_lintegral_mul _ hc
    hJ.lintegral_prod_right']
  rfl

end Avram2004.Markov92562e40



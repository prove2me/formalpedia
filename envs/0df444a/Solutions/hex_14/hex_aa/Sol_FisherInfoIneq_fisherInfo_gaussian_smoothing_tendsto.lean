-- Prove2me | solution 1 for FisherInfoIneq.fisherInfo_gaussian_smoothing_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-06T19:43:55.053468+00:00
-- url     : https://prove2.me/submissions/04346958-3678-412e-8dc1-9af21f9f7215

import Mathlib
import Definitions.hex_ef.hex_19.Def_FisherInfoIneq_fisherInfo
import Theorems.hex_e6.hex_e6.Thm_FisherInfoIneq_score_sum_condExp

open MeasureTheory ProbabilityTheory Filter Topology Set IsUnifLocDoublingMeasure
open scoped ENNReal NNReal RealInnerProductSpace
open FisherInfoIneq

namespace FisherInfoIneqM6

/-! ### Part 1: Basic `IsACDensity` properties -/

lemma isACDensity_continuous {μ : Measure ℝ} {f g : ℝ → ℝ} (h : IsACDensity μ f g) :
    Continuous f := by
  have h1 : f = fun x => f 0 + ∫ t in (0 : ℝ)..x, g t := by
    ext x; have := h.2.2.2 0 x; linarith
  rw [h1]
  exact continuous_const.add (intervalIntegral.continuous_primitive (fun a b => h.2.2.1 a b) 0)

lemma isACDensity_locallyIntegrable {μ : Measure ℝ} {f g : ℝ → ℝ} (h : IsACDensity μ f g) :
    LocallyIntegrable g volume := by
  intro x
  refine ⟨Icc (x - 1) (x + 1), Icc_mem_nhds (by linarith) (by linarith), ?_⟩
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mp (h.2.2.1 (x - 1) (x + 1))

lemma isACDensity_ae_hasDerivAt {μ : Measure ℝ} {f g : ℝ → ℝ} (h : IsACDensity μ f g) :
    ∀ᵐ x ∂volume, HasDerivAt f (g x) x := by
  have hloc := isACDensity_locallyIntegrable h
  filter_upwards [(vitaliFamily (volume : Measure ℝ) 1).ae_tendsto_average hloc] with x hx
  rw [hasDerivAt_iff_tendsto_slope]
  have hcompl : ({x}ᶜ : Set ℝ) = Iio x ∪ Ioi x := by
    ext y
    simp only [mem_compl_iff, mem_singleton_iff, mem_union, mem_Iio, mem_Ioi]
    exact ne_iff_lt_or_gt
  rw [show 𝓝[≠] x = 𝓝[Iio x ∪ Ioi x] x by rw [hcompl], nhdsWithin_union, tendsto_sup]
  constructor
  · have hleft := hx.comp (Real.tendsto_Icc_vitaliFamily_left x)
    refine hleft.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : y < x)
    simp only [Function.comp_apply, setAverage_eq, Real.volume_real_Icc_of_le hy.le,
      slope_def_field, smul_eq_mul]
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hy.le,
      ← h.2.2.2 y x]
    have hne : x - y ≠ 0 := by linarith
    have hne' : y - x ≠ 0 := by linarith
    field_simp; ring
  · have hright := hx.comp (Real.tendsto_Icc_vitaliFamily_right x)
    refine hright.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : x < y)
    simp only [Function.comp_apply, setAverage_eq, Real.volume_real_Icc_of_le hy.le,
      slope_def_field, smul_eq_mul]
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hy.le,
      ← h.2.2.2 x y]
    have hne : y - x ≠ 0 := by linarith
    field_simp

lemma isACDensity_ae_zero_on_zero {μ : Measure ℝ} {f g : ℝ → ℝ} (h : IsACDensity μ f g) :
    ∀ᵐ x ∂volume, f x = 0 → g x = 0 := by
  filter_upwards [isACDensity_ae_hasDerivAt h] with x hx hfx
  have hmin : IsLocalMin f x :=
    Filter.Eventually.of_forall fun y => by rw [hfx]; exact h.1 y
  exact hmin.hasDerivAt_eq_zero hx

lemma isACDensity_unique {μ : Measure ℝ} [IsFiniteMeasure μ] {f₁ g₁ f₂ g₂ : ℝ → ℝ}
    (h₁ : IsACDensity μ f₁ g₁) (h₂ : IsACDensity μ f₂ g₂) :
    f₁ = f₂ ∧ g₁ =ᵐ[volume] g₂ := by
  have hc₁ := isACDensity_continuous h₁
  have hc₂ := isACDensity_continuous h₂
  have hm₁ : Measurable (fun x => ENNReal.ofReal (f₁ x)) := hc₁.measurable.ennreal_ofReal
  have hm₂ : Measurable (fun x => ENNReal.ofReal (f₂ x)) := hc₂.measurable.ennreal_ofReal
  have hfin₁ : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂volume ≠ ⊤ := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← h₁.2.1]
    exact measure_ne_top μ Set.univ
  have hwd : volume.withDensity (fun x => ENNReal.ofReal (f₁ x)) =
      volume.withDensity (fun x => ENNReal.ofReal (f₂ x)) := by
    rw [← h₁.2.1, ← h₂.2.1]
  have hae_enn : (fun x => ENNReal.ofReal (f₁ x)) =ᵐ[volume] (fun x => ENNReal.ofReal (f₂ x)) :=
    (withDensity_eq_iff hm₁.aemeasurable hm₂.aemeasurable hfin₁).mp hwd
  have hae : f₁ =ᵐ[volume] f₂ := by
    filter_upwards [hae_enn] with x hx
    exact (ENNReal.ofReal_eq_ofReal_iff (h₁.1 x) (h₂.1 x)).mp hx
  have hf : f₁ = f₂ := (hc₁.ae_eq_iff_eq volume hc₂).mp hae
  refine ⟨hf, ?_⟩
  subst hf
  filter_upwards [isACDensity_ae_hasDerivAt h₁, isACDensity_ae_hasDerivAt h₂] with x hx₁ hx₂
  exact hx₁.unique hx₂

lemma isACDensity_score_ae_eq {μ : Measure ℝ} [IsFiniteMeasure μ] {f g : ℝ → ℝ}
    (h : IsACDensity μ f g) :
    score μ =ᵐ[volume] fun x => g x / f x := by
  have hex : ∃ f' g' : ℝ → ℝ, IsACDensity μ f' g' := ⟨f, g, h⟩
  have hspec : IsACDensity μ hex.choose hex.choose_spec.choose := hex.choose_spec.choose_spec
  obtain ⟨hf, hg⟩ := isACDensity_unique hspec h
  have hscore : score μ = fun x => hex.choose_spec.choose x / hex.choose x := by
    unfold score; rw [dif_pos hex]
  rw [hscore]
  filter_upwards [hg] with x hx
  rw [hx, congrFun hf x]

lemma isACDensity_ae_of_volume_ae {μ : Measure ℝ} {f g : ℝ → ℝ} (h : IsACDensity μ f g)
    {p : ℝ → Prop} (hp : ∀ᵐ x ∂volume, p x) : ∀ᵐ x ∂μ, p x := by
  rw [h.2.1]
  exact (withDensity_absolutelyContinuous volume _).ae_le hp

lemma fisherInfo_eq_lintegral {μ : Measure ℝ} [IsFiniteMeasure μ]
    {f g : ℝ → ℝ} (h : IsACDensity μ f g) :
    fisherInfo μ = ∫⁻ x, ENNReal.ofReal (g x ^ 2 / f x) ∂volume := by
  unfold fisherInfo
  refine le_antisymm ?_ ?_
  · exact iInf_le_of_le f (iInf_le_of_le g (iInf_le _ h))
  · refine le_iInf fun f' => le_iInf fun g' => le_iInf fun h' => ?_
    obtain ⟨hf, hg⟩ := isACDensity_unique h' h
    refine le_of_eq (lintegral_congr_ae ?_)
    filter_upwards [hg] with x hx
    rw [hf, hx]

lemma fisherInfo_eq_lintegral_score_sq {μ : Measure ℝ} [IsFiniteMeasure μ]
    {f g : ℝ → ℝ} (h : IsACDensity μ f g) :
    fisherInfo μ = ∫⁻ x, ENNReal.ofReal ((score μ x) ^ 2) ∂μ := by
  rw [fisherInfo_eq_lintegral h]
  have hscore_μ : score μ =ᵐ[μ] fun x => g x / f x :=
    isACDensity_ae_of_volume_ae h (isACDensity_score_ae_eq h)
  have hcongr : ∫⁻ x, ENNReal.ofReal ((score μ x) ^ 2) ∂μ =
      ∫⁻ x, ENNReal.ofReal ((g x / f x) ^ 2) ∂μ :=
    lintegral_congr_ae (hscore_μ.mono fun x hx => by dsimp only; rw [hx])
  rw [hcongr, h.2.1]
  have hcf : Continuous f := isACDensity_continuous h
  have hgf_ae : AEMeasurable (fun x => ENNReal.ofReal ((g x / f x) ^ 2)) volume := by
    have hm_g : AEStronglyMeasurable g volume := (isACDensity_locallyIntegrable h).aestronglyMeasurable
    have hmul : AEStronglyMeasurable (fun x => (g x * (f x)⁻¹) ^ 2) volume :=
      (hm_g.mul hcf.measurable.inv.aestronglyMeasurable).pow 2
    have hdiv : AEStronglyMeasurable (fun x => (g x / f x) ^ 2) volume := by
      simpa [div_eq_mul_inv] using hmul
    exact hdiv.aemeasurable.ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul₀ hcf.measurable.ennreal_ofReal.aemeasurable hgf_ae]
  congr 1; ext x
  dsimp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (h.1 x)]
  congr 1
  by_cases hfx : f x = 0
  · simp [hfx]
  · field_simp

lemma score_aestronglyMeasurable {μ : Measure ℝ} [IsFiniteMeasure μ]
    {f g : ℝ → ℝ} (h : IsACDensity μ f g) :
    AEStronglyMeasurable (score μ) μ := by
  have h1 := isACDensity_ae_of_volume_ae h (isACDensity_score_ae_eq h)
  have hcf : Continuous f := isACDensity_continuous h
  have h2 : AEStronglyMeasurable (fun x => g x / f x) volume := by
    have hmul : AEStronglyMeasurable (fun x => g x * (f x)⁻¹) volume :=
      (isACDensity_locallyIntegrable h).aestronglyMeasurable.mul
        hcf.measurable.inv.aestronglyMeasurable
    simpa [div_eq_mul_inv] using hmul
  have h3 : AEStronglyMeasurable (fun x => g x / f x) μ := by
    rw [h.2.1]
    exact h2.mono_ac (withDensity_absolutelyContinuous _ _)
  exact h3.congr (h1.mono fun _ hx => hx.symm)

/-! ### Part 2: Upper bound `J(N + Z) ≤ J(N)` via `score_sum_condExp` and `L²` contraction -/

lemma lintegral_condExp_sq_le {Ω : Type*} {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀)
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P) :
    ∫⁻ ω, ENNReal.ofReal ((P[X | m] ω) ^ 2) ∂P ≤ ∫⁻ ω, ENNReal.ofReal ((X ω) ^ 2) ∂P := by
  set Z : Ω → ℝ := P[X | m]
  have hZ : MemLp Z 2 P := hX.condExp one_le_two
  have hX_int : Integrable X P := hX.integrable one_le_two
  have hZ_int : Integrable Z P := hZ.integrable one_le_two
  have hXZ : MemLp (fun ω => X ω - Z ω) 2 P := hX.sub hZ
  have hXZ_int : Integrable (fun ω => X ω - Z ω) P := hXZ.integrable one_le_two
  have hcross_int : Integrable (fun ω => (X ω - Z ω) * Z ω) P := hXZ.integrable_mul hZ
  have horth : ∫ ω, (X ω - Z ω) * Z ω ∂P = 0 := by
    have hsm_Z : StronglyMeasurable[m] Z := stronglyMeasurable_condExp
    have hcm : P[fun ω => (X ω - Z ω) * Z ω | m] =ᵐ[P] P[fun ω => X ω - Z ω | m] * Z :=
      condExp_mul_of_stronglyMeasurable_right hsm_Z hcross_int hXZ_int
    have hzero : P[fun ω => X ω - Z ω | m] =ᵐ[P] 0 := by
      have hsub := condExp_sub hX_int hZ_int m
      have hZZ : P[Z | m] = Z := condExp_of_stronglyMeasurable hm hsm_Z hZ_int
      filter_upwards [hsub] with ω hω
      change P[X - Z | m] ω = 0
      rw [hω, Pi.sub_apply, hZZ, sub_self]
    calc ∫ ω, (X ω - Z ω) * Z ω ∂P
      _ = ∫ ω, P[fun ω => (X ω - Z ω) * Z ω | m] ω ∂P := (integral_condExp hm).symm
      _ = ∫ ω, (P[fun ω => X ω - Z ω | m] * Z) ω ∂P := integral_congr_ae hcm
      _ = ∫ ω, (0 : ℝ) ∂P := integral_congr_ae (hzero.mono fun ω hω => by simp [Pi.mul_apply, hω])
      _ = 0 := integral_zero _ _
  have hpyth : ∫ ω, X ω ^ 2 ∂P = (∫ ω, (X ω - Z ω) ^ 2 ∂P) + (∫ ω, Z ω ^ 2 ∂P) := by
    have hrew : (fun ω => X ω ^ 2) =
        fun ω => ((X ω - Z ω) ^ 2 + 2 * ((X ω - Z ω) * Z ω)) + Z ω ^ 2 := by
      ext ω; ring
    have h2c : Integrable (fun ω => 2 * ((X ω - Z ω) * Z ω)) P := hcross_int.const_mul 2
    have hsum1 : Integrable (fun ω => (X ω - Z ω) ^ 2 + 2 * ((X ω - Z ω) * Z ω)) P :=
      hXZ.integrable_sq.add h2c
    rw [hrew, integral_add hsum1 hZ.integrable_sq,
      integral_add hXZ.integrable_sq h2c, integral_const_mul, horth, mul_zero, add_zero]
  have hnn : 0 ≤ ∫ ω, (X ω - Z ω) ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  have hle : ∫ ω, Z ω ^ 2 ∂P ≤ ∫ ω, X ω ^ 2 ∂P := by linarith
  rw [← ofReal_integral_eq_lintegral_ofReal hZ.integrable_sq
        (Eventually.of_forall fun _ => sq_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal hX.integrable_sq
        (Eventually.of_forall fun _ => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hle

lemma fisherInfo_add_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N Z : Ω → ℝ) (hN : Measurable N) (hZ : Measurable Z) (hind : IndepFun N Z P) :
    fisherInfo (P.map (N + Z)) ≤ fisherInfo (P.map N) := by
  by_cases htop : fisherInfo (P.map N) = ⊤
  · rw [htop]; exact le_top
  have hlt : fisherInfo (P.map N) < ⊤ := lt_top_iff_ne_top.mpr htop
  have hex : ∃ f g : ℝ → ℝ, IsACDensity (P.map N) f g := by
    by_contra hno
    apply htop
    unfold fisherInfo
    simp only [iInf_eq_top]
    intro f g hAC
    exact absurd ⟨f, g, hAC⟩ hno
  obtain ⟨f, g, hAC⟩ := hex
  have : IsProbabilityMeasure (P.map N) := Measure.isProbabilityMeasure_map hN.aemeasurable
  have : IsProbabilityMeasure (P.map (N + Z)) :=
    Measure.isProbabilityMeasure_map (hN.add hZ).aemeasurable
  have hsm_ρN : AEStronglyMeasurable (score (P.map N)) (P.map N) := score_aestronglyMeasurable hAC
  have hsm_ρN2 : AEStronglyMeasurable (fun x => (score (P.map N) x) ^ 2) (P.map N) :=
    hsm_ρN.pow 2
  have hfi_N : fisherInfo (P.map N) =
      ∫⁻ ω, ENNReal.ofReal ((score (P.map N) (N ω)) ^ 2) ∂P := by
    rw [fisherInfo_eq_lintegral_score_sq hAC,
      lintegral_map' hsm_ρN2.aemeasurable.ennreal_ofReal hN.aemeasurable]
  set ρN : Ω → ℝ := fun ω => score (P.map N) (N ω)
  have hρN_memLp2 : MemLp ρN 2 P := by
    refine ⟨hsm_ρN.comp_measurable hN, ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat, one_div]
    refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
    have heq : ∫⁻ ω, ‖ρN ω‖ₑ ^ (2 : ℝ) ∂P = ∫⁻ ω, ENNReal.ofReal ((ρN ω) ^ 2) ∂P := by
      congr 1; ext ω
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
        Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rw [heq, ← hfi_N]
    exact htop
  have hρN_int : Integrable ρN P := hρN_memLp2.integrable one_le_two
  obtain ⟨⟨f', g', hAC'⟩, hscore_sum⟩ :=
    FisherInfoIneq.score_sum_condExp P N Z hN hZ hind ⟨f, g, hAC⟩ hρN_int
  have hsm_ρNZ : AEStronglyMeasurable (score (P.map (N + Z))) (P.map (N + Z)) :=
    score_aestronglyMeasurable hAC'
  have hsm_ρNZ2 : AEStronglyMeasurable (fun x => (score (P.map (N + Z)) x) ^ 2) (P.map (N + Z)) :=
    hsm_ρNZ.pow 2
  have hfi_NZ : fisherInfo (P.map (N + Z)) =
      ∫⁻ ω, ENNReal.ofReal ((score (P.map (N + Z)) (N ω + Z ω)) ^ 2) ∂P := by
    rw [fisherInfo_eq_lintegral_score_sq hAC',
      lintegral_map' hsm_ρNZ2.aemeasurable.ennreal_ofReal (hN.add hZ).aemeasurable]
    rfl
  rw [hfi_NZ, hfi_N]
  have hcongr : ∫⁻ ω, ENNReal.ofReal ((score (P.map (N + Z)) (N ω + Z ω)) ^ 2) ∂P =
      ∫⁻ ω, ENNReal.ofReal ((P[ρN | MeasurableSpace.comap (N + Z) inferInstance] ω) ^ 2) ∂P :=
    lintegral_congr_ae (hscore_sum.mono fun ω hω => by dsimp only at hω ⊢; rw [hω])
  rw [hcongr]
  exact lintegral_condExp_sq_le (hN.add hZ).comap_le P hρN_memLp2

/-! ### Part 3: Integration by parts and compactly supported `C¹` test functions -/

lemma ibp_of_integral_eq {f g φ φ' : ℝ → ℝ} {A B : ℝ} (hAB : A ≤ B)
    (hg : IntervalIntegrable g volume A B)
    (hfg : ∀ x ∈ Icc A B, f x - f A = ∫ t in A..x, g t)
    (hφ : ∀ x, HasDerivAt φ (φ' x) x) (hφ' : Continuous φ')
    (hA : φ A = 0) (hB : φ B = 0) :
    ∫ x in A..B, φ' x * f x = - ∫ x in A..B, φ x * g x := by
  rw [intervalIntegral.integral_of_le hAB, intervalIntegral.integral_of_le hAB]
  set μI : Measure ℝ := volume.restrict (Ioc A B)
  have hgI : Integrable g μI := (intervalIntegrable_iff_integrableOn_Ioc_of_le hAB).mp hg
  have hφ'I : Integrable φ' μI :=
    (hφ'.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hprod_int : Integrable (fun p : ℝ × ℝ => φ' p.1 * g p.2) (μI.prod μI) :=
    hφ'I.mul_prod hgI
  set T : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1}
  have hT_meas : MeasurableSet T := measurableSet_le measurable_snd measurable_fst
  have hK_int : Integrable (T.indicator (fun p : ℝ × ℝ => φ' p.1 * g p.2)) (μI.prod μI) :=
    hprod_int.indicator hT_meas
  have hswap := integral_prod_symm _ hK_int
  rw [integral_prod _ hK_int] at hswap
  have hLHS : ∀ x ∈ Ioc A B,
      (∫ t, T.indicator (fun p : ℝ × ℝ => φ' p.1 * g p.2) (x, t) ∂μI) =
      φ' x * (f x - f A) := by
    intro x hx
    have hrew : (fun t => T.indicator (fun p : ℝ × ℝ => φ' p.1 * g p.2) (x, t)) =
        (Iic x).indicator (fun t => φ' x * g t) := by
      ext t; by_cases htx : t ≤ x <;> simp [T, htx]
    rw [hrew, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
    have hinter : Iic x ∩ Ioc A B = Ioc A x := by
      ext t; simp only [mem_inter_iff, mem_Iic, mem_Ioc]; constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, le_trans h2 hx.2⟩
    rw [hinter, integral_const_mul, ← intervalIntegral.integral_of_le hx.1.le,
      ← hfg x (Ioc_subset_Icc_self hx)]
  have hRHS : ∀ t ∈ Ioc A B,
      (∫ x, T.indicator (fun p : ℝ × ℝ => φ' p.1 * g p.2) (x, t) ∂μI) =
      -(φ t * g t) := by
    intro t ht
    have hrew : (fun x => T.indicator (fun p : ℝ × ℝ => φ' p.1 * g p.2) (x, t)) =
        (Ici t).indicator (fun x => φ' x * g t) := by
      ext x; by_cases htx : t ≤ x <;> simp [T, htx]
    rw [hrew, integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
    have hinter : Ici t ∩ Ioc A B = Icc t B := by
      ext x; simp only [mem_inter_iff, mem_Ici, mem_Ioc, mem_Icc]; constructor
      · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, lt_of_lt_of_le ht.1 h1, h2⟩
    rw [hinter, integral_Icc_eq_integral_Ioc, integral_mul_const,
      ← intervalIntegral.integral_of_le ht.2,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hφ x) (hφ'.intervalIntegrable t B),
      hB]
    ring
  have hLHS_eq : ∫ x in Ioc A B, φ' x * (f x - f A) =
      ∫ x, (∫ t, T.indicator (fun p : ℝ × ℝ => φ' p.1 * g p.2) (x, t) ∂μI) ∂μI := by
    refine (setIntegral_congr_fun measurableSet_Ioc hLHS).symm
  have hRHS_eq : ∫ t in Ioc A B, -(φ t * g t) =
      ∫ t, (∫ x, T.indicator (fun p : ℝ × ℝ => φ' p.1 * g p.2) (x, t) ∂μI) ∂μI := by
    refine (setIntegral_congr_fun measurableSet_Ioc hRHS).symm
  have hmain : ∫ x in Ioc A B, φ' x * (f x - f A) = - ∫ t in Ioc A B, φ t * g t := by
    rw [← integral_neg, hLHS_eq, hswap, ← hRHS_eq]
  have hconst_zero : ∫ x in Ioc A B, φ' x * f A = 0 := by
    rw [integral_mul_const, ← intervalIntegral.integral_of_le hAB,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hφ x) (hφ'.intervalIntegrable A B),
      hA, hB, sub_self, zero_mul]
  have hsub_int : Integrable (fun x => φ' x * (f x - f A)) μI :=
    (hK_int.integral_prod_left).congr
      ((ae_restrict_mem measurableSet_Ioc).mono fun x hx => hLHS x hx)
  have hsplit : ∫ x in Ioc A B, φ' x * f x =
      (∫ x in Ioc A B, φ' x * (f x - f A)) + (∫ x in Ioc A B, φ' x * f A) := by
    rw [← integral_add hsub_int (hφ'I.mul_const (f A))]
    congr 1; ext x; ring
  rw [hsplit, hmain, hconst_zero, add_zero]

def IsTestFun (φ φ' : ℝ → ℝ) : Prop :=
  (∀ x, HasDerivAt φ (φ' x) x) ∧ Continuous φ' ∧ ∃ R : ℝ, 0 < R ∧ ∀ x, R ≤ |x| → φ x = 0

lemma isTestFun_continuous {φ φ' : ℝ → ℝ} (h : IsTestFun φ φ') : Continuous φ :=
  continuous_iff_continuousAt.mpr fun x => (h.1 x).continuousAt

lemma isTestFun_deriv_eq_zero {φ φ' : ℝ → ℝ} (h : IsTestFun φ φ') {R : ℝ}
    (hR : ∀ x, R ≤ |x| → φ x = 0) {x : ℝ} (hx : R ≤ |x|) : φ' x = 0 := by
  have hgt : ∀ y : ℝ, R < |y| → φ' y = 0 := by
    intro y hy
    have hev : φ =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
      have hopen : IsOpen {z : ℝ | R < |z|} := isOpen_lt continuous_const continuous_abs
      filter_upwards [hopen.mem_nhds hy] with z hz
      exact hR z hz.le
    have hd0 : HasDerivAt φ 0 y := (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq hev
    exact (h.1 y).unique hd0
  rcases hx.eq_or_lt with heq | hlt
  · have hseq : Tendsto (fun n : ℕ => if 0 ≤ x then x + 1 / (n + 1 : ℝ) else x - 1 / (n + 1 : ℝ))
        atTop (𝓝 x) := by
      split_ifs
      · simpa [one_div] using (tendsto_const_nhds (x := x)).add tendsto_one_div_add_atTop_nhds_zero_nat
      · simpa [one_div] using (tendsto_const_nhds (x := x)).sub tendsto_one_div_add_atTop_nhds_zero_nat
    have hval : ∀ n : ℕ, φ' (if 0 ≤ x then x + 1 / (n + 1 : ℝ) else x - 1 / (n + 1 : ℝ)) = 0 := by
      intro n
      have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      apply hgt
      split_ifs with hx0
      · rw [abs_of_nonneg (by linarith), ← abs_of_nonneg hx0, ← heq]; linarith
      · push Not at hx0
        rw [abs_of_neg (by linarith), ← abs_of_neg hx0] at *
        linarith [abs_of_neg hx0]
    have hlim : Tendsto (fun n : ℕ => φ' (if 0 ≤ x then x + 1 / (n + 1 : ℝ) else x - 1 / (n + 1 : ℝ)))
        atTop (𝓝 (φ' x)) := (h.2.1.continuousAt).tendsto.comp hseq
    simp_rw [hval] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  · exact hgt x hlt

lemma isTestFun_bounded {φ φ' : ℝ → ℝ} (h : IsTestFun φ φ') :
    (∃ C : ℝ, ∀ x, ‖φ x‖ ≤ C) ∧ (∃ C' : ℝ, ∀ x, ‖φ' x‖ ≤ C') := by
  obtain ⟨R, hRpos, hR⟩ := h.2.2
  have hcφ := isTestFun_continuous h
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn hcφ.continuousOn
  obtain ⟨C', hC'⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn h.2.1.continuousOn
  refine ⟨⟨max C 0, fun x => ?_⟩, ⟨max C' 0, fun x => ?_⟩⟩
  · by_cases hx : |x| ≤ R
    · exact le_trans (hC x (abs_le.mp hx)) (le_max_left _ _)
    · rw [hR x (le_of_not_ge hx), norm_zero]; exact le_max_right _ _
  · by_cases hx : |x| ≤ R
    · exact le_trans (hC' x (abs_le.mp hx)) (le_max_left _ _)
    · rw [isTestFun_deriv_eq_zero h hR (le_of_not_ge hx), norm_zero]; exact le_max_right _ _

lemma amgm_ibp_bound {μ : Measure ℝ} [IsProbabilityMeasure μ] {f g : ℝ → ℝ}
    (hAC : IsACDensity μ f g) {L : ℝ} (hL0 : 0 ≤ L)
    (hfi : ∫⁻ x, ENNReal.ofReal (g x ^ 2 / f x) ∂volume ≤ ENNReal.ofReal L)
    {φ φ' : ℝ → ℝ} (hφ : IsTestFun φ φ') {t : ℝ} (ht : 0 < t) :
    |∫ x, φ' x ∂μ| ≤ (t / 2) * (∫ x, φ x ^ 2 ∂μ) + (1 / (2 * t)) * L := by
  obtain ⟨R, hRpos, hR⟩ := hφ.2.2
  have hcf : Continuous f := isACDensity_continuous hAC
  have hφ'0 : ∀ x, R ≤ |x| → φ' x = 0 := fun x hx => isTestFun_deriv_eq_zero hφ hR hx
  have hf_int : Integrable f volume := by
    refine ⟨hcf.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : ∫⁻ x, ‖f x‖ₑ ∂volume = ∫⁻ x, ENNReal.ofReal (f x) ∂volume := by
      congr 1; ext x; rw [Real.enorm_eq_ofReal (hAC.1 x)]
    rw [heq, ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hAC.2.1]
    exact measure_lt_top μ Set.univ
  have hμ_φ' : ∫ x, φ' x ∂μ = ∫ x in (-R)..R, φ' x * f x := by
    rw [hAC.2.1, integral_withDensity_eq_integral_toReal_smul hcf.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have heq1 : (fun x => (ENNReal.ofReal (f x)).toReal • φ' x) = fun x => φ' x * f x := by
      ext x; rw [ENNReal.toReal_ofReal (hAC.1 x), smul_eq_mul, mul_comm]
    rw [heq1, intervalIntegral.integral_of_le (by linarith : -R ≤ R),
      ← integral_indicator measurableSet_Ioc]
    congr 1; ext x
    by_cases hx : x ∈ Ioc (-R) R
    · simp [hx]
    · simp only [indicator_of_notMem hx]
      have hge : R ≤ |x| := by
        simp only [mem_Ioc, not_and_or, not_lt, not_le] at hx
        rcases hx with h1 | h2
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; exact h2.le
      rw [hφ'0 x hge, zero_mul]
  have hμ_φ2 : ∫ x, φ x ^ 2 ∂μ = ∫ x, φ x ^ 2 * f x ∂volume := by
    rw [hAC.2.1, integral_withDensity_eq_integral_toReal_smul hcf.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    congr 1; ext x
    rw [ENNReal.toReal_ofReal (hAC.1 x), smul_eq_mul, mul_comm]
  have hibp : ∫ x in (-R)..R, φ' x * f x = - ∫ x in (-R)..R, φ x * g x :=
    ibp_of_integral_eq (by linarith) (hAC.2.2.1 (-R) R) (fun x _ => hAC.2.2.2 (-R) x)
      hφ.1 hφ.2.1 (hR (-R) (by rw [abs_neg, abs_of_pos hRpos]))
      (hR R (by rw [abs_of_pos hRpos]))
  have hφ2f_int : Integrable (fun x => φ x ^ 2 * f x) volume := by
    obtain ⟨⟨C, hC⟩, _⟩ := isTestFun_bounded hφ
    refine (hf_int.norm.const_mul (C ^ 2)).mono'
      (((isTestFun_continuous hφ).pow 2).mul hcf).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (hAC.1 x)]
    have h1 : φ x ^ 2 ≤ C ^ 2 := by
      have hCx := hC x
      rw [Real.norm_eq_abs] at hCx
      have hC0 : 0 ≤ C := le_trans (abs_nonneg _) hCx
      nlinarith [sq_abs (φ x), abs_nonneg (φ x)]
    have h2 : ‖f x‖ = f x := Real.norm_of_nonneg (hAC.1 x)
    rw [h2]
    exact mul_le_mul_of_nonneg_right h1 (hAC.1 x)
  have hgf_int : Integrable (fun x => g x ^ 2 / f x) volume := by
    have hsm : AEStronglyMeasurable (fun x => g x ^ 2 / f x) volume := by
      have hmul : AEStronglyMeasurable (fun x => g x ^ 2 * (f x)⁻¹) volume :=
        ((isACDensity_locallyIntegrable hAC).aestronglyMeasurable.pow 2).mul
          hcf.measurable.inv.aestronglyMeasurable
      simpa [div_eq_mul_inv] using hmul
    refine ⟨hsm, ?_⟩
    rw [HasFiniteIntegral]
    have heq : ∫⁻ x, ‖g x ^ 2 / f x‖ₑ ∂volume = ∫⁻ x, ENNReal.ofReal (g x ^ 2 / f x) ∂volume := by
      congr 1; ext x
      rw [Real.enorm_eq_ofReal (div_nonneg (sq_nonneg _) (hAC.1 x))]
    rw [heq]
    exact lt_of_le_of_lt hfi ENNReal.ofReal_lt_top
  have hgf_le_L : ∫ x, g x ^ 2 / f x ∂volume ≤ L := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hgf_int
      (Eventually.of_forall fun x => div_nonneg (sq_nonneg _) (hAC.1 x))
    rw [← h1] at hfi
    exact (ENNReal.ofReal_le_ofReal_iff hL0).mp hfi
  have hφg_int_Ioc : IntegrableOn (fun x => φ x * g x) (Ioc (-R) R) volume := by
    obtain ⟨⟨C, hC⟩, _⟩ := isTestFun_bounded hφ
    have hgI : IntegrableOn g (Ioc (-R) R) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp (hAC.2.2.1 (-R) R)
    refine (hgI.norm.const_mul (max C 0)).mono'
      ((isTestFun_continuous hφ).aestronglyMeasurable.mul hgI.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (le_trans (hC x) (le_max_left _ _)) (norm_nonneg _)
  have hpw : ∀ᵐ x ∂volume, |φ x * g x| ≤
      (t / 2) * (φ x ^ 2 * f x) + (1 / (2 * t)) * (g x ^ 2 / f x) := by
    filter_upwards [isACDensity_ae_zero_on_zero hAC] with x hx
    rcases (hAC.1 x).eq_or_lt with hfx0 | hfx_pos
    · have hgx0 : g x = 0 := hx hfx0.symm
      simp [← hfx0, hgx0]
    · have hsq : 0 ≤ (t * |φ x| * f x - |g x|) ^ 2 := sq_nonneg _
      have hden : 0 < 2 * t * f x := by positivity
      have h1 : |φ x * g x| = |φ x| * |g x| := abs_mul _ _
      rw [h1]
      have hkey : 2 * t * f x * (|φ x| * |g x|) ≤
          2 * t * f x * ((t / 2) * (φ x ^ 2 * f x) + (1 / (2 * t)) * (g x ^ 2 / f x)) := by
        have hfx_ne : f x ≠ 0 := hfx_pos.ne'
        have ht_ne : t ≠ 0 := ht.ne'
        have hrew : 2 * t * f x * ((t / 2) * (φ x ^ 2 * f x) + (1 / (2 * t)) * (g x ^ 2 / f x)) =
            t ^ 2 * φ x ^ 2 * f x ^ 2 + g x ^ 2 := by
          field_simp
        rw [hrew, ← sq_abs (φ x), ← sq_abs (g x)]
        nlinarith [hsq]
      exact le_of_mul_le_mul_left hkey hden
  have hRHS_int : Integrable (fun x => (t / 2) * (φ x ^ 2 * f x) + (1 / (2 * t)) * (g x ^ 2 / f x))
      volume := (hφ2f_int.const_mul _).add (hgf_int.const_mul _)
  calc |∫ x, φ' x ∂μ|
    _ = |∫ x in (-R)..R, φ x * g x| := by rw [hμ_φ', hibp, abs_neg]
    _ = |∫ x in Ioc (-R) R, φ x * g x| := by rw [intervalIntegral.integral_of_le (by linarith)]
    _ ≤ ∫ x in Ioc (-R) R, |φ x * g x| := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x => φ x * g x)
    _ ≤ ∫ x in Ioc (-R) R, ((t / 2) * (φ x ^ 2 * f x) + (1 / (2 * t)) * (g x ^ 2 / f x)) :=
        integral_mono_ae hφg_int_Ioc.abs hRHS_int.integrableOn
          (ae_restrict_of_ae hpw)
    _ ≤ ∫ x, ((t / 2) * (φ x ^ 2 * f x) + (1 / (2 * t)) * (g x ^ 2 / f x)) :=
        setIntegral_le_integral hRHS_int (Eventually.of_forall fun x =>
          add_nonneg (mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (hAC.1 x)))
            (mul_nonneg (by positivity) (div_nonneg (sq_nonneg _) (hAC.1 x))))
    _ = (t / 2) * (∫ x, φ x ^ 2 * f x) + (1 / (2 * t)) * (∫ x, g x ^ 2 / f x) := by
        rw [integral_add (hφ2f_int.const_mul _) (hgf_int.const_mul _),
          integral_const_mul, integral_const_mul]
    _ ≤ (t / 2) * (∫ x, φ x ^ 2 ∂μ) + (1 / (2 * t)) * L := by
        rw [hμ_φ2]
        gcongr

lemma le_sqrt_mul_sqrt_of_forall_pos {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : ∀ t > 0, a ≤ (t / 2) * b + (1 / (2 * t)) * c) :
    a ≤ Real.sqrt c * Real.sqrt b := by
  rcases hb.eq_or_lt with rfl | hb_pos
  · rw [Real.sqrt_zero, mul_zero]
    by_contra hlt
    push Not at hlt
    have h1 := h ((c + 1) / a) (by positivity)
    have ha_ne : a ≠ 0 := hlt.ne'
    have hsimp : (1 / (2 * ((c + 1) / a))) * c = a * c / (2 * (c + 1)) := by field_simp
    simp only [mul_zero, zero_add] at h1
    rw [hsimp] at h1
    have h2 : a * c / (2 * (c + 1)) < a := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (c + 1))]
      nlinarith
    linarith
  · rcases hc.eq_or_lt with rfl | hc_pos
    · rw [Real.sqrt_zero, zero_mul]
      by_contra hlt
      push Not at hlt
      have h1 := h (a / b) (by positivity)
      simp only [mul_zero, add_zero] at h1
      have hb_ne : b ≠ 0 := hb_pos.ne'
      have hsimp : (a / b / 2) * b = a / 2 := by field_simp
      rw [hsimp] at h1
      linarith
    · have ht : 0 < Real.sqrt (c / b) := Real.sqrt_pos.mpr (div_pos hc_pos hb_pos)
      have h1 := h (Real.sqrt (c / b)) ht
      have heq : (Real.sqrt (c / b) / 2) * b + (1 / (2 * Real.sqrt (c / b))) * c =
          Real.sqrt c * Real.sqrt b := by
        rw [Real.sqrt_div hc_pos.le]
        have hsb : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb_pos).ne'
        have hsc : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc_pos).ne'
        have hsb2 : Real.sqrt b * Real.sqrt b = b := Real.mul_self_sqrt hb_pos.le
        have hsc2 : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc_pos.le
        field_simp
        nlinarith [hsb2, hsc2]
      linarith

/-! ### Part 4: Riesz representation for the distributional derivative on `L²(μ)` -/

lemma exists_weak_score {μ : Measure ℝ} [IsProbabilityMeasure μ] {L : ℝ} (hL0 : 0 ≤ L)
    (hbound : ∀ φ φ', IsTestFun φ φ' →
      |∫ x, φ' x ∂μ| ≤ Real.sqrt L * Real.sqrt (∫ x, φ x ^ 2 ∂μ)) :
    ∃ ρ : ℝ → ℝ, Measurable ρ ∧ MemLp ρ 2 μ ∧ (∫ x, ρ x ^ 2 ∂μ ≤ L) ∧
      (∀ φ φ', IsTestFun φ φ' → ∫ x, φ' x ∂μ = - ∫ x, φ x * ρ x ∂μ) := by
  have hmemLp_test : ∀ {φ φ' : ℝ → ℝ}, IsTestFun φ φ' → MemLp φ 2 μ := by
    intro φ φ' hφ
    obtain ⟨⟨C, hC⟩, _⟩ := isTestFun_bounded hφ
    exact MemLp.of_bound (isTestFun_continuous hφ).aestronglyMeasurable C (Eventually.of_forall hC)
  have hnorm_lp : ∀ (u : Lp ℝ 2 μ), ‖u‖ = Real.sqrt (∫ x, (u x) ^ 2 ∂μ) := by
    intro u
    have hsq : ‖u‖ ^ 2 = ∫ x, (u x) ^ 2 ∂μ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      congr 1; ext x; simp [sq]
    rw [← hsq, Real.sqrt_sq (norm_nonneg u)]
  have hTest_zero : IsTestFun (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) :=
    ⟨fun x => hasDerivAt_const x (0 : ℝ), continuous_const, 1, one_pos, fun _ _ => rfl⟩
  have hTest_add : ∀ {φ₁ φ₁' φ₂ φ₂'}, IsTestFun φ₁ φ₁' → IsTestFun φ₂ φ₂' →
      IsTestFun (fun x => φ₁ x + φ₂ x) (fun x => φ₁' x + φ₂' x) := by
    intro φ₁ φ₁' φ₂ φ₂' h1 h2
    obtain ⟨R₁, hR₁p, hR₁⟩ := h1.2.2
    obtain ⟨R₂, hR₂p, hR₂⟩ := h2.2.2
    refine ⟨fun x => (h1.1 x).add (h2.1 x), h1.2.1.add h2.2.1, max R₁ R₂,
      lt_of_lt_of_le hR₁p (le_max_left _ _), fun x hx => ?_⟩
    dsimp only
    rw [hR₁ x (le_trans (le_max_left _ _) hx), hR₂ x (le_trans (le_max_right _ _) hx), add_zero]
  have hTest_smul : ∀ (c : ℝ) {φ φ'}, IsTestFun φ φ' →
      IsTestFun (fun x => c * φ x) (fun x => c * φ' x) := by
    intro c φ φ' h
    obtain ⟨R, hRp, hR⟩ := h.2.2
    refine ⟨fun x => (h.1 x).const_mul c, continuous_const.mul h.2.1, R, hRp, fun x hx => ?_⟩
    dsimp only
    rw [hR x hx, mul_zero]
  have hint_deriv_eq : ∀ {φ₁ φ₁' φ₂ φ₂'}, IsTestFun φ₁ φ₁' → IsTestFun φ₂ φ₂' →
      φ₁ =ᵐ[μ] φ₂ → ∫ x, φ₁' x ∂μ = ∫ x, φ₂' x ∂μ := by
    intro φ₁ φ₁' φ₂ φ₂' h1 h2 hae
    have hsub : IsTestFun (fun x => φ₁ x + (-1) * φ₂ x) (fun x => φ₁' x + (-1) * φ₂' x) :=
      hTest_add h1 (hTest_smul (-1) h2)
    have h0 := hbound _ _ hsub
    have hsq0 : ∫ x, (φ₁ x + (-1) * φ₂ x) ^ 2 ∂μ = 0 := by
      have hae0 : (fun x => (φ₁ x + (-1) * φ₂ x) ^ 2) =ᵐ[μ] fun _ => (0 : ℝ) :=
        hae.mono fun x hx => by simp [hx]
      rw [integral_congr_ae hae0, integral_zero]
    rw [hsq0, Real.sqrt_zero, mul_zero] at h0
    have hdiff0 : ∫ x, (φ₁' x + (-1) * φ₂' x) ∂μ = 0 := abs_nonpos_iff.mp h0
    have hi1 : Integrable φ₁' μ := by
      obtain ⟨_, ⟨C', hC'⟩⟩ := isTestFun_bounded h1
      exact Integrable.of_bound h1.2.1.aestronglyMeasurable C' (Eventually.of_forall hC')
    have hi2 : Integrable φ₂' μ := by
      obtain ⟨_, ⟨C', hC'⟩⟩ := isTestFun_bounded h2
      exact Integrable.of_bound h2.2.1.aestronglyMeasurable C' (Eventually.of_forall hC')
    rw [integral_add hi1 (hi2.const_mul (-1)), integral_const_mul] at hdiff0
    linarith
  let V : Submodule ℝ (Lp ℝ 2 μ) :=
    { carrier := {u : Lp ℝ 2 μ | ∃ φ φ', IsTestFun φ φ' ∧ (u : ℝ → ℝ) =ᵐ[μ] φ}
      zero_mem' := ⟨_, _, hTest_zero, Lp.coeFn_zero ℝ 2 μ⟩
      add_mem' := by
        rintro u v ⟨φ₁, φ₁', h1, hu⟩ ⟨φ₂, φ₂', h2, hv⟩
        refine ⟨_, _, hTest_add h1 h2, ?_⟩
        filter_upwards [Lp.coeFn_add u v, hu, hv] with x hx hux hvx
        change ((u + v : Lp ℝ 2 μ) : ℝ → ℝ) x = φ₁ x + φ₂ x
        rw [hx, Pi.add_apply, hux, hvx]
      smul_mem' := by
        rintro c u ⟨φ, φ', h, hu⟩
        refine ⟨_, _, hTest_smul c h, ?_⟩
        filter_upwards [Lp.coeFn_smul c u, hu] with x hx hux
        change ((c • u : Lp ℝ 2 μ) : ℝ → ℝ) x = c * φ x
        rw [hx, Pi.smul_apply, smul_eq_mul, hux] }
  let Λ_fun : V → ℝ := fun u =>
    - ∫ x, (u.2.choose_spec.choose) x ∂μ
  have hΛ_val : ∀ (u : V) {φ φ' : ℝ → ℝ}, IsTestFun φ φ' → ((u : Lp ℝ 2 μ) : ℝ → ℝ) =ᵐ[μ] φ →
      Λ_fun u = - ∫ x, φ' x ∂μ := by
    intro u φ φ' hφ hu
    dsimp only [Λ_fun]
    congr 1
    exact hint_deriv_eq u.2.choose_spec.choose_spec.1 hφ
      (u.2.choose_spec.choose_spec.2.symm.trans hu)
  let Λ_lin : V →ₗ[ℝ] ℝ :=
    { toFun := Λ_fun
      map_add' := by
        intro u v
        obtain ⟨φ₁, φ₁', h1, hu⟩ := u.2
        obtain ⟨φ₂, φ₂', h2, hv⟩ := v.2
        have huv : (((u + v : V) : Lp ℝ 2 μ) : ℝ → ℝ) =ᵐ[μ] fun x => φ₁ x + φ₂ x := by
          have hcoe : ((u + v : V) : Lp ℝ 2 μ) = (u : Lp ℝ 2 μ) + (v : Lp ℝ 2 μ) := rfl
          rw [hcoe]
          filter_upwards [Lp.coeFn_add (u : Lp ℝ 2 μ) (v : Lp ℝ 2 μ), hu, hv] with x hx hux hvx
          rw [hx, Pi.add_apply, hux, hvx]
        rw [hΛ_val (u + v) (hTest_add h1 h2) huv, hΛ_val u h1 hu, hΛ_val v h2 hv]
        have hi1 : Integrable φ₁' μ := by
          obtain ⟨_, ⟨C', hC'⟩⟩ := isTestFun_bounded h1
          exact Integrable.of_bound h1.2.1.aestronglyMeasurable C' (Eventually.of_forall hC')
        have hi2 : Integrable φ₂' μ := by
          obtain ⟨_, ⟨C', hC'⟩⟩ := isTestFun_bounded h2
          exact Integrable.of_bound h2.2.1.aestronglyMeasurable C' (Eventually.of_forall hC')
        rw [integral_add hi1 hi2]; ring
      map_smul' := by
        intro c u
        obtain ⟨φ, φ', h, hu⟩ := u.2
        have hcu : (((c • u : V) : Lp ℝ 2 μ) : ℝ → ℝ) =ᵐ[μ] fun x => c * φ x := by
          filter_upwards [Lp.coeFn_smul c (u : Lp ℝ 2 μ), hu] with x hx hux
          simp [hx, hux]
        rw [hΛ_val (c • u) (hTest_smul c h) hcu, hΛ_val u h hu, RingHom.id_apply, smul_eq_mul,
          integral_const_mul]
        ring }
  have hΛ_bound : ∀ u : V, ‖Λ_lin u‖ ≤ Real.sqrt L * ‖u‖ := by
    intro u
    obtain ⟨φ, φ', hφ, hu⟩ := u.2
    change |Λ_fun u| ≤ Real.sqrt L * ‖(u : Lp ℝ 2 μ)‖
    rw [hΛ_val u hφ hu, abs_neg, hnorm_lp (u : Lp ℝ 2 μ)]
    have hsq : ∫ x, ((u : Lp ℝ 2 μ) x) ^ 2 ∂μ = ∫ x, φ x ^ 2 ∂μ :=
      integral_congr_ae (hu.mono fun x hx => by dsimp only; rw [hx])
    rw [hsq]
    exact hbound φ φ' hφ
  let Λ : V →L[ℝ] ℝ := Λ_lin.mkContinuous (Real.sqrt L) hΛ_bound
  have hΛ_norm : ‖Λ‖ ≤ Real.sqrt L :=
    LinearMap.mkContinuous_norm_le Λ_lin (Real.sqrt_nonneg L) hΛ_bound
  obtain ⟨Λ_ext, hΛ_ext_eq, hΛ_ext_norm⟩ := exists_extension_norm_eq V Λ
  set ρ_lp : Lp ℝ 2 μ := (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).symm Λ_ext
  set ρ : ℝ → ℝ := (Lp.aestronglyMeasurable ρ_lp).mk ρ_lp
  have hρ_meas : Measurable ρ := (Lp.aestronglyMeasurable ρ_lp).stronglyMeasurable_mk.measurable
  have hρ_ae : (ρ_lp : ℝ → ℝ) =ᵐ[μ] ρ := (Lp.aestronglyMeasurable ρ_lp).ae_eq_mk
  refine ⟨ρ, hρ_meas, (Lp.memLp ρ_lp).ae_eq hρ_ae, ?_, ?_⟩
  · have hnorm_ρ : ‖ρ_lp‖ ≤ Real.sqrt L := by
      have heq : ‖ρ_lp‖ = ‖Λ_ext‖ := LinearIsometryEquiv.norm_map _ _
      rw [heq, hΛ_ext_norm]
      exact hΛ_norm
    have hsq : ∫ x, (ρ x) ^ 2 ∂μ = ‖ρ_lp‖ ^ 2 := by
      calc ∫ x, (ρ x) ^ 2 ∂μ
        _ = ∫ x, (ρ_lp x) ^ 2 ∂μ :=
            integral_congr_ae (hρ_ae.symm.mono fun x hx => by dsimp only; rw [hx])
        _ = inner ℝ ρ_lp ρ_lp := by
            rw [L2.inner_def]; congr 1; ext x; simp [sq]
        _ = ‖ρ_lp‖ ^ 2 := real_inner_self_eq_norm_sq ρ_lp
    rw [hsq]
    calc ‖ρ_lp‖ ^ 2
      _ ≤ (Real.sqrt L) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_ρ 2
      _ = L := Real.sq_sqrt hL0
  · intro φ φ' hφ
    have hφ_mem : MemLp φ 2 μ := hmemLp_test hφ
    let u_lp : Lp ℝ 2 μ := hφ_mem.toLp φ
    have hu_ae : (u_lp : ℝ → ℝ) =ᵐ[μ] φ := hφ_mem.coeFn_toLp
    let u : V := ⟨u_lp, φ, φ', hφ, hu_ae⟩
    have hinner : inner ℝ ρ_lp u_lp = Λ_ext u_lp := by
      change (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)) ρ_lp u_lp = Λ_ext u_lp
      simp [ρ_lp]
    have hinner_int : inner ℝ ρ_lp u_lp = ∫ x, φ x * ρ x ∂μ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hu_ae, hρ_ae] with x hxu hxρ
      simp [hxu, hxρ]
    have hval : Λ_ext u_lp = - ∫ x, φ' x ∂μ := by
      rw [hΛ_ext_eq u]
      exact hΛ_val u hφ hu_ae
    linarith

/-! ### Part 5: du Bois-Reymond lemma and construction of `IsACDensity` -/

lemma tent_integral : ∫ x : ℝ, max (0 : ℝ) (1 - |x|) = 1 := by
  have hsupp : ∀ x : ℝ, x ∉ Ioc (-1) 1 → max (0 : ℝ) (1 - |x|) = 0 := by
    intro x hx
    simp only [mem_Ioc, not_and_or, not_lt, not_le] at hx
    rcases hx with h1 | h2
    · rw [abs_of_nonpos (by linarith)]; exact max_eq_left (by linarith)
    · rw [abs_of_pos (by linarith)]; exact max_eq_left (by linarith)
  have heq : (Ioc (-1 : ℝ) 1).indicator (fun x => max (0 : ℝ) (1 - |x|)) =
      fun x => max (0 : ℝ) (1 - |x|) := by
    ext x; by_cases hx : x ∈ Ioc (-1 : ℝ) 1
    · simp [hx]
    · simp [hx, hsupp x hx]
  rw [← heq, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hcont : Continuous (fun x : ℝ => max (0 : ℝ) (1 - |x|)) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-1) 0) (hcont.intervalIntegrable 0 1)]
  have h1 : ∫ x in (-1 : ℝ)..0, max (0 : ℝ) (1 - |x|) = ∫ x in (-1 : ℝ)..0, (1 + x) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hx
    rw [abs_of_nonpos hx.2, max_eq_right (by linarith [hx.1])]; ring
  have h2 : ∫ x in (0 : ℝ)..1, max (0 : ℝ) (1 - |x|) = ∫ x in (0 : ℝ)..1, (1 - x) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    rw [abs_of_nonneg hx.1, max_eq_right (by linarith [hx.2])]
  rw [h1, h2]
  have hd1 : ∀ x ∈ uIcc (-1 : ℝ) 0, HasDerivAt (fun t : ℝ => t + t ^ 2 / 2) (1 + x) x := by
    intro x _
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
      have h := (hasDerivAt_pow 2 x).div_const 2
      have hval : ((2 : ℕ) : ℝ) * x ^ (2 - 1) / 2 = x := by norm_num
      rwa [hval] at h
    exact (hasDerivAt_id x).add h2
  have hd2 : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => t - t ^ 2 / 2) (1 - x) x := by
    intro x _
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
      have h := (hasDerivAt_pow 2 x).div_const 2
      have hval : ((2 : ℕ) : ℝ) * x ^ (2 - 1) / 2 = x := by norm_num
      rwa [hval] at h
    exact (hasDerivAt_id x).sub h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd1
        ((by fun_prop : Continuous fun x : ℝ => 1 + x).intervalIntegrable (-1) 0),
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd2
        ((by fun_prop : Continuous fun x : ℝ => 1 - x).intervalIntegrable 0 1)]
  norm_num

lemma ae_eq_const_of_ortho_testFun_deriv {h : ℝ → ℝ} (hloc : LocallyIntegrable h volume)
    (hortho : ∀ φ φ', IsTestFun φ φ' → ∫ x, φ' x * h x = 0) :
    ∃ c : ℝ, h =ᵐ[volume] fun _ => c := by
  set η : ℝ → ℝ := fun x => max (0 : ℝ) (1 - |x|)
  have hη_cont : Continuous η := by fun_prop
  have hη_supp : ∀ x, 1 ≤ |x| → η x = 0 := fun x hx => max_eq_left (by linarith)
  have hη_int1 : ∫ x, η x = 1 := tent_integral
  set c : ℝ := ∫ x, η x * h x
  have hψ_ortho : ∀ ψ : ℝ → ℝ, Continuous ψ → (∃ R > 0, ∀ x, R ≤ |x| → ψ x = 0) →
      ∫ x, ψ x * (h x - c) = 0 := by
    intro ψ hψ_cont ⟨R₀, hR₀p, hR₀⟩
    set R : ℝ := max R₀ 1
    have hRp : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hψ_R : ∀ x, R ≤ |x| → ψ x = 0 := fun x hx => hR₀ x (le_trans (le_max_left _ _) hx)
    have hη_R : ∀ x, R ≤ |x| → η x = 0 := fun x hx => hη_supp x (le_trans (le_max_right _ _) hx)
    set Iψ : ℝ := ∫ x, ψ x
    set θ : ℝ → ℝ := fun x => ψ x - Iψ * η x
    have hθ_cont : Continuous θ := hψ_cont.sub (continuous_const.mul hη_cont)
    have hθ_R : ∀ x, R ≤ |x| → θ x = 0 := by
      intro x hx; simp [θ, hψ_R x hx, hη_R x hx]
    have hψ_int : Integrable ψ volume := by
      have hcc : HasCompactSupport ψ := HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc (a := -R) (b := R)) fun x hx =>
          abs_le.mp (le_of_not_ge fun hge => hx (hψ_R x hge))
      exact hψ_cont.integrable_of_hasCompactSupport hcc
    have hη_int : Integrable η volume := by
      have hcc : HasCompactSupport η := HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc (a := -R) (b := R)) fun x hx =>
          abs_le.mp (le_of_not_ge fun hge => hx (hη_R x hge))
      exact hη_cont.integrable_of_hasCompactSupport hcc
    have hθ_zero : ∫ x in (-R)..R, θ x = 0 := by
      have h_eq : ∫ x in (-R)..R, θ x = ∫ x, θ x := by
        rw [intervalIntegral.integral_of_le (by linarith), ← integral_indicator measurableSet_Ioc]
        congr 1; ext x
        by_cases hx : x ∈ Ioc (-R) R
        · simp [hx]
        · simp only [indicator_of_notMem hx]
          have hge : R ≤ |x| := by
            simp only [mem_Ioc, not_and_or, not_lt, not_le] at hx
            rcases hx with h1 | h2
            · rw [abs_of_nonpos (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; exact h2.le
          exact (hθ_R x hge).symm
      rw [h_eq]
      show ∫ x, (ψ x - Iψ * η x) = 0
      rw [integral_sub hψ_int (hη_int.const_mul Iψ), integral_const_mul, hη_int1, mul_one, sub_self]
    set φ : ℝ → ℝ := fun x => ∫ t in (-R)..x, θ t
    have hφ_test : IsTestFun φ θ := by
      refine ⟨fun x => intervalIntegral.integral_hasDerivAt_right
        (hθ_cont.intervalIntegrable (-R) x)
        (hθ_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hθ_cont.continuousAt,
        hθ_cont, R, hRp, fun x hx => ?_⟩
      rcases le_or_gt x (-R) with hle | hgt
      · dsimp only [φ]
        rw [intervalIntegral.integral_symm, neg_eq_zero,
          intervalIntegral.integral_of_le hle]
        refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => hθ_R t ?_
        rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2]
      · have hgeR : R ≤ x := by
          rcases le_total 0 x with hx0 | hx0
          · rwa [abs_of_nonneg hx0] at hx
          · rw [abs_of_nonpos hx0] at hx; linarith
        dsimp only [φ]
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hθ_cont.intervalIntegrable (-R) R) (hθ_cont.intervalIntegrable R x),
          hθ_zero, zero_add, intervalIntegral.integral_of_le hgeR]
        refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => hθ_R t ?_
        rw [abs_of_pos (by linarith [ht.1])]; linarith [ht.1]
    have h0 := hortho φ θ hφ_test
    have hmul_int : ∀ {g : ℝ → ℝ}, Continuous g → (∀ x, R ≤ |x| → g x = 0) →
        Integrable (fun x => g x * h x) volume := by
      intro g hg hgR
      obtain ⟨M, hM⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn hg.continuousOn
      have hhI : IntegrableOn h (Icc (-R) R) volume := hloc.integrableOn_isCompact isCompact_Icc
      have hind_eq : (fun x => g x * h x) = (Icc (-R) R).indicator (fun x => g x * h x) := by
        ext x; by_cases hx : x ∈ Icc (-R) R
        · simp [hx]
        · rw [indicator_of_notMem hx, hgR x (le_of_not_ge fun hle => hx (abs_le.mp hle)), zero_mul]
      rw [hind_eq]
      refine IntegrableOn.integrable_indicator ?_ measurableSet_Icc
      refine (hhI.norm.const_mul (max M 0)).mono'
        (hg.aestronglyMeasurable.mul hhI.aestronglyMeasurable)
        ((ae_restrict_mem measurableSet_Icc).mono fun x hx => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (le_trans (hM x hx) (le_max_left _ _)) (norm_nonneg _)
    have hψh_int : Integrable (fun x => ψ x * h x) volume := hmul_int hψ_cont hψ_R
    have hηh_int : Integrable (fun x => η x * h x) volume := hmul_int hη_cont hη_R
    have hθh_eq : (fun x => θ x * h x) = fun x => ψ x * h x - Iψ * (η x * h x) := by
      ext x; simp [θ]; ring
    rw [hθh_eq, integral_sub hψh_int (hηh_int.const_mul Iψ), integral_const_mul] at h0
    have hrew : (fun x => ψ x * (h x - c)) = fun x => ψ x * h x - c * ψ x := by
      ext x; ring
    rw [hrew, integral_sub hψh_int (hψ_int.const_mul c), integral_const_mul]
    linarith
  -- Deduce ∫_{Ioc a b} (h x - c) = 0 for all a ≤ b via piecewise linear trapezoids
  have hIoc_zero : ∀ a b : ℝ, a ≤ b → ∫ x in Ioc a b, (h x - c) = 0 := by
    intro a b hab
    let ψ : ℕ → ℝ → ℝ := fun n x =>
      max 0 (min 1 (min (((n : ℝ) + 1) * (x - a) + 1) (((n : ℝ) + 1) * (b - x) + 1)))
    have hψ_cont : ∀ n, Continuous (ψ n) := fun n => by dsimp only [ψ]; fun_prop
    have hψ_bounds : ∀ n x, 0 ≤ ψ n x ∧ ψ n x ≤ 1 := fun n x =>
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hψ_supp : ∀ n x, max (|a| + 1) (|b| + 1) ≤ |x| → ψ n x = 0 := by
      intro n x hx
      have ha1 : |a| + 1 ≤ |x| := le_trans (le_max_left _ _) hx
      have hb1 : |b| + 1 ≤ |x| := le_trans (le_max_right _ _) hx
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      dsimp only [ψ]
      apply max_eq_left
      rcases le_total 0 x with hx0 | hx0
      · rw [abs_of_nonneg hx0] at hb1
        have hbx : b - x ≤ -1 := by linarith [le_abs_self b]
        refine le_trans (min_le_right _ _) (le_trans (min_le_right _ _) ?_)
        nlinarith
      · rw [abs_of_nonpos hx0] at ha1
        have hxa : x - a ≤ -1 := by linarith [neg_le_abs a]
        refine le_trans (min_le_right _ _) (le_trans (min_le_left _ _) ?_)
        nlinarith
    have hψ_zero : ∀ n, ∫ x, ψ n x * (h x - c) = 0 := fun n =>
      hψ_ortho (ψ n) (hψ_cont n) ⟨max (|a| + 1) (|b| + 1), by positivity, hψ_supp n⟩
    set R : ℝ := max (|a| + 1) (|b| + 1)
    have hdom_int : Integrable (fun x => (Icc (-R) R).indicator (fun t => |h t - c|) x) volume := by
      have h1 : IntegrableOn (fun t => h t - c) (Icc (-R) R) volume :=
        (hloc.integrableOn_isCompact isCompact_Icc).sub (integrableOn_const (hs := measure_Icc_lt_top.ne))
      exact IntegrableOn.integrable_indicator h1.abs measurableSet_Icc
    have htend : Tendsto (fun n : ℕ => ∫ x, ψ n x * (h x - c)) atTop
        (𝓝 (∫ x, (Ioc a b).indicator (fun t => h t - c) x)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun x => (Icc (-R) R).indicator (fun t => |h t - c|) x)
        (fun n => ((hψ_cont n).aestronglyMeasurable.mul
          (hloc.aestronglyMeasurable.sub aestronglyMeasurable_const)))
        hdom_int
        (fun n => Eventually.of_forall fun x => ?_)
        ?_
      · by_cases hx : |x| ≤ R
        · have hxI : x ∈ Icc (-R) R := abs_le.mp hx
          rw [indicator_of_mem hxI, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (hψ_bounds n x).1]
          exact mul_le_of_le_one_left (abs_nonneg _) (hψ_bounds n x).2
        · rw [hψ_supp n x (le_of_not_ge hx), zero_mul, norm_zero]
          exact indicator_nonneg (fun _ _ => abs_nonneg _) x
      · have hae_ne : ∀ᵐ x ∂volume, x ≠ a ∧ x ≠ b := by
          have h1 : ∀ᵐ x ∂volume, x ≠ a := by
            rw [ae_iff]; simp
          have h2 : ∀ᵐ x ∂volume, x ≠ b := by
            rw [ae_iff]; simp
          exact h1.and h2
        filter_upwards [hae_ne] with x ⟨hxa, hxb⟩
        by_cases hx : x ∈ Ioc a b
        · rw [indicator_of_mem hx]
          refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
          have h1 : 1 ≤ ((n : ℝ) + 1) * (x - a) + 1 := by
            have : 0 ≤ ((n : ℝ) + 1) * (x - a) := mul_nonneg (by positivity) (sub_nonneg.mpr hx.1.le)
            linarith
          have h2 : 1 ≤ ((n : ℝ) + 1) * (b - x) + 1 := by
            have : 0 ≤ ((n : ℝ) + 1) * (b - x) := mul_nonneg (by positivity) (sub_nonneg.mpr hx.2)
            linarith
          have hψ1 : ψ n x = 1 := by
            dsimp only [ψ]
            rw [min_eq_left (le_min h1 h2), max_eq_right zero_le_one]
          dsimp only
          rw [hψ1, one_mul]
        · rw [indicator_of_notMem hx]
          have hout : x < a ∨ b < x := by
            simp only [mem_Ioc, not_and_or, not_lt, not_le] at hx
            rcases hx with h1 | h2
            · exact Or.inl (lt_of_le_of_ne h1 hxa)
            · exact Or.inr h2
          refine tendsto_const_nhds.congr' ?_
          rcases hout with hlt | hgt
          · obtain ⟨N, hN⟩ := exists_nat_gt (1 / (a - x))
            filter_upwards [eventually_ge_atTop N] with n hn
            have hax : 0 < a - x := sub_pos.mpr hlt
            have hle0 : ((n : ℝ) + 1) * (x - a) + 1 ≤ 0 := by
              have h1 : 1 / (a - x) < (n : ℝ) + 1 := by
                have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; linarith
              have h2 : 1 < ((n : ℝ) + 1) * (a - x) := (div_lt_iff₀ hax).mp h1
              linarith
            have hψ0 : ψ n x = 0 := by
              dsimp only [ψ]
              exact max_eq_left (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) hle0))
            rw [hψ0, zero_mul]
          · obtain ⟨N, hN⟩ := exists_nat_gt (1 / (x - b))
            filter_upwards [eventually_ge_atTop N] with n hn
            have hxbp : 0 < x - b := sub_pos.mpr hgt
            have hle0 : ((n : ℝ) + 1) * (b - x) + 1 ≤ 0 := by
              have h1 : 1 / (x - b) < (n : ℝ) + 1 := by
                have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; linarith
              have h2 : 1 < ((n : ℝ) + 1) * (x - b) := (div_lt_iff₀ hxbp).mp h1
              linarith
            have hψ0 : ψ n x = 0 := by
              dsimp only [ψ]
              exact max_eq_left (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) hle0))
            rw [hψ0, zero_mul]
    simp_rw [hψ_zero] at htend
    rw [integral_indicator measurableSet_Ioc] at htend
    exact tendsto_nhds_unique htend tendsto_const_nhds
  -- By Lebesgue differentiation, h x - c = 0 a.e.
  refine ⟨c, ?_⟩
  have hloc' : LocallyIntegrable (fun x => h x - c) volume :=
    hloc.sub (locallyIntegrable_const c)
  filter_upwards [(vitaliFamily (volume : Measure ℝ) 1).ae_tendsto_average hloc'] with x hx
  have hright := hx.comp (Real.tendsto_Icc_vitaliFamily_right x)
  have hzero_ev : (fun y => ⨍ t in Icc x y, (h t - c)) =ᶠ[𝓝[>] x] fun _ => (0 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with y (hy : x < y)
    rw [setAverage_eq, MeasureTheory.integral_Icc_eq_integral_Ioc, hIoc_zero x y hy.le, smul_zero]
  have hlim0 : Tendsto (fun y => ⨍ t in Icc x y, (h t - c)) (𝓝[>] x) (𝓝 0) :=
    tendsto_const_nhds.congr' hzero_ev.symm
  have hdiff0 : h x - c = 0 := tendsto_nhds_unique hright hlim0
  linarith

lemma lower_semicontinuity_of_seq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (N W : Ω → ℝ) (hN : Measurable N) (hW : Measurable W)
    (hpdf : HasPDF N P) {L : ℝ} (hL0 : 0 ≤ L)
    (s : ℕ → ℝ) (hs_lim : Tendsto s atTop (𝓝 0))
    (hfi_le : ∀ n, fisherInfo (P.map (fun ω => N ω + Real.sqrt (s n) * W ω)) ≤ ENNReal.ofReal L) :
    fisherInfo (P.map N) ≤ ENNReal.ofReal L := by
  set μ : Measure ℝ := P.map N
  have : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hN.aemeasurable
  -- Step 1: Establish distributional bound |∫ φ' dμ| ≤ √L * √(∫ φ^2 dμ)
  have hbound : ∀ φ φ', IsTestFun φ φ' →
      |∫ x, φ' x ∂μ| ≤ Real.sqrt L * Real.sqrt (∫ x, φ x ^ 2 ∂μ) := by
    intro φ φ' hφ
    refine le_sqrt_mul_sqrt_of_forall_pos (integral_nonneg fun _ => sq_nonneg _) hL0 fun t ht => ?_
    -- For each n, obtain an AC density (f_n, g_n) for μ_n and apply amgm_ibp_bound
    have hstep : ∀ n : ℕ,
        |∫ x, φ' x ∂(P.map (fun ω => N ω + Real.sqrt (s n) * W ω))| ≤
        (t / 2) * (∫ x, φ x ^ 2 ∂(P.map (fun ω => N ω + Real.sqrt (s n) * W ω))) +
        (1 / (2 * t)) * L := by
      intro n
      set Xn : Ω → ℝ := fun ω => N ω + Real.sqrt (s n) * W ω
      have hXn : Measurable Xn := hN.add (measurable_const.mul hW)
      have : IsProbabilityMeasure (P.map Xn) := Measure.isProbabilityMeasure_map hXn.aemeasurable
      have hlt_n : fisherInfo (P.map Xn) < ⊤ :=
        lt_of_le_of_lt (hfi_le n) ENNReal.ofReal_lt_top
      have hex_n : ∃ f g : ℝ → ℝ, IsACDensity (P.map Xn) f g := by
        by_contra hno
        have htop : fisherInfo (P.map Xn) = ⊤ := by
          unfold fisherInfo; simp only [iInf_eq_top]
          intro f g hAC; exact absurd ⟨f, g, hAC⟩ hno
        exact hlt_n.ne htop
      obtain ⟨fn, gn, hACn⟩ := hex_n
      have hfi_n : ∫⁻ x, ENNReal.ofReal (gn x ^ 2 / fn x) ∂volume ≤ ENNReal.ofReal L := by
        rw [← fisherInfo_eq_lintegral hACn]; exact hfi_le n
      exact amgm_ibp_bound hACn hL0 hfi_n hφ ht
    -- Pass to the limit n → ∞ via DCT
    obtain ⟨⟨C, hC⟩, ⟨C', hC'⟩⟩ := isTestFun_bounded hφ
    have hcφ := isTestFun_continuous hφ
    have hsqrt_lim : Tendsto (fun n => Real.sqrt (s n)) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hs_lim
    have hlim_φ' : Tendsto (fun n => ∫ x, φ' x ∂(P.map (fun ω => N ω + Real.sqrt (s n) * W ω)))
        atTop (𝓝 (∫ x, φ' x ∂μ)) := by
      have hmap_eq : ∀ n, ∫ x, φ' x ∂(P.map (fun ω => N ω + Real.sqrt (s n) * W ω)) =
          ∫ ω, φ' (N ω + Real.sqrt (s n) * W ω) ∂P := fun n =>
        integral_map (hN.add (measurable_const.mul hW)).aemeasurable hφ.2.1.aestronglyMeasurable
      have hmap_N : ∫ x, φ' x ∂μ = ∫ ω, φ' (N ω) ∂P :=
        integral_map hN.aemeasurable hφ.2.1.aestronglyMeasurable
      simp_rw [hmap_eq, hmap_N]
      refine tendsto_integral_of_dominated_convergence (fun _ => max C' 0)
        (fun n => (hφ.2.1.measurable.comp (hN.add (measurable_const.mul hW))).aestronglyMeasurable)
        (integrable_const _)
        (fun n => Eventually.of_forall fun ω => le_trans (hC' _) (le_max_left _ _))
        (Eventually.of_forall fun ω => ?_)
      have harg : Tendsto (fun n => N ω + Real.sqrt (s n) * W ω) atTop (𝓝 (N ω)) := by
        simpa using tendsto_const_nhds.add (hsqrt_lim.mul tendsto_const_nhds)
      exact (hφ.2.1.continuousAt).tendsto.comp harg
    have hlim_φ2 : Tendsto (fun n => ∫ x, φ x ^ 2 ∂(P.map (fun ω => N ω + Real.sqrt (s n) * W ω)))
        atTop (𝓝 (∫ x, φ x ^ 2 ∂μ)) := by
      have hc2 : Continuous (fun x => φ x ^ 2) := hcφ.pow 2
      have hmap_eq : ∀ n, ∫ x, φ x ^ 2 ∂(P.map (fun ω => N ω + Real.sqrt (s n) * W ω)) =
          ∫ ω, φ (N ω + Real.sqrt (s n) * W ω) ^ 2 ∂P := fun n =>
        integral_map (hN.add (measurable_const.mul hW)).aemeasurable hc2.aestronglyMeasurable
      have hmap_N : ∫ x, φ x ^ 2 ∂μ = ∫ ω, φ (N ω) ^ 2 ∂P :=
        integral_map hN.aemeasurable hc2.aestronglyMeasurable
      simp_rw [hmap_eq, hmap_N]
      refine tendsto_integral_of_dominated_convergence (fun _ => (max C 0) ^ 2)
        (fun n => (hc2.measurable.comp (hN.add (measurable_const.mul hW))).aestronglyMeasurable)
        (integrable_const _)
        (fun n => Eventually.of_forall fun ω => ?_)
        (Eventually.of_forall fun ω => ?_)
      · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have h1 : |φ (N ω + Real.sqrt (s n) * W ω)| ≤ max C 0 :=
          le_trans (by simpa [Real.norm_eq_abs] using hC _) (le_max_left _ _)
        nlinarith [sq_abs (φ (N ω + Real.sqrt (s n) * W ω)), abs_nonneg (φ (N ω + Real.sqrt (s n) * W ω)), le_max_right C 0]
      · have harg : Tendsto (fun n => N ω + Real.sqrt (s n) * W ω) atTop (𝓝 (N ω)) := by
          simpa using tendsto_const_nhds.add (hsqrt_lim.mul tendsto_const_nhds)
        exact (hc2.continuousAt).tendsto.comp harg
    exact le_of_tendsto_of_tendsto' (continuous_abs.tendsto _ |>.comp hlim_φ')
      ((tendsto_const_nhds.mul hlim_φ2).add tendsto_const_nhds) hstep
  -- Step 2: Riesz representation gives weak score ρ ∈ L²(μ)
  obtain ⟨ρ, hρ_meas, hρ_memLp2, hρ_sq_le, hρ_ibp⟩ := exists_weak_score hL0 hbound
  -- Step 3: Extract density f₀ from HasPDF N P
  have hp_meas : Measurable (pdf N P volume) := measurable_pdf N P volume
  have hp_eq : μ = volume.withDensity (pdf N P volume) := map_eq_withDensity_pdf N P volume
  set p := pdf N P volume
  have hp_lt_top : ∀ᵐ x ∂volume, p x < ⊤ := by
    have hfin : ∫⁻ x, p x ∂volume ≠ ⊤ := by
      rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hp_eq]
      exact measure_ne_top μ Set.univ
    exact ae_lt_top hp_meas hfin
  set f₀ : ℝ → ℝ := fun x => (p x).toReal
  have hf₀_nonneg : ∀ x, 0 ≤ f₀ x := fun _ => ENNReal.toReal_nonneg
  have hf₀_meas : Measurable f₀ := hp_meas.ennreal_toReal
  have hf₀_eq_wd : μ = volume.withDensity (fun x => ENNReal.ofReal (f₀ x)) := by
    rw [hp_eq]
    refine withDensity_congr_ae ?_
    filter_upwards [hp_lt_top] with x hx
    exact (ENNReal.ofReal_toReal hx.ne).symm
  have hf₀_int : Integrable f₀ volume := by
    refine ⟨hf₀_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : ∫⁻ x, ‖f₀ x‖ₑ ∂volume = ∫⁻ x, ENNReal.ofReal (f₀ x) ∂volume := by
      congr 1; ext x; rw [Real.enorm_eq_ofReal (hf₀_nonneg x)]
    rw [heq, ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hf₀_eq_wd]
    exact measure_lt_top μ Set.univ
  -- Step 4: Define g = ρ * f₀ ∈ L¹(volume) and f(x) = ∫_{-∞}^x g(t) dt
  set g : ℝ → ℝ := fun x => ρ x * f₀ x
  have hg_int : Integrable g volume := by
    have hρ_int : Integrable ρ μ := hρ_memLp2.integrable one_le_two
    rw [hf₀_eq_wd] at hρ_int
    have h1 := (integrable_withDensity_iff hf₀_meas.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hρ_int
    refine h1.congr (Eventually.of_forall fun x => ?_)
    simp [g, ENNReal.toReal_ofReal (hf₀_nonneg x)]
  set f : ℝ → ℝ := fun x => ∫ t in Iic x, g t
  have hf_sub : ∀ x y : ℝ, f y - f x = ∫ t in x..y, g t := by
    intro x y
    have hle : ∀ a b : ℝ, a ≤ b → f b - f a = ∫ t in a..b, g t := by
      intro a b hab
      rw [intervalIntegral.integral_of_le hab]
      dsimp only [f]
      have hunion : Iic b = Iic a ∪ Ioc a b := (Iic_union_Ioc_eq_Iic hab).symm
      have hdisj : Disjoint (Iic a) (Ioc a b) := Iic_disjoint_Ioc le_rfl
      rw [hunion, setIntegral_union hdisj measurableSet_Ioc hg_int.integrableOn hg_int.integrableOn]
      ring
    rcases le_total x y with hxy | hyx
    · exact hle x y hxy
    · rw [intervalIntegral.integral_symm, ← hle y x hyx]; ring
  have hf_cont : Continuous f := by
    have h1 : f = fun x => f 0 + ∫ t in (0 : ℝ)..x, g t := by
      ext x; have := hf_sub 0 x; linarith
    rw [h1]
    exact continuous_const.add (intervalIntegral.continuous_primitive (fun a b => hg_int.intervalIntegrable) 0)
  -- Step 5: Show ∫ φ' * (f - f₀) = 0 for all test functions
  have hortho : ∀ φ φ', IsTestFun φ φ' → ∫ x, φ' x * (f x - f₀ x) = 0 := by
    intro φ φ' hφ
    obtain ⟨R, hRpos, hR⟩ := hφ.2.2
    have hφ'0 : ∀ x, R ≤ |x| → φ' x = 0 := fun x hx => isTestFun_deriv_eq_zero hφ hR hx
    have hibp_f : ∫ x, φ' x * f x = - ∫ x, φ x * g x := by
      have h1 : ∫ x, φ' x * f x = ∫ x in (-R)..R, φ' x * f x := by
        rw [intervalIntegral.integral_of_le (by linarith), ← integral_indicator measurableSet_Ioc]
        congr 1; ext x
        by_cases hx : x ∈ Ioc (-R) R
        · simp [hx]
        · simp only [indicator_of_notMem hx]
          have hge : R ≤ |x| := by
            simp only [mem_Ioc, not_and_or, not_lt, not_le] at hx
            rcases hx with h1 | h2
            · rw [abs_of_nonpos (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; exact h2.le
          rw [hφ'0 x hge, zero_mul]
      have h2 : ∫ x, φ x * g x = ∫ x in (-R)..R, φ x * g x := by
        rw [intervalIntegral.integral_of_le (by linarith), ← integral_indicator measurableSet_Ioc]
        congr 1; ext x
        by_cases hx : x ∈ Ioc (-R) R
        · simp [hx]
        · simp only [indicator_of_notMem hx]
          have hge : R ≤ |x| := by
            simp only [mem_Ioc, not_and_or, not_lt, not_le] at hx
            rcases hx with h1 | h2
            · rw [abs_of_nonpos (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; exact h2.le
          rw [hR x hge, zero_mul]
      rw [h1, h2]
      exact ibp_of_integral_eq (by linarith) hg_int.intervalIntegrable
        (fun x _ => hf_sub (-R) x) hφ.1 hφ.2.1
        (hR (-R) (by rw [abs_neg, abs_of_pos hRpos])) (hR R (by rw [abs_of_pos hRpos]))
    have hμ_φ' : ∫ x, φ' x ∂μ = ∫ x, φ' x * f₀ x := by
      rw [hf₀_eq_wd, integral_withDensity_eq_integral_toReal_smul hf₀_meas.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      congr 1; ext x; rw [ENNReal.toReal_ofReal (hf₀_nonneg x), smul_eq_mul, mul_comm]
    have hμ_φρ : ∫ x, φ x * ρ x ∂μ = ∫ x, φ x * g x := by
      rw [hf₀_eq_wd, integral_withDensity_eq_integral_toReal_smul hf₀_meas.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      congr 1; ext x; rw [ENNReal.toReal_ofReal (hf₀_nonneg x), smul_eq_mul]; simp [g]; ring
    have hφ'f_int : Integrable (fun x => φ' x * f x) volume := by
      have hcc : HasCompactSupport φ' := HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc (a := -R) (b := R)) fun x hx =>
          abs_le.mp (le_of_not_ge fun hge => hx (hφ'0 x hge))
      exact (hφ.2.1.mul hf_cont).integrable_of_hasCompactSupport (hcc.mul_right)
    have hφ'f₀_int : Integrable (fun x => φ' x * f₀ x) volume := by
      obtain ⟨_, ⟨C', hC'⟩⟩ := isTestFun_bounded hφ
      refine (hf₀_int.norm.const_mul (max C' 0)).mono'
        (hφ.2.1.aestronglyMeasurable.mul hf₀_meas.aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (le_trans (hC' x) (le_max_left _ _)) (norm_nonneg _)
    have hrew : (fun x => φ' x * (f x - f₀ x)) = fun x => φ' x * f x - φ' x * f₀ x := by
      ext x; ring
    rw [hrew, integral_sub hφ'f_int hφ'f₀_int, hibp_f, ← hμ_φρ, ← hμ_φ', hρ_ibp φ φ' hφ]
    ring
  -- Step 6: du Bois-Reymond gives f - f₀ =ᵐ c, and decay at -∞ gives c = 0
  obtain ⟨c, hc_ae⟩ := ae_eq_const_of_ortho_testFun_deriv
    (hf_cont.locallyIntegrable.sub hf₀_int.locallyIntegrable) hortho
  have hc_zero : c = 0 := by
    have havg_f : Tendsto (fun n : ℕ => ∫ x in Ioc (-(n : ℝ) - 1) (-(n : ℝ)), f x) atTop (𝓝 0) := by
      -- Bound |∫_{-(n+1)}^{-n} f| ≤ ∫_{-∞}^{-n} |g| → 0
      have hbound_f : ∀ n : ℕ, |∫ x in Ioc (-(n : ℝ) - 1) (-(n : ℝ)), f x| ≤
          ∫ t in Iic (-(n : ℝ)), ‖g t‖ := by
        intro n
        have hfx : ∀ x ∈ Ioc (-(n : ℝ) - 1) (-(n : ℝ)), ‖f x‖ ≤ ∫ t in Iic (-(n : ℝ)), ‖g t‖ := by
          intro x hx
          dsimp only [f]
          calc ‖∫ t in Iic x, g t‖
            _ ≤ ∫ t in Iic x, ‖g t‖ := norm_integral_le_integral_norm g
            _ ≤ ∫ t in Iic (-(n : ℝ)), ‖g t‖ :=
                setIntegral_mono_set hg_int.norm.integrableOn
                  (Eventually.of_forall fun _ => norm_nonneg _)
                  (Eventually.of_forall fun t ht => le_trans ht hx.2)
        calc |∫ x in Ioc (-(n : ℝ) - 1) (-(n : ℝ)), f x|
          _ = ‖∫ x in Ioc (-(n : ℝ) - 1) (-(n : ℝ)), f x‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ x in Ioc (-(n : ℝ) - 1) (-(n : ℝ)), ‖f x‖ := norm_integral_le_integral_norm f
          _ ≤ ∫ _ in Ioc (-(n : ℝ) - 1) (-(n : ℝ)), (∫ t in Iic (-(n : ℝ)), ‖g t‖) :=
              setIntegral_mono_on (hf_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).norm
                (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc hfx
          _ = ∫ t in Iic (-(n : ℝ)), ‖g t‖ := by
              rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith)]
              ring
      have hnorm_lim : Tendsto (fun n : ℕ => ∫ t in Iic (-(n : ℝ)), ‖g t‖) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ => ∫ t, (Iic (-(n : ℝ))).indicator (fun s => ‖g s‖) t)
            atTop (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
          refine tendsto_integral_of_dominated_convergence (fun t => ‖g t‖)
            (fun n => hg_int.norm.aestronglyMeasurable.indicator measurableSet_Iic)
            hg_int.norm
            (fun n => Eventually.of_forall fun t => by
              rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun _ _ => norm_nonneg _) t)]
              exact indicator_le_self' (fun _ _ => norm_nonneg _) t)
            (Eventually.of_forall fun t => ?_)
          obtain ⟨N, hN⟩ := exists_nat_gt (-t)
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop N] with n hn
          have hlt : -(n : ℝ) < t := by
            have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; linarith
          have hnot : t ∉ Iic (-(n : ℝ)) := not_le.mpr hlt
          rw [indicator_of_notMem hnot]
        simp_rw [integral_indicator measurableSet_Iic, integral_zero] at h1
        exact h1
      exact squeeze_zero_norm (fun n => by simpa [Real.norm_eq_abs] using hbound_f n) hnorm_lim
    have havg_f₀ : Tendsto (fun n : ℕ => ∫ x in Ioc (-(n : ℝ) - 1) (-(n : ℝ)), f₀ x) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => ∫ x, (Ioc (-(n : ℝ) - 1) (-(n : ℝ))).indicator f₀ x)
          atTop (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
        refine tendsto_integral_of_dominated_convergence (fun x => ‖f₀ x‖)
          (fun n => hf₀_int.aestronglyMeasurable.indicator measurableSet_Ioc)
          hf₀_int.norm
          (fun n => Eventually.of_forall fun x => norm_indicator_le_norm_self f₀ x)
          (Eventually.of_forall fun x => ?_)
        obtain ⟨N, hN⟩ := exists_nat_gt (-x)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop N] with n hn
        have hlt : -(n : ℝ) < x := by
          have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; linarith
        rw [indicator_of_notMem (fun h => not_lt_of_ge h.2 hlt)]
      simp_rw [integral_indicator measurableSet_Ioc, integral_zero] at h1
      exact h1
    have havg_c : ∀ n : ℕ, ∫ x in Ioc (-(n : ℝ) - 1) (-(n : ℝ)), (f x - f₀ x) = c := by
      intro n
      have hc_ae' : ∀ᵐ x ∂volume, x ∈ Ioc (-(n : ℝ) - 1) (-(n : ℝ)) → f x - f₀ x = c :=
        hc_ae.mono fun x hx _ => hx
      rw [setIntegral_congr_ae measurableSet_Ioc hc_ae',
        setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith)]
      ring
    have hsub_lim : Tendsto (fun n : ℕ => ∫ x in Ioc (-(n : ℝ) - 1) (-(n : ℝ)), (f x - f₀ x))
        atTop (𝓝 0) := by
      have heq : ∀ n : ℕ, ∫ x in Ioc (-(n : ℝ) - 1) (-(n : ℝ)), (f x - f₀ x) =
          (∫ x in Ioc (-(n : ℝ) - 1) (-(n : ℝ)), f x) -
          (∫ x in Ioc (-(n : ℝ) - 1) (-(n : ℝ)), f₀ x) := fun n =>
        integral_sub (hf_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self) hf₀_int.integrableOn
      simp_rw [heq]
      simpa using havg_f.sub havg_f₀
    simp_rw [havg_c] at hsub_lim
    exact tendsto_nhds_unique tendsto_const_nhds hsub_lim
  have hf_ae_f₀ : f =ᵐ[volume] f₀ := by
    filter_upwards [hc_ae] with x hx
    change f x - f₀ x = c at hx
    linarith [hc_zero]
  -- Step 7: Verify IsACDensity μ f g and bound fisherInfo μ ≤ ofReal L
  have hf_nonneg : ∀ x, 0 ≤ f x := by
    intro x
    by_contra hlt
    push Not at hlt
    have hopen : IsOpen {y : ℝ | f y < 0} := isOpen_lt hf_cont continuous_const
    have hpos : 0 < volume {y : ℝ | f y < 0} := hopen.measure_pos volume ⟨x, hlt⟩
    have hzero : volume {y : ℝ | f y < 0} = 0 := by
      refine measure_mono_null (fun y hy => ?_) (ae_iff.mp hf_ae_f₀)
      simp only [mem_ofPred_eq] at hy ⊢
      intro heq
      linarith [hf₀_nonneg y]
    exact hpos.ne' hzero
  have hAC : IsACDensity μ f g := by
    refine ⟨hf_nonneg, ?_, fun x y => hg_int.intervalIntegrable, hf_sub⟩
    rw [hf₀_eq_wd]
    exact withDensity_congr_ae (hf_ae_f₀.mono fun x hx => congrArg ENNReal.ofReal hx.symm)
  calc fisherInfo μ
    _ = ∫⁻ x, ENNReal.ofReal (g x ^ 2 / f x) ∂volume := fisherInfo_eq_lintegral hAC
    _ = ∫⁻ x, ENNReal.ofReal (f₀ x) * ENNReal.ofReal (ρ x ^ 2) ∂volume := by
        refine lintegral_congr_ae (hf_ae_f₀.mono fun x hx => ?_)
        dsimp only
        rw [← ENNReal.ofReal_mul (hf₀_nonneg x)]
        congr 1
        dsimp only [g]
        rw [hx]
        by_cases hfx : f₀ x = 0
        · simp [hfx]
        · field_simp
    _ = ∫⁻ x, ENNReal.ofReal (ρ x ^ 2) ∂μ := by
        rw [hf₀_eq_wd,
          lintegral_withDensity_eq_lintegral_mul₀ hf₀_meas.ennreal_ofReal.aemeasurable
            ((hρ_meas.pow_const 2).ennreal_ofReal.aemeasurable)]
        rfl
    _ = ENNReal.ofReal (∫ x, ρ x ^ 2 ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal hρ_memLp2.integrable_sq
          (Eventually.of_forall fun _ => sq_nonneg _)).symm
    _ ≤ ENNReal.ofReal L := ENNReal.ofReal_le_ofReal hρ_sq_le

end FisherInfoIneqM6

open FisherInfoIneqM6

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N W : Ω → ℝ) (hN : Measurable N) (hW : Measurable W) (hind : IndepFun N W P)
    (hWlaw : P.map W = gaussianReal 0 1) (hpdf : HasPDF N P) :
    Tendsto (fun s : ℝ => fisherInfo (P.map (fun ω => N ω + Real.sqrt s * W ω)))
      (𝓝[>] 0) (𝓝 (fisherInfo (P.map N))) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    by_contra hnot
    have hfreq : ∃ᶠ s in 𝓝[>] (0 : ℝ),
        fisherInfo (P.map (fun ω => N ω + Real.sqrt s * W ω)) ≤ a := by
      rw [Filter.Frequently]
      intro hev
      apply hnot
      exact hev.mono fun s hs => lt_of_not_ge hs
    have hex_s : ∀ n : ℕ, ∃ s : ℝ, s ∈ Ioo (0 : ℝ) (1 / (n + 1 : ℝ)) ∧
        fisherInfo (P.map (fun ω => N ω + Real.sqrt s * W ω)) ≤ a := by
      intro n
      have hmem : Ioo (0 : ℝ) (1 / (n + 1 : ℝ)) ∈ 𝓝[>] (0 : ℝ) :=
        Ioo_mem_nhdsGT (by positivity)
      obtain ⟨s, hs_le, hs_mem⟩ := (hfreq.and_eventually hmem).exists
      exact ⟨s, hs_mem, hs_le⟩
    choose s hs_mem hs_le using hex_s
    have ha_ne_top : a ≠ ⊤ := (lt_of_lt_of_le ha le_top).ne
    set L : ℝ := a.toReal
    have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
    have ha_eq : a = ENNReal.ofReal L := (ENNReal.ofReal_toReal ha_ne_top).symm
    have hs_lim : Tendsto s atTop (𝓝 0) :=
      squeeze_zero (fun n => (hs_mem n).1.le) (fun n => (hs_mem n).2.le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    have hle := lower_semicontinuity_of_seq P N W hN hW hpdf hL0 s
      hs_lim (fun n => ha_eq ▸ hs_le n)
    rw [← ha_eq] at hle
    exact not_lt_of_ge hle ha
  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    have hind_s : IndepFun N (fun ω => Real.sqrt s * W ω) P :=
      hind.comp measurable_id (measurable_const_mul _)
    have hle := fisherInfo_add_le P N (fun ω => Real.sqrt s * W ω) hN
      (measurable_const.mul hW) hind_s
    exact lt_of_le_of_lt hle hb

-- Prove2me | solution 1 for CutwidthCircuitLB.appendix_A_sheppard
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T01:14:48.938826+00:00
-- url     : https://prove2.me/submissions/ffb41e02-ab71-4b6b-ab4b-d15168e6ad1d

import Mathlib
import Definitions.hex_06.hex_5c.Def_CutwidthCircuitLB_Separates
open MeasureTheory ProbabilityTheory

namespace CutwidthCircuitLB.Dev48

/-- standard normal -/
noncomputable abbrev N : Measure ℝ := gaussianReal 0 1

lemma charFunDual_N (l : StrongDual ℝ ℝ) :
    charFunDual N l = Complex.exp (-(l 1 : ℂ) ^ 2 / 2) := by
  have h : l = (l 1) • (ContinuousLinearMap.id ℝ ℝ) := by
    ext; simp
  have := charFun_map_eq_charFunDual_smul (μ := N) (ContinuousLinearMap.id ℝ ℝ) (l 1)
  rw [← h] at this
  rw [← this]
  have hid : N.map (ContinuousLinearMap.id ℝ ℝ) = N := by
    rw [show (⇑(ContinuousLinearMap.id ℝ ℝ)) = id from rfl, Measure.map_id]
  rw [hid, charFun_gaussianReal]
  congr 1
  push_cast
  ring

lemma law_pair (d : ℕ) (u v : EuclideanSpace ℝ (Fin d)) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (c s : ℝ) (hc : c = inner ℝ u v) (hcs : c ^ 2 + s ^ 2 = 1) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).map
        (fun ω => (inner ℝ u ω, inner ℝ v ω)) =
      (N.prod N).map (fun p : ℝ × ℝ => (p.1, c * p.1 + s * p.2)) := by
  set T : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ × ℝ := (innerSL ℝ u).prod (innerSL ℝ v) with hT
  set M : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (c • ContinuousLinearMap.fst ℝ ℝ ℝ + s • ContinuousLinearMap.snd ℝ ℝ ℝ) with hM
  have e1 : (fun ω => (inner ℝ u ω, inner ℝ v ω)) = T := by
    ext ω <;> simp [hT]
  have e2 : (fun p : ℝ × ℝ => (p.1, c * p.1 + s * p.2)) = M := by
    ext p <;> simp [hM]
  rw [e1, e2]
  have : IsFiniteMeasure ((stdGaussian (EuclideanSpace ℝ (Fin d))).map T) :=
    Measure.isFiniteMeasure_map _ _
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  rw [charFunDual_map, charFunDual_map, charFunDual_stdGaussian, charFunDual_prod,
    charFunDual_N, charFunDual_N]
  set c1 := L (1, 0) with hc1
  set c2 := L (0, 1) with hc2
  have hL : ∀ p : ℝ × ℝ, L p = p.1 * c1 + p.2 * c2 := by
    intro p
    have : p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    calc L p = L (p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ))) := by rw [← this]
      _ = _ := by rw [map_add, map_smul, map_smul]; simp [hc1, hc2]
  have hcomp : L.comp T = innerSL ℝ (c1 • u + c2 • v) := by
    ext ω
    simp [hT, hL]
    ring
  rw [hcomp, innerSL_apply_norm, ← Complex.exp_add]
  simp only [ContinuousLinearMap.comp_apply]
  congr 1
  have hn : ‖c1 • u + c2 • v‖ ^ 2 = c1 ^ 2 + 2 * c1 * c2 * c + c2 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, hu, hv, hc, real_inner_comm u v]
    simp; ring
  have hn' : ((‖c1 • u + c2 • v‖ : ℝ) : ℂ) ^ 2 = ((c1 ^ 2 + 2 * c1 * c2 * c + c2 ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast hn
  rw [hn']
  have h1 : L (M (ContinuousLinearMap.inl ℝ ℝ ℝ 1)) = c1 + c * c2 := by
    simp [hM, hL]
  have h2 : L (M (ContinuousLinearMap.inr ℝ ℝ ℝ 1)) = s * c2 := by
    simp [hM, hL]
  rw [h1, h2]
  have h3 : c1 ^ 2 + 2 * c1 * c2 * c + c2 ^ 2 = (c1 + c * c2) ^ 2 + (s * c2) ^ 2 := by
    have : c2 ^ 2 = c2 ^ 2 * (c ^ 2 + s ^ 2) := by rw [hcs]; ring
    nlinarith [this]
  rw [h3]
  push_cast
  ring

lemma pdf_polar (ρ φ : ℝ) :
    ENNReal.ofReal (gaussianPDFReal 0 1 (ρ * Real.cos φ)) *
        ENNReal.ofReal (gaussianPDFReal 0 1 (ρ * Real.sin φ)) =
      ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-ρ ^ 2 / 2)) := by
  rw [← ENNReal.ofReal_mul (by unfold gaussianPDFReal; positivity)]
  congr 1
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  have h2 : (0 : ℝ) < 2 * Real.pi := by positivity
  have : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ = (2 * Real.pi)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt h2.le]
  calc _ = ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) *
        (Real.exp (-(ρ * Real.cos φ) ^ 2 / 2) * Real.exp (-(ρ * Real.sin φ) ^ 2 / 2)) := by ring
    _ = _ := by
      rw [this, ← Real.exp_add]
      congr 2
      have := Real.sin_sq_add_cos_sq φ
      nlinarith [this]

lemma N_prod_polar (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) :
    (N.prod N) S = ∫⁻ ρ in Set.Ioi 0, ∫⁻ φ in Set.Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal ρ * (ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-ρ ^ 2 / 2)) *
        S.indicator 1 (ρ * Real.cos φ, ρ * Real.sin φ)) := by
  have hv : (1 : NNReal) ≠ 0 := one_ne_zero
  have h1 : N.prod N = (volume : Measure (ℝ × ℝ)).withDensity
      (fun z => gaussianPDF 0 1 z.1 * gaussianPDF 0 1 z.2) := by
    unfold N
    rw [gaussianReal_of_var_ne_zero _ hv, prod_withDensity (measurable_gaussianPDF _ _)
      (measurable_gaussianPDF _ _), Measure.volume_eq_prod]
  rw [h1, withDensity_apply _ hS, ← lintegral_indicator hS,
    ← lintegral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod,
    setLIntegral_prod]
  · refine lintegral_congr fun ρ => ?_
    refine lintegral_congr fun φ => ?_
    simp only [polarCoord_symm_apply, smul_eq_mul]
    by_cases hm : (ρ * Real.cos φ, ρ * Real.sin φ) ∈ S
    · simp only [Set.indicator_of_mem hm, Pi.one_apply, mul_one]
      unfold gaussianPDF
      rw [pdf_polar]
    · simp [Set.indicator_of_notMem hm]
  · refine Measurable.aemeasurable ?_
    have hg : Measurable (fun z : ℝ × ℝ => gaussianPDF 0 1 z.1 * gaussianPDF 0 1 z.2) :=
      ((measurable_gaussianPDF _ _).comp measurable_fst).mul
        ((measurable_gaussianPDF _ _).comp measurable_snd)
    have hp : Measurable (fun p : ℝ × ℝ => (polarCoord.symm p : ℝ × ℝ)) := by
      have : (fun p : ℝ × ℝ => (polarCoord.symm p : ℝ × ℝ)) =
          fun p => (p.1 * Real.cos p.2, p.1 * Real.sin p.2) := by
        funext p; simp
      rw [this]; fun_prop
    simp only [smul_eq_mul]
    exact (by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1).mul
      ((hg.indicator hS).comp hp)

lemma sep_scale {ρ : ℝ} (hρ : 0 < ρ) (t a b : ℝ) :
    Separates t (ρ * a) (ρ * b) ↔ Separates (t / ρ) a b := by
  unfold Separates
  rw [← mul_min_of_nonneg _ _ hρ.le, ← mul_max_of_nonneg _ _ hρ.le, lt_div_iff₀ hρ,
    div_lt_iff₀ hρ, mul_comm ρ, mul_comm ρ]

/-- the angular set -/
def Aset (θ s : ℝ) : Set ℝ := {φ | Separates s (Real.cos φ) (Real.cos (φ - θ))}

lemma measurableSet_Aset (θ s : ℝ) : MeasurableSet (Aset θ s) := by
  unfold Aset Separates
  rw [Set.setOf_and]
  refine MeasurableSet.inter (measurableSet_lt ?_ ?_) (measurableSet_lt ?_ ?_) <;> fun_prop

lemma master (d : ℕ) (u v : EuclideanSpace ℝ (Fin d)) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (t : ℝ) :
    stdGaussian (EuclideanSpace ℝ (Fin d)) {ω | Separates t (inner ℝ u ω) (inner ℝ v ω)} =
      ∫⁻ ρ in Set.Ioi 0, ENNReal.ofReal ρ *
        (ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-ρ ^ 2 / 2)) *
          volume (Aset (Real.arccos (inner ℝ u v)) (t / ρ) ∩ Set.Ioo (-Real.pi) Real.pi)) := by
  set r : ℝ := inner ℝ u v with hr
  set θ := Real.arccos r with hθ
  have hr1 : |r| ≤ 1 := by
    have := abs_real_inner_le_norm u v
    rwa [hu, hv, mul_one] at this
  have hc : Real.cos θ = r := Real.cos_arccos (abs_le.1 hr1).1 (abs_le.1 hr1).2
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hlaw := law_pair d u v hu hv (Real.cos θ) (Real.sin θ) (by rw [hc]) hcs
  set S : Set (ℝ × ℝ) := {q | Separates t q.1 (Real.cos θ * q.1 + Real.sin θ * q.2)} with hSdef
  have hSm : MeasurableSet S := by
    rw [hSdef]
    unfold Separates
    rw [Set.setOf_and]
    refine MeasurableSet.inter (measurableSet_lt ?_ ?_) (measurableSet_lt ?_ ?_) <;> fun_prop
  have hpre : {ω : EuclideanSpace ℝ (Fin d) | Separates t (inner ℝ u ω) (inner ℝ v ω)} =
      (fun ω => ((inner ℝ u ω : ℝ), (inner ℝ v ω : ℝ))) ⁻¹' {q : ℝ × ℝ | Separates t q.1 q.2} := rfl
  have hSm' : MeasurableSet {q : ℝ × ℝ | Separates t q.1 q.2} := by
    unfold Separates
    rw [Set.setOf_and]
    refine MeasurableSet.inter (measurableSet_lt ?_ ?_) (measurableSet_lt ?_ ?_) <;> fun_prop
  rw [hpre, ← Measure.map_apply (by fun_prop) hSm', hlaw,
    Measure.map_apply (by fun_prop) hSm']
  have hpre2 : (fun p : ℝ × ℝ => (p.1, Real.cos θ * p.1 + Real.sin θ * p.2)) ⁻¹'
      {q : ℝ × ℝ | Separates t q.1 q.2} = S := rfl
  rw [hpre2, N_prod_polar S hSm]
  refine setLIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
  have hρ' : 0 < ρ := hρ
  have h1 : ∀ φ : ℝ, S.indicator (1 : ℝ × ℝ → ENNReal) (ρ * Real.cos φ, ρ * Real.sin φ) =
      (Aset θ (t / ρ)).indicator 1 φ := by
    intro φ
    have : (ρ * Real.cos φ, ρ * Real.sin φ) ∈ S ↔ φ ∈ Aset θ (t / ρ) := by
      rw [hSdef, Aset, Set.mem_setOf_eq, Set.mem_setOf_eq, ← sep_scale hρ']
      have : Real.cos θ * (ρ * Real.cos φ) + Real.sin θ * (ρ * Real.sin φ) =
          ρ * Real.cos (φ - θ) := by rw [Real.cos_sub]; ring
      rw [this]
    by_cases hm : φ ∈ Aset θ (t / ρ)
    · rw [Set.indicator_of_mem (this.2 hm), Set.indicator_of_mem hm]; rfl
    · rw [Set.indicator_of_notMem (fun h => hm (this.1 h)), Set.indicator_of_notMem hm]
  simp_rw [h1]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_indicator_one (measurableSet_Aset _ _), Measure.restrict_apply (measurableSet_Aset _ _)]

lemma rayleigh :
    ∫⁻ ρ in Set.Ioi (0 : ℝ), ENNReal.ofReal ρ *
        ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-ρ ^ 2 / 2)) =
      ENNReal.ofReal (2 * Real.pi)⁻¹ := by
  have hd : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt (fun x : ℝ => -Real.exp (-x ^ 2 / 2))
      (x * Real.exp (-x ^ 2 / 2)) x := by
    intro x _
    have h1 : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-x) x := by
      have := ((hasDerivAt_pow 2 x).neg).div_const 2
      refine this.congr_deriv ?_
      norm_num
      ring
    have := (h1.exp).neg
    refine this.congr_deriv ?_
    ring
  have hpos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ x * Real.exp (-x ^ 2 / 2) := fun x hx =>
    mul_nonneg (le_of_lt hx) (Real.exp_pos _).le
  have hlim : Filter.Tendsto (fun x : ℝ => -Real.exp (-x ^ 2 / 2)) Filter.atTop (nhds 0) := by
    have : Filter.Tendsto (fun x : ℝ => -x ^ 2 / 2) Filter.atTop Filter.atBot := by
      have h := Filter.tendsto_pow_atTop (α := ℝ) (n := 2) (by norm_num)
      have h2 := (h.const_mul_atTop_of_neg (show (-1 / 2 : ℝ) < 0 by norm_num))
      convert h2 using 2 with x
      ring
    have := (Real.tendsto_exp_atBot.comp this).neg
    simpa using this
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg' hd hpos hlim
  have hI := integrableOn_Ioi_deriv_of_nonneg' hd hpos hlim
  have h1 : ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-x ^ 2 / 2) = 1 := by
    rw [hint]; simp
  have h2 := ofReal_integral_eq_lintegral_ofReal hI
    (Filter.eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) hpos)
  rw [h1] at h2
  have hpt : ∀ ρ ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal ρ *
      ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-ρ ^ 2 / 2)) =
      ENNReal.ofReal (2 * Real.pi)⁻¹ * ENNReal.ofReal (ρ * Real.exp (-ρ ^ 2 / 2)) := by
    intro ρ hρ
    have hρ0 : 0 ≤ ρ := le_of_lt hρ
    rw [← ENNReal.ofReal_mul hρ0, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioi hpt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← h2]
  simp

lemma window (S : Set ℝ) (hS : MeasurableSet S) (hper : ∀ x, x + 2 * Real.pi ∈ S ↔ x ∈ S)
    (a : ℝ) (ha1 : -Real.pi ≤ a) (ha2 : a ≤ Real.pi) :
    volume (S ∩ Set.Ico a (a + 2 * Real.pi)) = volume (S ∩ Set.Ioo (-Real.pi) Real.pi) := by
  have e0 : (S ∩ Set.Ioo (-Real.pi) Real.pi : Set ℝ) =ᵐ[volume]
      (S ∩ Set.Ico (-Real.pi) Real.pi : Set ℝ) := by
    exact (Filter.EventuallyEq.rfl.inter Ioo_ae_eq_Ico)
  rw [measure_congr e0]
  have u1 : S ∩ Set.Ico (-Real.pi) Real.pi =
      (S ∩ Set.Ico (-Real.pi) a) ∪ (S ∩ Set.Ico a Real.pi) := by
    rw [← Set.inter_union_distrib_left, Set.Ico_union_Ico_eq_Ico ha1 ha2]
  have u2 : S ∩ Set.Ico a (a + 2 * Real.pi) =
      (S ∩ Set.Ico a Real.pi) ∪ (S ∩ Set.Ico Real.pi (a + 2 * Real.pi)) := by
    rw [← Set.inter_union_distrib_left, Set.Ico_union_Ico_eq_Ico ha2 (by linarith [Real.pi_pos])]
  have u3 : S ∩ Set.Ico Real.pi (a + 2 * Real.pi) =
      (fun x => x + (-(2 * Real.pi))) ⁻¹' (S ∩ Set.Ico (-Real.pi) a) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_preimage]
    have := hper (x + -(2 * Real.pi))
    rw [show x + -(2 * Real.pi) + 2 * Real.pi = x by ring] at this
    rw [← this]
    constructor <;> rintro ⟨h0, h1, h2⟩ <;> exact ⟨h0, by linarith, by linarith⟩
  have m1 : MeasurableSet (S ∩ Set.Ico (-Real.pi) a) := hS.inter measurableSet_Ico
  have m2 : MeasurableSet (S ∩ Set.Ico a Real.pi) := hS.inter measurableSet_Ico
  have m3 : MeasurableSet (S ∩ Set.Ico Real.pi (a + 2 * Real.pi)) := hS.inter measurableSet_Ico
  have d1 : Disjoint (S ∩ Set.Ico (-Real.pi) a) (S ∩ Set.Ico a Real.pi) :=
    (Set.Ico_disjoint_Ico_same).mono Set.inter_subset_right Set.inter_subset_right
  have d2 : Disjoint (S ∩ Set.Ico a Real.pi) (S ∩ Set.Ico Real.pi (a + 2 * Real.pi)) :=
    (Set.Ico_disjoint_Ico_same).mono Set.inter_subset_right Set.inter_subset_right
  rw [u1, u2, measure_union d1 m2, measure_union d2 m3, u3, measure_preimage_add_right, add_comm]

lemma sep_cases (s a b : ℝ) :
    Separates s a b ↔ (a < s ∧ s < b) ∨ (b < s ∧ s < a) := by
  unfold Separates
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
    constructor
    · intro h'; exact Or.inl h'
    · rintro (h' | h')
      · exact h'
      · exact absurd (h'.1.trans h'.2) (not_lt.2 h)
  · rw [min_eq_right h, max_eq_left h]
    constructor
    · intro h'; exact Or.inr h'
    · rintro (h' | h')
      · exact absurd (h'.1.trans h'.2) (not_lt.2 h)
      · exact h'

lemma periodic_Aset (θ s : ℝ) (x : ℝ) : x + 2 * Real.pi ∈ Aset θ s ↔ x ∈ Aset θ s := by
  simp only [Aset, Set.mem_setOf_eq]
  rw [show x + 2 * Real.pi - θ = (x - θ) + 2 * Real.pi by ring, Real.cos_add_two_pi,
    Real.cos_add_two_pi]

lemma Aset_empty (θ s : ℝ) (hs : ¬ (-1 ≤ s ∧ s ≤ 1)) : Aset θ s = ∅ := by
  ext φ
  simp only [Aset, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, sep_cases]
  have h1 := Real.neg_one_le_cos φ
  have h2 := Real.cos_le_one φ
  have h3 := Real.neg_one_le_cos (φ - θ)
  have h4 := Real.cos_le_one (φ - θ)
  rintro (⟨a, b⟩ | ⟨a, b⟩)
  · exact hs ⟨by linarith, by linarith⟩
  · exact hs ⟨by linarith, by linarith⟩

lemma Aset_subset (θ s : ℝ) (hθ0 : 0 ≤ θ) (hθ : θ ≤ Real.pi) (hs : -1 ≤ s ∧ s ≤ 1) 
    (φ : ℝ) (hφ : φ ∈ Aset θ s) (h1 : Real.arccos s ≤ φ) (h2 : φ < Real.arccos s + 2 * Real.pi) :
    φ ∈ Set.Icc (Real.arccos s) (Real.arccos s + θ) ∪
      Set.Icc (2 * Real.pi - Real.arccos s) (2 * Real.pi - Real.arccos s + θ) := by
  set α := Real.arccos s with hα
  have hα0 : 0 ≤ α := Real.arccos_nonneg s
  have hαπ : α ≤ Real.pi := Real.arccos_le_pi s
  have hcos : Real.cos α = s := Real.cos_arccos hs.1 hs.2
  have hpi := Real.pi_pos
  simp only [Aset, Set.mem_setOf_eq, sep_cases] at hφ
  have hmem : s ∈ Set.uIcc (Real.cos φ) (Real.cos (φ - θ)) := by
    rw [Set.mem_uIcc]
    rcases hφ with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨a.le, b.le⟩
    · exact Or.inr ⟨a.le, b.le⟩
  obtain ⟨x, hx, hxs⟩ := intermediate_value_uIcc (a := φ) (b := φ - θ)
    Real.continuous_cos.continuousOn hmem
  rw [Set.uIcc_of_ge (by linarith)] at hx
  obtain ⟨hx1, hx2⟩ := hx
  have : Real.cos x = Real.cos α := by rw [hxs, hcos]
  obtain ⟨k, hk⟩ := Real.cos_eq_cos_iff.1 this
  rcases hk with hk | hk
  · -- α = 2kπ + x
    have hk1 : k < 1 := by
      by_contra h
      push Not at h
      have : (1 : ℝ) ≤ k := by exact_mod_cast h
      nlinarith
    have hk2 : -1 < k := by
      by_contra h
      push Not at h
      have : (k : ℝ) ≤ -1 := by exact_mod_cast h
      nlinarith
    have : k = 0 := by omega
    subst this
    left
    simp at hk
    subst hk
    exact ⟨h1, by linarith⟩
  · -- α = 2kπ - x
    have hk1 : 0 ≤ k := by
      by_contra h
      push Not at h
      have : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
      nlinarith
    have hk2 : k < 2 := by
      by_contra h
      push Not at h
      have : (2 : ℝ) ≤ k := by exact_mod_cast h
      nlinarith
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl
    · left
      simp at hk
      have : x = -α := by linarith
      subst this
      exact ⟨h1, by linarith⟩
    · right
      simp at hk
      have : x = 2 * Real.pi - α := by linarith
      subst this
      exact ⟨by linarith, by linarith⟩

lemma Aset_le (θ s : ℝ) (hθ0 : 0 ≤ θ) (hθ : θ ≤ Real.pi) :
    volume (Aset θ s ∩ Set.Ioo (-Real.pi) Real.pi) ≤ ENNReal.ofReal (2 * θ) := by
  by_cases hs : -1 ≤ s ∧ s ≤ 1
  · have hα0 : 0 ≤ Real.arccos s := Real.arccos_nonneg s
    have hαπ : Real.arccos s ≤ Real.pi := Real.arccos_le_pi s
    have hpi := Real.pi_pos
    rw [← window (Aset θ s) (measurableSet_Aset _ _) (periodic_Aset θ s) (Real.arccos s)
      (by linarith) hαπ]
    calc volume (Aset θ s ∩ Set.Ico (Real.arccos s) (Real.arccos s + 2 * Real.pi))
        ≤ volume (Set.Icc (Real.arccos s) (Real.arccos s + θ) ∪
          Set.Icc (2 * Real.pi - Real.arccos s) (2 * Real.pi - Real.arccos s + θ)) := by
          refine measure_mono fun φ hφ => ?_
          exact Aset_subset θ s hθ0 hθ hs φ hφ.1 hφ.2.1 hφ.2.2
      _ ≤ volume (Set.Icc (Real.arccos s) (Real.arccos s + θ)) +
          volume (Set.Icc (2 * Real.pi - Real.arccos s) (2 * Real.pi - Real.arccos s + θ)) :=
          measure_union_le _ _
      _ = ENNReal.ofReal (2 * θ) := by
          rw [Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_add (by linarith) (by linarith)]
          congr 1; ring
  · rw [Aset_empty θ s hs]; simp

lemma Aset_zero_ge (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ : θ ≤ Real.pi) :
    ENNReal.ofReal (2 * θ) ≤ volume (Aset θ 0 ∩ Set.Ioo (-Real.pi) Real.pi) := by
  have hpi := Real.pi_pos
  rw [← window (Aset θ 0) (measurableSet_Aset _ _) (periodic_Aset θ 0) (Real.pi / 2)
      (by linarith) (by linarith)]
  have hsub : Set.Ioo (Real.pi / 2) (Real.pi / 2 + θ) ∪ Set.Ioo (3 * Real.pi / 2) (3 * Real.pi / 2 + θ)
      ⊆ Aset θ 0 ∩ Set.Ico (Real.pi / 2) (Real.pi / 2 + 2 * Real.pi) := by
    intro φ hφ
    rcases hφ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨?_, ⟨h1.le, by linarith⟩⟩
      simp only [Aset, Set.mem_setOf_eq, sep_cases]
      left
      refine ⟨Real.cos_neg_of_pi_div_two_lt_of_lt h1 (by linarith),
        Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩⟩
    · refine ⟨?_, ⟨by linarith, by linarith⟩⟩
      simp only [Aset, Set.mem_setOf_eq, sep_cases]
      right
      refine ⟨Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith), ?_⟩
      rw [← Real.cos_sub_two_pi]
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  refine le_trans ?_ (measure_mono hsub)
  have hd : Disjoint (Set.Ioo (Real.pi / 2) (Real.pi / 2 + θ))
      (Set.Ioo (3 * Real.pi / 2) (3 * Real.pi / 2 + θ)) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    linarith [hx.2, hx'.1]
  rw [measure_union hd measurableSet_Ioo, Real.volume_Ioo, Real.volume_Ioo,
    ← ENNReal.ofReal_add (by linarith) (by linarith)]
  apply le_of_eq
  congr 1; ring

lemma radial_const (c : ENNReal) (hc : c ≠ ⊤) :
    ∫⁻ ρ in Set.Ioi (0 : ℝ), (ENNReal.ofReal ρ *
        ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-ρ ^ 2 / 2))) * c =
      ENNReal.ofReal (2 * Real.pi)⁻¹ * c := by
  rw [lintegral_mul_const' _ _ hc, rayleigh]

lemma radial_le (f : ℝ → ENNReal) (c : ENNReal) (hc : c ≠ ⊤)
    (h : ∀ ρ ∈ Set.Ioi (0 : ℝ), f ρ ≤ c) :
    ∫⁻ ρ in Set.Ioi 0, ENNReal.ofReal ρ *
        (ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-ρ ^ 2 / 2)) * f ρ) ≤
      ENNReal.ofReal (2 * Real.pi)⁻¹ * c := by
  rw [← radial_const c hc]
  refine setLIntegral_mono' measurableSet_Ioi fun ρ hρ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_right (h ρ hρ) _

lemma radial_eq (f : ℝ → ENNReal) (c : ENNReal) (hc : c ≠ ⊤)
    (h : ∀ ρ ∈ Set.Ioi (0 : ℝ), f ρ = c) :
    ∫⁻ ρ in Set.Ioi 0, ENNReal.ofReal ρ *
        (ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-ρ ^ 2 / 2)) * f ρ) =
      ENNReal.ofReal (2 * Real.pi)⁻¹ * c := by
  rw [← radial_const c hc]
  refine setLIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
  rw [← mul_assoc, h ρ hρ]

end CutwidthCircuitLB.Dev48

namespace CutwidthCircuitLB
open Dev48

theorem chk_appendix_A_sheppard (d : ℕ) (u v : EuclideanSpace ℝ (Fin d)) (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).real
        {ω | Separates 0 (inner ℝ u ω) (inner ℝ v ω)} = Real.arccos (inner ℝ u v) / Real.pi ∧
      ∀ t : ℝ, (stdGaussian (EuclideanSpace ℝ (Fin d))).real
          {ω | Separates t (inner ℝ u ω) (inner ℝ v ω)} ≤
        (stdGaussian (EuclideanSpace ℝ (Fin d))).real
          {ω | Separates 0 (inner ℝ u ω) (inner ℝ v ω)} := by
  set θ := Real.arccos (inner ℝ u v) with hθ
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg _
  have hθπ : θ ≤ Real.pi := Real.arccos_le_pi _
  have hpi := Real.pi_pos
  have hc : ENNReal.ofReal (2 * θ) ≠ ⊤ := ENNReal.ofReal_ne_top
  have key : ENNReal.ofReal (2 * Real.pi)⁻¹ * ENNReal.ofReal (2 * θ) = ENNReal.ofReal (θ / Real.pi) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  have h0 : stdGaussian (EuclideanSpace ℝ (Fin d))
      {ω | Separates 0 (inner ℝ u ω) (inner ℝ v ω)} = ENNReal.ofReal (θ / Real.pi) := by
    rw [master d u v hu hv 0, radial_eq _ (ENNReal.ofReal (2 * θ)) hc, key]
    intro ρ hρ
    rw [zero_div]
    exact le_antisymm (Aset_le θ 0 hθ0 hθπ) (Aset_zero_ge θ hθ0 hθπ)
  have h1 : ∀ t, stdGaussian (EuclideanSpace ℝ (Fin d))
      {ω | Separates t (inner ℝ u ω) (inner ℝ v ω)} ≤ ENNReal.ofReal (θ / Real.pi) := by
    intro t
    rw [master d u v hu hv t, ← key]
    exact radial_le _ _ hc fun ρ _ => Aset_le θ _ hθ0 hθπ
  have hnn : 0 ≤ θ / Real.pi := by positivity
  refine ⟨?_, fun t => ?_⟩
  · rw [Measure.real, h0, ENNReal.toReal_ofReal hnn]
  · rw [Measure.real, Measure.real, h0, ENNReal.toReal_ofReal hnn]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (h1 t)).trans_eq (ENNReal.toReal_ofReal hnn)

end CutwidthCircuitLB

theorem solution : type_of% @CutwidthCircuitLB.chk_appendix_A_sheppard :=
  @CutwidthCircuitLB.chk_appendix_A_sheppard

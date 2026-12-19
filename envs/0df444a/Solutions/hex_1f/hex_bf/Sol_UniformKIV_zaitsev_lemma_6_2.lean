-- Prove2me | solution 1 for UniformKIV.zaitsev_lemma_6_2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T09:27:01.162254+00:00
-- url     : https://prove2.me/submissions/aeac2070-0249-4613-b211-5c06aa3af055
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral
import Definitions.hex_39.hex_8e.Def_UniformKIV_Gaussian
import Definitions.hex_b8.hex_c6.Def_UniformKIV_smoothDensity
import Theorems.hex_ef.hex_c8.Thm_SubdetDiameter_Gauss_stdGaussian_density
import Theorems.hex_d3.hex_50.Thm_UniformKIV_zaitsev_lemma_6_1
import Theorems.hex_2e.hex_ac.Thm_UniformKIV_zaitsev_lemma_6_2_core

open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory UniformKIV

namespace UniformKIV.Z62

variable {k : ℕ}

/-- Gaussian density with covariance `β² I`. -/
noncomputable def phi (k : ℕ) (β : ℝ) (z : EuclideanSpace ℝ (Fin k)) : ℝ :=
  (Real.sqrt (2 * Real.pi) * |β|)⁻¹ ^ k * Real.exp (-‖z‖ ^ 2 / (2 * β ^ 2))

lemma phi_nonneg (β : ℝ) (z : EuclideanSpace ℝ (Fin k)) : 0 ≤ phi k β z := by
  unfold phi; positivity

lemma phi_le (β : ℝ) (z : EuclideanSpace ℝ (Fin k)) :
    phi k β z ≤ (Real.sqrt (2 * Real.pi) * |β|)⁻¹ ^ k := by
  unfold phi
  have : Real.exp (-‖z‖ ^ 2 / (2 * β ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg ‖z‖]) (by positivity)
  calc _ ≤ (Real.sqrt (2 * Real.pi) * |β|)⁻¹ ^ k * 1 :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := mul_one _

lemma continuous_phi (β : ℝ) : Continuous (phi k β) := by
  unfold phi; fun_prop

lemma gauss_shift {β : ℝ} (hβ : β ≠ 0) (s : EuclideanSpace ℝ (Fin k))
    {A : Set (EuclideanSpace ℝ (Fin k))} (hA : MeasurableSet A) :
    stdGaussian (EuclideanSpace ℝ (Fin k)) {w | s + β • w ∈ A} =
      ∫⁻ x in A, ENNReal.ofReal (phi k β (x - s)) := by
  set c := (Real.sqrt (2 * Real.pi))⁻¹ ^ k
  have hpre : MeasurableSet {w : EuclideanSpace ℝ (Fin k) | s + β • w ∈ A} :=
    (by fun_prop : Measurable fun w : EuclideanSpace ℝ (Fin k) => s + β • w) hA
  rw [SubdetDiameter.Gauss.stdGaussian_density k, withDensity_apply _ hpre,
    ← lintegral_indicator hpre]
  set G : EuclideanSpace ℝ (Fin k) → ENNReal := A.indicator fun x =>
    ENNReal.ofReal (c * Real.exp (-‖β⁻¹ • (x - s)‖ ^ 2 / 2)) with hG
  have hGm : Measurable G :=
    (Measurable.ennreal_ofReal (by fun_prop)).indicator hA
  set F : EuclideanSpace ℝ (Fin k) → ENNReal := fun z => G (s + z) with hF
  have hFm : Measurable F := hGm.comp (by fun_prop)
  have e1 : ({w : EuclideanSpace ℝ (Fin k) | s + β • w ∈ A}.indicator fun w =>
      ENNReal.ofReal (c * Real.exp (-‖w‖ ^ 2 / 2))) = fun w => F (β • w) := by
    funext w
    simp only [hF, hG, Set.indicator, Set.mem_setOf_eq, add_sub_cancel_left, inv_smul_smul₀ hβ]
    rfl
  rw [e1]
  have e2 : ∫⁻ w, F (β • w) = ∫⁻ z, F z ∂(Measure.map (β • ·) volume) := by
    rw [lintegral_map hFm (by fun_prop)]
  rw [e2, Measure.map_addHaar_smul _ hβ, lintegral_smul_measure]
  have e3 : ∫⁻ z, F z = ∫⁻ x, G x := lintegral_add_left_eq_self G s
  rw [e3, smul_eq_mul, ← lintegral_const_mul _ hGm, ← lintegral_indicator hA]
  refine lintegral_congr fun x => ?_
  simp only [hG, Set.indicator]
  split_ifs with hx
  · rw [← ENNReal.ofReal_mul (abs_nonneg _)]
    congr 1
    unfold phi
    rw [norm_smul, Real.norm_eq_abs, mul_pow, abs_inv, inv_pow, sq_abs, finrank_euclideanSpace,
      Fintype.card_fin, abs_pow]
    have hb2 : β ^ 2 ≠ 0 := pow_ne_zero 2 hβ
    have e4 : -(β⁻¹ ^ 2 * ‖x - s‖ ^ 2) / 2 = -‖x - s‖ ^ 2 / (2 * β ^ 2) := by
      field_simp
    rw [e4]
    simp only [c, mul_inv, mul_pow]
    ring
  · simp


lemma smoothDensity_eq (n : ℕ) (ρ : Measure (EuclideanSpace ℝ (Fin k))) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin k)) :
    smoothDensity n ρ β x = ∫ y, phi k β (x - (Real.sqrt n)⁻¹ • ∑ i, y i)
      ∂(Measure.pi fun _ : Fin n => ρ) := rfl

lemma phi_int (n : ℕ) (ρ : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure ρ] (β : ℝ)
    (x : EuclideanSpace ℝ (Fin k)) :
    Integrable (fun y : Fin n → EuclideanSpace ℝ (Fin k) =>
      phi k β (x - (Real.sqrt n)⁻¹ • ∑ i, y i)) (Measure.pi fun _ : Fin n => ρ) := by
  refine (integrable_const ((Real.sqrt (2 * Real.pi) * |β|)⁻¹ ^ k)).mono'
    ((continuous_phi β).comp (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (phi_nonneg _ _)]
  exact phi_le _ _

lemma smoothDensity_nonneg (n : ℕ) (ρ : Measure (EuclideanSpace ℝ (Fin k))) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin k)) : 0 ≤ smoothDensity n ρ β x :=
  integral_nonneg fun y => phi_nonneg _ _

lemma law_density (n : ℕ) (ρ : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure ρ]
    {β : ℝ} (hβ : β ≠ 0) :
    ((Measure.pi fun _ : Fin n => ρ).prod (stdGaussian (EuclideanSpace ℝ (Fin k)))).map
      (fun p => (Real.sqrt n)⁻¹ • ∑ i, p.1 i + β • p.2) =
    volume.withDensity (fun x => ENNReal.ofReal (smoothDensity n ρ β x)) := by
  have hf : Measurable (fun p : (Fin n → EuclideanSpace ℝ (Fin k)) × EuclideanSpace ℝ (Fin k) =>
      (Real.sqrt n)⁻¹ • ∑ i, p.1 i + β • p.2) := by fun_prop
  ext A hA
  rw [Measure.map_apply hf hA, Measure.prod_apply (hf hA), withDensity_apply _ hA]
  have e1 : ∀ y : Fin n → EuclideanSpace ℝ (Fin k),
      stdGaussian (EuclideanSpace ℝ (Fin k)) (Prod.mk y ⁻¹' ((fun p : (Fin n → EuclideanSpace ℝ
        (Fin k)) × EuclideanSpace ℝ (Fin k) => (Real.sqrt n)⁻¹ • ∑ i, p.1 i + β • p.2) ⁻¹' A)) =
      ∫⁻ x in A, ENNReal.ofReal (phi k β (x - (Real.sqrt n)⁻¹ • ∑ i, y i)) := fun y =>
    gauss_shift hβ ((Real.sqrt n)⁻¹ • ∑ i, y i) hA
  simp_rw [e1]
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr fun x => ?_
    rw [smoothDensity_eq, ofReal_integral_eq_lintegral_ofReal (phi_int n ρ β x)
      (ae_of_all _ fun y => phi_nonneg _ _)]
  · exact (Measurable.ennreal_ofReal ((continuous_phi β).comp
      (by fun_prop)).measurable).aemeasurable


variable {m : ℕ}

/-- First `m` coordinates. -/
noncomputable def initL (m : ℕ) : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (fun i : Fin m => x (Fin.castSucc i))
      map_add' := fun x y => by ext i; simp
      map_smul' := fun c x => by ext i; simp }

@[simp] lemma initL_apply (x : EuclideanSpace ℝ (Fin (m + 1))) (i : Fin m) :
    initL m x i = x (Fin.castSucc i) := rfl

/-- Append a last coordinate. -/
noncomputable def join (p : EuclideanSpace ℝ (Fin m) × ℝ) : EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp p.1) p.2)

@[simp] lemma join_castSucc (p : EuclideanSpace ℝ (Fin m) × ℝ) (i : Fin m) :
    join p (Fin.castSucc i) = p.1 i := by
  simp [join]

@[simp] lemma join_last (p : EuclideanSpace ℝ (Fin m) × ℝ) : join p (Fin.last m) = p.2 := by
  simp [join]

@[simp] lemma initL_join (p : EuclideanSpace ℝ (Fin m) × ℝ) : initL m (join p) = p.1 := by
  ext i; simp

lemma join_init (x : EuclideanSpace ℝ (Fin (m + 1))) : join (initL m x, x (Fin.last m)) = x := by
  ext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp
  · simp

lemma update_eq_join (x : EuclideanSpace ℝ (Fin (m + 1))) (s : ℝ) :
    WithLp.toLp 2 (Function.update (WithLp.ofLp x) (Fin.last m) s) = join (initL m x, s) := by
  ext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp
  · simp [Function.update_of_ne (Fin.castSucc_lt_last i).ne]

lemma continuous_join : Continuous (join (m := m)) := by
  unfold join
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun i => ?_
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp; fun_prop
  · simp only [Fin.snoc_castSucc]
    exact (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_fst)

lemma inner_join (p : EuclideanSpace ℝ (Fin m) × ℝ) (h : EuclideanSpace ℝ (Fin (m + 1))) :
    ⟪join p, h⟫_ℝ = ⟪p.1, initL m h⟫_ℝ + p.2 * h (Fin.last m) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [Fin.sum_univ_castSucc]
  simp [mul_comm]

lemma inner_split (x h : EuclideanSpace ℝ (Fin (m + 1))) :
    ⟪x, h⟫_ℝ = ⟪initL m x, initL m h⟫_ℝ + x (Fin.last m) * h (Fin.last m) := by
  conv_lhs => rw [← join_init x]
  rw [inner_join]

lemma norm_sq_split (x : EuclideanSpace ℝ (Fin (m + 1))) :
    ‖x‖ ^ 2 = ‖initL m x‖ ^ 2 + x (Fin.last m) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_split, sq]

lemma norm_initL_le (x : EuclideanSpace ℝ (Fin (m + 1))) : ‖initL m x‖ ≤ ‖x‖ := by
  have := norm_sq_split x
  nlinarith [sq_nonneg (x (Fin.last m)), norm_nonneg (initL m x), norm_nonneg x]

lemma norm_join_zero (t : EuclideanSpace ℝ (Fin m)) : ‖join (t, 0)‖ = ‖t‖ := by
  have := norm_sq_split (join (t, (0 : ℝ)))
  simp at this
  exact this



lemma measurable_join : Measurable (join (m := m)) := continuous_join.measurable

lemma join_mp : MeasurePreserving (join (m := m)) volume volume := by
  have h1 : MeasurePreserving (Prod.map (WithLp.ofLp (p := 2) (V := Fin m → ℝ)) (id : ℝ → ℝ))
      (volume : Measure (EuclideanSpace ℝ (Fin m) × ℝ)) volume :=
    (PiLp.volume_preserving_ofLp (Fin m)).prod (MeasurePreserving.id volume)
  have h2 : MeasurePreserving (Prod.swap : (Fin m → ℝ) × ℝ → ℝ × (Fin m → ℝ)) volume volume :=
    Measure.measurePreserving_swap
  have h3 := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (Fin.last m)).symm
  have h4 := PiLp.volume_preserving_toLp (Fin (m + 1))
  have hc := h4.comp (h3.comp (h2.comp h1))
  have e : (join (m := m)) = WithLp.toLp 2 ∘
      ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (Fin.last m)).symm ∘ Prod.swap ∘
        Prod.map WithLp.ofLp id := by
    funext p
    simp only [Function.comp_apply, join, Prod.map, Prod.swap, id]
    congr 1
    rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [Fin.insertNthEquiv]
  rw [e]
  exact hc

lemma prod_real_left {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    (ν : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {s : Set (α × β)}
    (hs : MeasurableSet s) : ((μ.prod ν) s).toReal = ∫ x, (ν (Prod.mk x ⁻¹' s)).toReal ∂μ := by
  rw [Measure.prod_apply hs, integral_toReal (measurable_measure_prodMk_left hs).aemeasurable
    (ae_of_all _ fun x => measure_lt_top _ _)]

lemma prod_real_right {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    (ν : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {s : Set (α × β)}
    (hs : MeasurableSet s) :
    ((μ.prod ν) s).toReal = ∫ y, (μ ((fun x => (x, y)) ⁻¹' s)).toReal ∂ν := by
  rw [Measure.prod_apply_symm hs, integral_toReal (measurable_measure_prodMk_right hs).aemeasurable
    (ae_of_all _ fun x => measure_lt_top _ _)]

lemma isCompact_box {k : ℕ} (R : Fin k → ℝ) :
    IsCompact {v : EuclideanSpace ℝ (Fin k) | ∀ j, |v j| ≤ R j} := by
  have e : {v : EuclideanSpace ℝ (Fin k) | ∀ j, |v j| ≤ R j} =
      (WithLp.toLp 2) '' (Set.pi Set.univ fun j => Set.Icc (-R j) (R j)) := by
    ext v; constructor
    · intro hv
      exact ⟨WithLp.ofLp v, fun j _ => abs_le.1 (hv j), rfl⟩
    · rintro ⟨w, hw, rfl⟩ j
      exact abs_le.2 (hw j (Set.mem_univ _))
  rw [e]
  exact (isCompact_univ_pi fun j => isCompact_Icc).image (PiLp.continuous_toLp 2 _)

/-- The set `{(x', t) : ∃ s, (x', s) ∈ X, |t - s| ≤ ε}`. -/
def Yset (X : Set (EuclideanSpace ℝ (Fin (m + 1)))) (ε : ℝ) : Set (EuclideanSpace ℝ (Fin m) × ℝ) :=
  (fun q : EuclideanSpace ℝ (Fin (m + 1)) × ℝ => (initL m q.1, q.1 (Fin.last m) + q.2)) ''
    (X ×ˢ Set.Icc (-ε) ε)

lemma mem_Yset {X : Set (EuclideanSpace ℝ (Fin (m + 1)))} {ε : ℝ}
    (p : EuclideanSpace ℝ (Fin m) × ℝ) :
    p ∈ Yset X ε ↔ ∃ s, join (p.1, s) ∈ X ∧ |p.2 - s| ≤ ε := by
  constructor
  · rintro ⟨⟨x, r⟩, ⟨hx, hr⟩, rfl⟩
    refine ⟨x (Fin.last m), by rw [join_init]; exact hx, ?_⟩
    simp only [add_sub_cancel_left]
    exact abs_le.2 hr
  · rintro ⟨s, hs, hp⟩
    refine ⟨(join (p.1, s), p.2 - s), ⟨hs, abs_le.1 hp⟩, ?_⟩
    simp

lemma isCompact_Yset {X : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hX : IsCompact X) (ε : ℝ) :
    IsCompact (Yset X ε) :=
  (hX.prod isCompact_Icc).image (by fun_prop)

/-- The set `{(x', t) : ∃ u, |x' - u|_∞ ≤ δ, (u, t) ∈ Y}`. -/
def Zset (Y : Set (EuclideanSpace ℝ (Fin m) × ℝ)) (δ : ℝ) : Set (EuclideanSpace ℝ (Fin m) × ℝ) :=
  (fun q : (EuclideanSpace ℝ (Fin m) × ℝ) × EuclideanSpace ℝ (Fin m) => (q.1.1 + q.2, q.1.2)) ''
    (Y ×ˢ {v | ∀ j, |v j| ≤ δ})

lemma mem_Zset {Y : Set (EuclideanSpace ℝ (Fin m) × ℝ)} {δ : ℝ}
    (p : EuclideanSpace ℝ (Fin m) × ℝ) :
    p ∈ Zset Y δ ↔ ∃ u, (u, p.2) ∈ Y ∧ ∀ j, |p.1 j - u j| ≤ δ := by
  constructor
  · rintro ⟨⟨⟨u, t⟩, v⟩, ⟨hu, hv⟩, rfl⟩
    refine ⟨u, hu, fun j => ?_⟩
    simpa using hv j
  · rintro ⟨u, hu, hp⟩
    refine ⟨((u, p.2), p.1 - u), ⟨hu, fun j => ?_⟩, ?_⟩
    · simpa using hp j
    · simp

lemma isCompact_Zset {Y : Set (EuclideanSpace ℝ (Fin m) × ℝ)} (hY : IsCompact Y) (δ : ℝ) :
    IsCompact (Zset Y δ) :=
  (hY.prod (isCompact_box fun _ => δ)).image (by fun_prop)


lemma continuous_smoothDensity {k : ℕ} (n : ℕ) (ρ : Measure (EuclideanSpace ℝ (Fin k)))
    [IsProbabilityMeasure ρ] (β : ℝ) : Continuous (smoothDensity n ρ β) := by
  have : smoothDensity n ρ β = fun x => ∫ y, phi k β (x - (Real.sqrt n)⁻¹ • ∑ i, y i)
      ∂(Measure.pi fun _ : Fin n => ρ) := rfl
  rw [this]
  refine continuous_of_dominated (bound := fun _ => (Real.sqrt (2 * Real.pi) * |β|)⁻¹ ^ k)
    (fun x => ((continuous_phi β).comp (by fun_prop)).aestronglyMeasurable)
    (fun x => ae_of_all _ fun y => ?_) (integrable_const _)
    (ae_of_all _ fun y => (continuous_phi β).comp (by fun_prop))
  rw [Real.norm_eq_abs, abs_of_nonneg (phi_nonneg _ _)]
  exact phi_le _ _

lemma smoothDensity_pos {k : ℕ} (n : ℕ) (ρ : Measure (EuclideanSpace ℝ (Fin k)))
    [IsProbabilityMeasure ρ] {β : ℝ} (hβ : β ≠ 0) (x : EuclideanSpace ℝ (Fin k)) :
    0 < smoothDensity n ρ β x := by
  rw [smoothDensity_eq]
  have hpos : ∀ y : Fin n → EuclideanSpace ℝ (Fin k),
      0 < phi k β (x - (Real.sqrt n)⁻¹ • ∑ i, y i) := fun y => by
    unfold phi
    have : 0 < Real.sqrt (2 * Real.pi) * |β| :=
      mul_pos (Real.sqrt_pos.2 (by positivity)) (abs_pos.2 hβ)
    positivity
  rw [integral_pos_iff_support_of_nonneg (fun y => (hpos y).le) (phi_int n ρ β x)]
  have : Function.support (fun y : Fin n → EuclideanSpace ℝ (Fin k) =>
      phi k β (x - (Real.sqrt n)⁻¹ • ∑ i, y i)) = Set.univ :=
    Set.eq_univ_of_forall fun y => (hpos y).ne'
  rw [this, measure_univ]
  exact one_pos

lemma lint_split (F : EuclideanSpace ℝ (Fin (m + 1)) → ENNReal) (hF : Measurable F) :
    ∫⁻ x, F x = ∫⁻ x', ∫⁻ t, F (join (x', t)) := by
  rw [← join_mp.lintegral_comp hF, Measure.volume_eq_prod]
  exact lintegral_prod (fun z => F (join z)) (hF.comp measurable_join).aemeasurable

end UniformKIV.Z62
open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory UniformKIV

open UniformKIV.Z62 in
set_option maxHeartbeats 1000000 in
theorem solution :
    ∃ c1 c2 c3 c4 : ℝ, 0 < c1 ∧ 0 < c2 ∧ 0 < c3 ∧ 0 < c4 ∧
      ∀ (m : ℕ) (ρ : Measure (EuclideanSpace ℝ (Fin (m + 1)))) [IsProbabilityMeasure ρ] (a : ℝ),
      0 < a → (∀ᵐ x ∂ρ, ‖x‖ ≤ a) → ∫ x, x ∂ρ = 0 →
      (∀ i j : Fin (m + 1), i ≠ j → ∫ x, x i * x j ∂ρ = 0) →
      (∀ i j : Fin (m + 1), i ≤ j → ∫ x, x j ^ 2 ∂ρ ≤ ∫ x, x i ^ 2 ∂ρ) →
      ∀ n : ℕ, 1 ≤ n → a / Real.sqrt n ≤ c1 / ((m + 1 : ℕ) : ℝ) →
      a / Real.sqrt n ≤ Real.exp (-1) →
      ∀ β : ℝ, c2 * ((m + 1 : ℕ) : ℝ) ^ 3 * (a / Real.sqrt n) ^ 2 * |Real.log (a / Real.sqrt n)| ≤
        β ^ 2 →
      ∀ X : Set (EuclideanSpace ℝ (Fin (m + 1))), IsClosed X →
        (∀ x ∈ X, ∀ j, |x j| ≤ 2 * Real.sqrt (∫ y, y j ^ 2 ∂ρ + β ^ 2) *
          Real.sqrt |Real.log (a / Real.sqrt n)|) →
        ((((Measure.pi fun _ : Fin n => ρ).prod
            (stdGaussian (EuclideanSpace ℝ (Fin (m + 1))))).map
            (fun p => (Real.sqrt n)⁻¹ • ∑ i, p.1 i + β • p.2)) X).toReal ≤
          ∫ x, (gaussianReal 0 (∫ y, y (Fin.last m) ^ 2 ∂ρ + β ^ 2).toNNReal
              {t | ∃ s : ℝ, WithLp.toLp 2 (Function.update (WithLp.ofLp x) (Fin.last m) s) ∈ X ∧
                |t - s| ≤ c3 * ((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) * (a / Real.sqrt n) *
                  |Real.log (a / Real.sqrt n)|}).toReal
            ∂(((Measure.pi fun _ : Fin n => ρ).prod
              (stdGaussian (EuclideanSpace ℝ (Fin (m + 1))))).map
              (fun p => (Real.sqrt n)⁻¹ • ∑ i, p.1 i + β • p.2)) +
          c4 * (a / Real.sqrt n) := by
  obtain ⟨e0, e1, e2, e3, e4, he0, he1, he2, he3, he4, H61⟩ := UniformKIV.zaitsev_lemma_6_1
  obtain ⟨f1, f2, f3, f4, hf1, hf2, hf3, hf4, Hc⟩ :=
    UniformKIV.zaitsev_lemma_6_2_core e0 e3 e4 he0 he3 he4
  refine ⟨min e1 f1, max e2 f2, f3, f4, lt_min he1 hf1, lt_max_of_lt_left he2, hf3, hf4, ?_⟩
  intro m ρ _ a ha hb hmean horth hmono n hn h1 he β hβ X hX hXP
  have hnr : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hτ : 0 < a / Real.sqrt n := div_pos ha hnr
  set τ := a / Real.sqrt n with hτdef
  set L := |Real.log τ| with hLdef
  have hlog : Real.log τ ≤ -1 := by
    have := Real.log_le_log hτ he; rwa [Real.log_exp] at this
  have hL1 : 1 ≤ L := by rw [hLdef, abs_of_neg (by linarith)]; linarith
  set k : ℝ := ((m + 1 : ℕ) : ℝ) with hkdef
  have hk1 : (1 : ℝ) ≤ k := by rw [hkdef]; push_cast; linarith
  have hk0 : (0 : ℝ) < k := by linarith
  have hpos3 : 0 < k ^ 3 * τ ^ 2 * L := by positivity
  have hβe : e2 * k ^ 3 * τ ^ 2 * L ≤ β ^ 2 := by
    refine le_trans ?_ hβ
    have := mul_le_mul_of_nonneg_right (le_max_left e2 f2) hpos3.le
    nlinarith
  have hβf : f2 * k ^ 3 * τ ^ 2 * L ≤ β ^ 2 := by
    refine le_trans ?_ hβ
    have := mul_le_mul_of_nonneg_right (le_max_right e2 f2) hpos3.le
    nlinarith
  have hβ2 : 0 < β ^ 2 := lt_of_lt_of_le (by positivity) hβe
  have hβ0 : β ≠ 0 := fun h => by rw [h] at hβ2; simp at hβ2
  have h1e : τ ≤ e1 / k := h1.trans (div_le_div_of_nonneg_right (min_le_left _ _) hk0.le)
  have h1f : τ ≤ f1 / k := h1.trans (div_le_div_of_nonneg_right (min_le_right _ _) hk0.le)
  set σ2 := ∫ y, y (Fin.last m) ^ 2 ∂ρ + β ^ 2 with hσ2def
  have hσ2 : 0 < σ2 := add_pos_of_nonneg_of_pos (integral_nonneg fun y => sq_nonneg _) hβ2
  set σ := Real.sqrt σ2 with hσdef
  have hσ : 0 < σ := Real.sqrt_pos.2 hσ2
  have hσsq : σ ^ 2 = σ2 := Real.sq_sqrt hσ2.le
  set ε := f3 * k * Real.sqrt k * τ * L with hεdef
  set W := gaussianReal 0 σ2.toNNReal with hWdef
  set p := smoothDensity n ρ β with hpdef
  have hpc : Continuous p := continuous_smoothDensity n ρ β
  have hp0 : ∀ x, 0 ≤ p x := smoothDensity_nonneg n ρ β
  have hpp : ∀ x, 0 < p x := smoothDensity_pos n ρ hβ0
  set Fb := ((Measure.pi fun _ : Fin n => ρ).prod
    (stdGaussian (EuclideanSpace ℝ (Fin (m + 1))))).map
    (fun p => (Real.sqrt n)⁻¹ • ∑ i, p.1 i + β • p.2) with hFbdef
  have hFd : Fb = volume.withDensity (fun x => ENNReal.ofReal (p x)) := law_density n ρ hβ0
  haveI : IsProbabilityMeasure Fb := Measure.isProbabilityMeasure_map (by fun_prop)
  have hXc : IsCompact X := (isCompact_box _).of_isClosed_subset hX (fun x hx => hXP x hx)
  set Y := Yset X ε with hYdef
  have hYm : MeasurableSet Y := (isCompact_Yset hXc ε).isClosed.measurableSet
  set g : EuclideanSpace ℝ (Fin m) → ℝ := fun x' => (W (Prod.mk x' ⁻¹' Y)).toReal with hgdef
  have hgm : Measurable g := (measurable_measure_prodMk_left hYm).ennreal_toReal
  have hg0 : ∀ x', 0 ≤ g x' := fun x' => ENNReal.toReal_nonneg
  have hg1 : ∀ x', g x' ≤ 1 := fun x' =>
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
  have hsec : ∀ x : EuclideanSpace ℝ (Fin (m + 1)),
      {t | ∃ s : ℝ, WithLp.toLp 2 (Function.update (WithLp.ofLp x) (Fin.last m) s) ∈ X ∧
        |t - s| ≤ ε} = Prod.mk (initL m x) ⁻¹' Y := by
    intro x; ext t
    simp only [Set.mem_setOf_eq, Set.mem_preimage, hYdef, mem_Yset, update_eq_join]
  simp only [hsec]
  -- the bound on each fibre
  have hinner : ∀ x' : EuclideanSpace ℝ (Fin m),
      ∫⁻ t, X.indicator (fun x => ENNReal.ofReal (p x)) (join (x', t)) ≤
        ∫⁻ t, ENNReal.ofReal (p (join (x', t))) * ENNReal.ofReal (g x' + f4 * τ) := by
    intro x'
    by_cases hx' : ∀ j : Fin m, |x' j| ≤ 2 * Real.sqrt (∫ y, y (Fin.castSucc j) ^ 2 ∂ρ + β ^ 2) *
        Real.sqrt L
    · obtain ⟨ak, hak, hbd⟩ := H61 m ρ a ha hb hmean horth hmono n hn h1e he β hβe x' hx'
      set q := ∫ s, p (join (x', s)) with hqdef
      have hbd' : ∀ t : ℝ, |t| ≤ 4 * σ * Real.sqrt L →
          p (join (x', t + ak)) ≤ q * (Real.sqrt (2 * Real.pi) * σ)⁻¹ *
            Real.exp (-t ^ 2 / (2 * σ2) + (e3 * τ + e4 * k * Real.sqrt k * τ * Real.sqrt L / σ *
              (1 + t ^ 2 / σ2))) ∧
          q * (Real.sqrt (2 * Real.pi) * σ)⁻¹ *
            Real.exp (-t ^ 2 / (2 * σ2) - (e3 * τ + e4 * k * Real.sqrt k * τ * Real.sqrt L / σ *
              (1 + t ^ 2 / σ2))) ≤ p (join (x', t + ak)) := hbd
      have hC : 0 < (Real.sqrt (2 * Real.pi) * σ)⁻¹ :=
        inv_pos.2 (mul_pos (Real.sqrt_pos.2 (by positivity)) hσ)
      have hq : 0 < q := by
        have h0 := (hbd' 0 (by simp; positivity)).1
        have hpos := lt_of_lt_of_le (hpp _) h0
        by_contra hq
        push_neg at hq
        have : q * (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-0 ^ 2 / (2 * σ2) +
            (e3 * τ + e4 * k * Real.sqrt k * τ * Real.sqrt L / σ * (1 + 0 ^ 2 / σ2))) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hq hC.le)
            (Real.exp_pos _).le
        linarith
      have hqi : Integrable (fun s => p (join (x', s))) := Integrable.of_integral_ne_zero hq.ne'
      set A : Set ℝ := {t | join (x', t) ∈ X} with hAdef
      have hA : IsClosed A := hX.preimage (continuous_join.comp (continuous_const.prodMk continuous_id))
      have hAsub : A ⊆ Set.Icc (-(2 * σ * Real.sqrt L)) (2 * σ * Real.sqrt L) := by
        intro t ht
        have := hXP _ ht (Fin.last m)
        rw [join_last] at this
        exact abs_le.1 this
      set u : ℝ → ℝ := fun t => p (join (x', t)) / q with hudef
      have hum : Measurable u :=
        (hpc.comp (continuous_join.comp (continuous_const.prodMk continuous_id))).measurable.div_const q
      have hu0 : ∀ t, 0 ≤ u t := fun t => div_nonneg (hp0 _) hq.le
      have hui : Integrable u := hqi.div_const q
      have hu1 : ∫ t, u t = 1 := by
        rw [hudef, integral_div, ← hqdef, div_self hq.ne']
      have hcore := Hc (m + 1) τ σ (by omega) hτ h1f he hσ
        (by
          have hV : 0 ≤ ∫ y, y (Fin.last m) ^ 2 ∂ρ := integral_nonneg fun y => sq_nonneg _
          rw [hσsq]; refine hβf.trans ?_; rw [hσ2def]; linarith)
        u hum hu0 hui hu1 ak hak (fun t ht => by
          rw [hσsq]
          obtain ⟨hup, hlo⟩ := hbd' t ht
          refine ⟨?_, ?_⟩
          · show p (join (x', t + ak)) / q ≤ _
            rw [div_le_iff₀ hq]; linarith
          · show _ ≤ p (join (x', t + ak)) / q
            rw [le_div_iff₀ hq]; linarith) A hA hAsub
      rw [hσsq] at hcore
      have hsetA : {t | ∃ s ∈ A, |t - s| ≤ f3 * ((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) *
          τ * |Real.log τ|} = Prod.mk x' ⁻¹' Y := by
        ext t
        simp only [Set.mem_setOf_eq, Set.mem_preimage, hYdef, mem_Yset, hAdef]
        exact Iff.rfl
      rw [hsetA] at hcore
      have hcore' : ∫ t in A, u t ≤ g x' + f4 * τ := hcore
      have hIA : ∫ t in A, p (join (x', t)) = q * ∫ t in A, u t := by
        rw [hudef, integral_div]; field_simp
      calc ∫⁻ t, X.indicator (fun x => ENNReal.ofReal (p x)) (join (x', t))
          = ∫⁻ t in A, ENNReal.ofReal (p (join (x', t))) := by
            rw [← lintegral_indicator hA.measurableSet]
            rfl
        _ = ENNReal.ofReal (∫ t in A, p (join (x', t))) :=
            (ofReal_integral_eq_lintegral_ofReal hqi.integrableOn
              (ae_of_all _ fun t => hp0 _)).symm
        _ ≤ ENNReal.ofReal (q * (g x' + f4 * τ)) := by
            rw [hIA]; exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hcore' hq.le)
        _ = ENNReal.ofReal q * ENNReal.ofReal (g x' + f4 * τ) := ENNReal.ofReal_mul hq.le
        _ = ∫⁻ t, ENNReal.ofReal (p (join (x', t))) * ENNReal.ofReal (g x' + f4 * τ) := by
            rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
              hqdef, ofReal_integral_eq_lintegral_ofReal hqi (ae_of_all _ fun t => hp0 _)]
    · have hno : ∀ t, join (x', t) ∉ X := fun t ht => hx' fun j => by
        have := hXP _ ht (Fin.castSucc j)
        rwa [join_castSucc] at this
      simp [Set.indicator, hno]
  have hpm : Measurable (fun x => ENNReal.ofReal (p x)) := hpc.measurable.ennreal_ofReal
  have hGm : Measurable (fun x : EuclideanSpace ℝ (Fin (m + 1)) =>
      ENNReal.ofReal (g (initL m x) + f4 * τ)) :=
    ((hgm.comp (initL m).measurable).add_const _).ennreal_ofReal
  have hgi : Integrable (fun x => g (initL m x)) Fb :=
    (integrable_const (1 : ℝ)).mono' (hgm.comp (initL m).measurable).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hg0 _)]; exact hg1 _)
  have hX1 : Fb X ≤ ENNReal.ofReal (∫ x, g (initL m x) ∂Fb + f4 * τ) := by
    calc Fb X = ∫⁻ x, X.indicator (fun x => ENNReal.ofReal (p x)) x := by
          rw [hFd, withDensity_apply _ hX.measurableSet, ← lintegral_indicator hX.measurableSet]
      _ = ∫⁻ x', ∫⁻ t, X.indicator (fun x => ENNReal.ofReal (p x)) (join (x', t)) :=
          lint_split _ (hpm.indicator hX.measurableSet)
      _ ≤ ∫⁻ x', ∫⁻ t, ENNReal.ofReal (p (join (x', t))) * ENNReal.ofReal (g x' + f4 * τ) :=
          lintegral_mono hinner
      _ = ∫⁻ x, ENNReal.ofReal (p x) * ENNReal.ofReal (g (initL m x) + f4 * τ) := by
          rw [lint_split (fun x => ENNReal.ofReal (p x) * ENNReal.ofReal (g (initL m x) + f4 * τ))
            (hpm.mul hGm)]
          simp only [initL_join]
      _ = ∫⁻ x, ENNReal.ofReal (g (initL m x) + f4 * τ) ∂Fb := by
          rw [hFd, lintegral_withDensity_eq_lintegral_mul _ hpm hGm]; rfl
      _ = ENNReal.ofReal (∫ x, (g (initL m x) + f4 * τ) ∂Fb) :=
          (ofReal_integral_eq_lintegral_ofReal (hgi.add (integrable_const _))
            (ae_of_all _ fun x => add_nonneg (hg0 _) (by positivity))).symm
      _ = ENNReal.ofReal (∫ x, g (initL m x) ∂Fb + f4 * τ) := by
          rw [integral_add hgi (integrable_const _), integral_const]; simp
  exact ENNReal.toReal_le_of_le_ofReal
    (add_nonneg (integral_nonneg fun x => hg0 _) (by positivity)) hX1

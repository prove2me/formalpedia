-- Prove2me | solution 1 for MinimaxATE.Learnability.lemma_B_1
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-08T01:22:08.779495+00:00
-- url     : https://prove2.me/submissions/a23f1467-3418-4ed6-aee4-a0730c30a995

import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Definitions.hex_8d.hex_33.Def_MinimaxATE_Learnability_Model
import Definitions.hex_83.hex_5a.Def_MinimaxATE_Learnability_DRScore
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-- Conditional indicator factorization implies a product of the conditional laws.
The original sample space and the conditioning space need not be standard Borel. -/
theorem condDistrib_compProd_factor_of_indicators
    {Ω X T Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace T]
    [MeasurableSpace Y] [StandardBorelSpace T] [Nonempty T] [StandardBorelSpace Y] [Nonempty Y]
    {μ : Measure Ω} [IsFiniteMeasure μ] {x : Ω → X} {t : Ω → T} {y : Ω → Y}
    (hx : Measurable x) (ht : Measurable t) (hy : Measurable y)
    (h : ∀ (A : Set T) (B : Set Y), MeasurableSet A → MeasurableSet B →
      condExp (MeasurableSpace.comap x inferInstance) μ
          (((fun w => (t w, y w)) ⁻¹' (A ×ˢ B)).indicator (fun _ => (1 : ℝ)))
        =ᵐ[μ] fun w =>
          condExp (MeasurableSpace.comap x inferInstance) μ
              ( (t ⁻¹' A).indicator (fun _ => (1 : ℝ))) w *
          condExp (MeasurableSpace.comap x inferInstance) μ
              ( (y ⁻¹' B).indicator (fun _ => (1 : ℝ))) w) :
    μ.map (fun w => (x w, t w, y w)) =
      (μ.map x) ⊗ₘ (condDistrib t x μ ×ₖ condDistrib y x μ) := by
  rw [← compProd_map_condDistrib (Y := fun w => (t w, y w)) (X := x) (ht.prodMk hy).aemeasurable]
  apply Measure.ext_prod₃
  intro S A B hS hA hB
  rw [Measure.compProd_apply_prod hS (hA.prod hB), Measure.compProd_apply_prod hS (hA.prod hB)]
  apply lintegral_congr_ae
  apply ae_restrict_of_ae
  apply (ae_map_iff hx.aemeasurable (measurableSet_eq_fun
    (Kernel.measurable_coe _ (hA.prod hB))
    (Kernel.measurable_coe _ (hA.prod hB)))).mpr
  filter_upwards [h A B hA hB, condDistrib_ae_eq_condExp hx (ht.prodMk hy) (hA.prod hB),
    condDistrib_ae_eq_condExp hx ht hA, condDistrib_ae_eq_condExp hx hy hB] with w hw h₁ h₂ h₃
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [Kernel.prod_apply_prod, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, ← measureReal_def]
  rw [h₁, h₂, h₃, hw]

private theorem kernel_prod_eq_compProd_comap_fst {X T Y : Type*}
    [MeasurableSpace X] [MeasurableSpace T] [MeasurableSpace Y]
    (k : Kernel X T) (l : Kernel X Y) [IsMarkovKernel k] [IsMarkovKernel l] :
    k ×ₖ l = k ⊗ₖ (l.comap Prod.fst measurable_fst) := by
  ext x : 1
  apply Measure.ext_prod
  intro s t hs ht
  rw [Kernel.prod_apply_prod, Kernel.compProd_apply_prod hs ht]
  simp [Kernel.comap_apply, mul_comm]

/-- After an indicator-factorization argument, the outcome-pair kernel is not
changed by appending treatment to the conditioning covariates. -/
theorem condDistrib_ae_of_factored_law
    {Ω X T Y : Type*} [MeasurableSpace Ω] [mX : MeasurableSpace X] [mT : MeasurableSpace T]
    [MeasurableSpace Y] [StandardBorelSpace T] [Nonempty T] [StandardBorelSpace Y] [Nonempty Y]
    {μ : Measure Ω} [IsFiniteMeasure μ] {x : Ω → X} {t : Ω → T} {y : Ω → Y}
    (hx : Measurable x) (ht : Measurable t) (hy : Measurable y)
    (h : μ.map (fun w => (x w, t w, y w)) =
       (μ.map x) ⊗ₘ (condDistrib t x μ ×ₖ condDistrib y x μ)) :
    condDistrib y (fun w => (x w, t w)) μ =ᵐ[μ.map (fun w => (x w, t w))]
      @Kernel.comap X Y mX _ (X × T) (mX.prod mT) (condDistrib y x μ) Prod.fst (@measurable_fst X T mX mT) := by
  apply condDistrib_ae_eq_of_measure_eq_compProd _ hy.aemeasurable
  rw [← compProd_map_condDistrib (Y := t) (X := x) ht.aemeasurable,
    ← Measure.compProd_assoc, ← kernel_prod_eq_compProd_comap_fst, ← h]
  rw [Measure.map_map (MeasurableEquiv.measurable _) (hx.prodMk (ht.prodMk hy))]
  rfl



open MeasureTheory ProbabilityTheory

/-- A covariate-only property that holds almost everywhere in an arm also holds
almost everywhere under the covariate law if that arm has positive conditional
probability. The property need not itself be measurable. -/
theorem ae_of_compProd_ae_of_positive {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {μ : Measure X} [SFinite μ] {κ : Kernel X Z} [IsSFiniteKernel κ]
    {s : Set Z} {P : X → Prop}
    (hpos : ∀ᵐ x ∂μ, κ x s ≠ 0)
    (hP : ∀ᵐ z ∂(μ ⊗ₘ κ), z.2 ∈ s → P z.1) :
    ∀ᵐ x ∂μ, P x := by
  filter_upwards [hpos, Measure.ae_ae_of_ae_compProd hP] with x hx h
  by_contra hbad
  apply hx
  have hnull : ∀ᵐ z ∂κ x, z ∉ s := h.mono (fun _ hz hzs => hbad (hz hzs))
  simpa only [not_not, Set.setOf_mem_eq] using (ae_iff.mp hnull)
  


open MeasureTheory
namespace MinimaxATE.Learnability

/-- Population score with the conditional nuisance values substituted for the observed data. -/
noncomputable def populationDR (p m0 m1 q a b : ℝ) : ℝ :=
  b - a + p * (m1 - b) / q - (1 - p) * (m0 - a) / (1 - q)

theorem dr_algebra (p m0 m1 q a b : ℝ) (hq : q ≠ 0) (h1q : 1 - q ≠ 0) :
    populationDR p m0 m1 q a b - (m1 - m0) =
      (p - q) * ((m1 - b) / q + (m0 - a) / (1 - q)) := by
  unfold populationDR
  field_simp
  <;> ring

private theorem dr_pointwise_bound (p m0 m1 q a b c : ℝ) (hc : 0 < c)
    (hq : c ≤ q) (h1q : c ≤ 1 - q) :
    |populationDR p m0 m1 q a b - (m1 - m0)| ≤
      (1 / c) * (|p - q| * |m0 - a| + |p - q| * |m1 - b|) := by
  have hqp : 0 < q := hc.trans_le hq
  have h1qp : 0 < 1 - q := hc.trans_le h1q
  rw [dr_algebra _ _ _ _ _ _ hqp.ne' h1qp.ne', abs_mul]
  calc
    _ ≤ |p - q| * (|(m1 - b) / q| + |(m0 - a) / (1 - q)|) :=
      mul_le_mul_of_nonneg_left (abs_add_le ..) (abs_nonneg _)
    _ = |p - q| * (|m1 - b| / q + |m0 - a| / (1 - q)) := by
      simp only [abs_div, abs_of_pos hqp, abs_of_pos h1qp]
    _ ≤ |p - q| * (|m1 - b| / c + |m0 - a| / c) := by
      gcongr
    _ = _ := by ring

/-- An integrated version independent of the statistical identification argument. -/
theorem dr_integral_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (p m0 m1 q a b : Ω → ℝ) (c : ℝ) (hc : 0 < c)
    (hq : ∀ᵐ w ∂μ, c ≤ q w ∧ c ≤ 1 - q w)
    (h0 : Integrable (fun w => |p w - q w| * |m0 w - a w|) μ)
    (h1 : Integrable (fun w => |p w - q w| * |m1 w - b w|) μ)
    (hD : Integrable (fun w => populationDR (p w) (m0 w) (m1 w) (q w) (a w) (b w)) μ)
    (hA : Integrable (fun w => m1 w - m0 w) μ) :
    |(∫ w, populationDR (p w) (m0 w) (m1 w) (q w) (a w) (b w) ∂μ)
        - ∫ w, (m1 w - m0 w) ∂μ| ≤
      (1 / c) * ((∫ w, |p w - q w| * |m0 w - a w| ∂μ)
        + ∫ w, |p w - q w| * |m1 w - b w| ∂μ) := by
  rw [← integral_sub hD hA]
  calc
    _ ≤ ∫ w, |populationDR (p w) (m0 w) (m1 w) (q w) (a w) (b w) - (m1 w - m0 w)| ∂μ :=
      abs_integral_le_integral_abs
    _ ≤ ∫ w, (1 / c) * (|p w - q w| * |m0 w - a w| + |p w - q w| * |m1 w - b w|) ∂μ := by
      apply integral_mono_ae (hD.sub hA).abs ((h0.add h1).const_mul _)
      filter_upwards [hq] with w hw
      exact dr_pointwise_bound _ _ _ _ _ _ _ hc hw.1 hw.2
    _ = _ := by rw [integral_const_mul, integral_add h0 h1]

end MinimaxATE.Learnability


open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace MinimaxATE.Learnability

variable {X : Type*} [MeasurableSpace X]

abbrev tx (w : FullData X) := w.2.1
abbrev ypair (w : FullData X) : ℝ × ℝ := w.2.2
abbrev txpart (w : FullData X) : X × Bool := (w.1, w.2.1)

theorem dr_joint_factor (D : Study X) (hU : Unconfounded D) :
    (D : Measure (FullData X)) =
      ((D : Measure (FullData X)).map Prod.fst) ⊗ₘ
        (condDistrib tx Prod.fst (D : Measure (FullData X)) ×ₖ
          condDistrib ypair Prod.fst (D : Measure (FullData X))) := by
  let μ : Measure (FullData X) := D
  have H := condDistrib_compProd_factor_of_indicators (μ := μ) (x := Prod.fst)
    (t := tx) (y := ypair) measurable_fst measurable_snd.fst measurable_snd.snd ?_
  · simpa only [tx, ypair, Prod.eta, Measure.map_id'] using H
  · intro A B hA hB
    have H := hU A B hB
    refine (condExp_congr_ae (Filter.Eventually.of_forall ?_)).trans H
    intro w
    by_cases hw : w.2.1 ∈ A <;> by_cases hy : w.2.2 ∈ B <;>
      simp [Set.indicator, Set.mem_prod, hw, hy, tx, ypair]

theorem dr_propensity_kernel (D : Study X) :
    propensityAtX D =ᵐ[(D : Measure (FullData X))] fun w =>
      (condDistrib tx Prod.fst (D : Measure (FullData X)) w.1).real {true} := by
  have H := condDistrib_ae_eq_condExp (μ := (D : Measure (FullData X))) (X := Prod.fst)
    (Y := tx) measurable_fst measurable_snd.fst (measurableSet_singleton true)
  exact (condExp_congr_ae (Filter.Eventually.of_forall (fun w => by
    cases h : w.2.1 <;> simp [tInd, tx, h, Set.indicator]))).trans H.symm

abbrev outArm (b : Bool) (z : ℝ × ℝ) : ℝ := if b then z.2 else z.1

theorem dr_outcome_kernel (D : Study X) (hY : OutcomesInUnit D) (hU : Unconfounded D) :
    outcomeRegAtXT D =ᵐ[(D : Measure (FullData X))] fun w =>
      ∫ z, outArm w.2.1 z ∂condDistrib ypair Prod.fst (D : Measure (FullData X)) w.1 := by
  let μ : Measure (FullData X) := D
  let f : (X × Bool) × (ℝ × ℝ) → ℝ := fun v => outArm v.1.2 v.2
  have ht : Measurable (txpart (X := X)) := measurable_fst.prodMk measurable_snd.fst
  have hy : Measurable (ypair (X := X)) := measurable_snd.snd
  have hf : Measurable f := by
    apply Measurable.ite ((measurableSet_singleton true).preimage measurable_fst.snd)
      (by fun_prop) (by fun_prop)
  have hi : Integrable (fun w => f (txpart w, ypair w)) μ := by
    refine Integrable.of_bound (hf.comp (ht.prodMk hy)).aestronglyMeasurable 1 ?_
    filter_upwards [hY] with w hw
    have H : outArm w.2.1 w.2.2 ∈ Icc (0 : ℝ) 1 := by
      cases w.2.1 <;> simp [outArm, hw.1, hw.2]
    simpa [f, outArm, txpart, ypair, Real.norm_eq_abs, abs_of_nonneg H.1] using H.2
  have hd : μ.map (fun w : FullData X => (w.1, tx w, ypair w)) =
      (μ.map Prod.fst) ⊗ₘ (condDistrib tx Prod.fst μ ×ₖ condDistrib ypair Prod.fst μ) := by
    simpa only [tx, ypair, Prod.eta, Measure.map_id'] using dr_joint_factor D hU
  have hK := ae_of_ae_map ht.aemeasurable
    (condDistrib_ae_of_factored_law (μ := μ) (x := Prod.fst) (t := tx) (y := ypair)
      measurable_fst measurable_snd.fst hy hd)
  have hce := condExp_prod_ae_eq_integral_condDistrib ht hy.aemeasurable hf.stronglyMeasurable hi
  refine hce.trans ?_
  filter_upwards [hK] with w hw
  change (∫ z, outArm w.2.1 z ∂condDistrib ypair txpart μ (txpart w)) =
    ∫ z, outArm w.2.1 z ∂condDistrib ypair Prod.fst μ w.1
  rw [hw, Kernel.comap_apply]

noncomputable abbrev kernelArmMean (D : Study X) (b : Bool) (x : X) : ℝ :=
  ∫ z, outArm b z ∂condDistrib ypair Prod.fst (D : Measure (FullData X)) x

theorem dr_arm_masses (D : Study X) (c : ℝ) (hc : 0 < c) (hO : Overlap c D) :
    ∀ᵐ x ∂((D : Measure (FullData X)).map Prod.fst),
      ∀ b : Bool, condDistrib tx Prod.fst (D : Measure (FullData X)) x {b} ≠ 0 := by
  let μ : Measure (FullData X) := D
  let k := condDistrib tx Prod.fst μ
  have hr := dr_propensity_kernel D
  have hm : Measurable (fun x => (k x).real {true}) :=
    (Kernel.measurable_coe k (measurableSet_singleton true)).ennreal_toReal
  have hpos : ∀ᵐ x ∂(μ.map Prod.fst), c ≤ (k x).real {true} ∧ (k x).real {true} ≤ 1 - c := by
    apply (ae_map_iff measurable_fst.aemeasurable ((measurableSet_le measurable_const hm).inter
      (measurableSet_le hm measurable_const))).mpr
    filter_upwards [hO, hr] with w hw hw'
    change c ≤ propensityAtX D w ∧ propensityAtX D w ≤ 1 - c at hw
    rwa [hw'] at hw
  filter_upwards [hpos] with x hx b
  have htrue : 0 < (k x).real {true} := hc.trans_le hx.1
  have hf : ({true} : Set Bool)ᶜ = {false} := by ext b; cases b <;> simp
  have hfalse : 0 < (k x).real {false} := by
    rw [← hf, measureReal_compl (measurableSet_singleton true), probReal_univ]
    linarith [hx.2]
  cases b
  · intro hn
    change k x {false} = 0 at hn
    simp [measureReal_def, hn] at hfalse
  · intro hn
    change k x {true} = 0 at hn
    simp [measureReal_def, hn] at htrue

theorem dr_realized_arm (D : Study X) (c : ℝ) (hc : 0 < c)
    (hY : OutcomesInUnit D) (hU : Unconfounded D) (hO : Overlap c D)
    (p m0 m1 : X → ℝ) (hR : Realizes D p m0 m1) :
    ∀ᵐ x ∂((D : Measure (FullData X)).map Prod.fst),
      m0 x = kernelArmMean D false x ∧ m1 x = kernelArmMean D true x := by
  let μ : Measure (FullData X) := D
  let k := condDistrib tx Prod.fst μ
  let l := condDistrib ypair Prod.fst μ
  have hK : μ = (μ.map Prod.fst) ⊗ₘ (k ×ₖ l) := dr_joint_factor D hU
  have hA : ∀ᵐ w ∂μ, (if w.2.1 then m1 w.1 else m0 w.1) = kernelArmMean D w.2.1 w.1 :=
    Filter.EventuallyEq.trans hR.2 (dr_outcome_kernel D hY hU)
  rw [hK] at hA
  have hpos := dr_arm_masses D c hc hO
  have hArm (b : Bool) :
      ∀ᵐ x ∂(μ.map Prod.fst), (if b then m1 x else m0 x) = kernelArmMean D b x := by
    apply ae_of_compProd_ae_of_positive (κ := k ×ₖ l) (s := ({b} : Set Bool) ×ˢ (univ : Set (ℝ × ℝ)))
    · filter_upwards [hpos] with x hx
      simpa only [Kernel.prod_apply_prod, measure_univ, mul_one] using hx b
    · filter_upwards [hA] with w hw hmem
      have hb : w.2.1 = b := by simpa using hmem.1
      rwa [hb] at hw
  simpa using (hArm false).and (hArm true)

end MinimaxATE.Learnability


open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace MinimaxATE.Learnability

variable {X : Type*} [MeasurableSpace X]

theorem dr_outcome_support (D : Study X) (hY : OutcomesInUnit D) :
    ∀ᵐ x ∂((D : Measure (FullData X)).map Prod.fst),
      ∀ᵐ z ∂condDistrib ypair Prod.fst (D : Measure (FullData X)) x,
        z.1 ∈ Icc (0 : ℝ) 1 ∧ z.2 ∈ Icc (0 : ℝ) 1 := by
  let μ : Measure (FullData X) := D
  have he : (μ.map Prod.fst) ⊗ₘ condDistrib ypair Prod.fst μ =
      μ.map (fun w : FullData X => (w.1, ypair w)) := compProd_map_condDistrib (μ := μ) (Y := ypair) (X := Prod.fst) measurable_snd.snd.aemeasurable
  refine Measure.ae_ae_of_ae_compProd (μ := μ.map Prod.fst) (κ := condDistrib ypair Prod.fst μ)
    (p := fun w => w.2.1 ∈ Icc (0 : ℝ) 1 ∧ w.2.2 ∈ Icc (0 : ℝ) 1) ?_
  rw [he]
  refine (ae_map_iff (measurable_fst.prodMk measurable_snd.snd).aemeasurable ?_).mpr hY
  exact (measurableSet_Icc.preimage measurable_snd.fst).inter
    (measurableSet_Icc.preimage measurable_snd.snd)

private theorem dr_integral_bool {Z : Type*} [MeasurableSpace Z]
    (k : Measure Bool) (l : Measure Z) [IsProbabilityMeasure k] [IsFiniteMeasure l]
    (f : Bool × Z → ℝ) (hf : Integrable f (k.prod l)) :
    (∫ bz, f bz ∂k.prod l) =
      k.real {true} * (∫ z, f (true,z) ∂l) + (1 - k.real {true}) * (∫ z, f (false,z) ∂l) := by
  have hc : ({true} : Set Bool)ᶜ = {false} := by ext b; cases b <;> simp
  rw [integral_prod f hf, integral_fintype hf.integral_prod_left, Fintype.univ_bool]
  have hc' : k.real {false} = 1 - k.real {true} := by
    rw [← hc, measureReal_compl (measurableSet_singleton true), probReal_univ]
  rw [Finset.sum_insert (by decide : true ∉ ({false} : Finset Bool)), Finset.sum_singleton]
  simp only [smul_eq_mul, hc']

private theorem dr_arm_integrability (l : Measure (ℝ × ℝ)) [IsFiniteMeasure l]
    (h : ∀ᵐ z ∂l, z.1 ∈ Icc (0 : ℝ) 1 ∧ z.2 ∈ Icc (0 : ℝ) 1) :
    Integrable Prod.fst l ∧ Integrable Prod.snd l := by
  constructor
  · refine Integrable.of_bound measurable_fst.aestronglyMeasurable 1 ?_
    filter_upwards [h] with z hz
    simpa [Real.norm_eq_abs, abs_of_nonneg hz.1.1] using hz.1.2
  · refine Integrable.of_bound measurable_snd.aestronglyMeasurable 1 ?_
    filter_upwards [h] with z hz
    simpa [Real.norm_eq_abs, abs_of_nonneg hz.2.1] using hz.2.2

private theorem dr_integral_score {x : X} (k : Measure Bool) (l : Measure (ℝ × ℝ))
    [IsProbabilityMeasure k] [IsProbabilityMeasure l]
    (q a b : X → ℝ)
    (hy : ∀ᵐ z ∂l, z.1 ∈ Icc (0 : ℝ) 1 ∧ z.2 ∈ Icc (0 : ℝ) 1)
    (hi : Integrable (fun z : Bool × ℝ × ℝ => drScore q a b (observe (x,z))) (k.prod l)) :
    (∫ z : Bool × ℝ × ℝ, drScore q a b (observe (x,z)) ∂k.prod l) =
      populationDR (k.real {true}) (∫ z, z.1 ∂l) (∫ z, z.2 ∂l) (q x) (a x) (b x) := by
  obtain ⟨hl, hr⟩ := dr_arm_integrability l hy
  rw [dr_integral_bool k l _ hi]
  have hTrue (z : ℝ × ℝ) : drScore q a b (observe (x, true, z)) =
      (b x - a x) + (z.2 - b x) / q x := by simp [drScore, observe, yObs]
  have hFalse (z : ℝ × ℝ) : drScore q a b (observe (x, false, z)) =
      (b x - a x) - (z.1 - a x) / (1 - q x) := by simp [drScore, observe, yObs]
  simp_rw [hTrue, hFalse]
  have hr' : Integrable (fun z : ℝ × ℝ => z.2 - b x) l := hr.sub (integrable_const _)
  have hl' : Integrable (fun z : ℝ × ℝ => z.1 - a x) l := hl.sub (integrable_const _)
  rw [integral_add (f := fun _ => b x - a x) (integrable_const _) (hr'.div_const _),
      integral_sub (f := fun _ => b x - a x) (integrable_const _) (hl'.div_const _)]
  rw [integral_div, integral_div]
  rw [integral_sub (f := fun z : ℝ × ℝ => z.2) (g := fun _ => b x) hr (integrable_const _),
      integral_sub (f := fun z : ℝ × ℝ => z.1) (g := fun _ => a x) hl (integrable_const _)]
  simp only [integral_const, probReal_univ, one_smul]
  unfold populationDR
  ring

theorem dr_score_integrable (D : Study X) (c : ℝ) (hc : 0 < c)
    (hY : OutcomesInUnit D) (q a b : X → ℝ)
    (hq : Measurable q) (ha : Measurable a) (hb : Measurable b)
    (hqr : ∀ x, q x ∈ Icc c (1-c)) (har : ∀ x, a x ∈ Icc (0 : ℝ) 1)
    (hbr : ∀ x, b x ∈ Icc (0 : ℝ) 1) :
    Integrable (fun w => drScore q a b (observe w)) (D : Measure (FullData X)) := by
  have ht : Measurable (tInd (X := X)) := Measurable.ite
    ((measurableSet_singleton true).preimage measurable_snd.fst) measurable_const measurable_const
  have hy : Measurable (yObs (X := X)) := Measurable.ite
    ((measurableSet_singleton true).preimage measurable_snd.fst) measurable_snd.snd.snd measurable_snd.snd.fst
  have meas : Measurable (fun w : FullData X => drScore q a b (observe w)) := by
    change Measurable (fun w : FullData X =>
      b w.1 - a w.1 + tInd w * (yObs w - b w.1) / q w.1 -
      (1 - tInd w) * (yObs w - a w.1) / (1 - q w.1))
    have hq' := hq.comp (measurable_fst : Measurable (Prod.fst : FullData X → X))
    have ha' := ha.comp (measurable_fst : Measurable (Prod.fst : FullData X → X))
    have hb' := hb.comp (measurable_fst : Measurable (Prod.fst : FullData X → X))
    fun_prop
  refine Integrable.of_bound meas.aestronglyMeasurable (1 + 1 / c) ?_
  filter_upwards [hY] with w hw
  have hdiff : ∀ u v : ℝ, u ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 → |u - v| ≤ 1 :=
    fun u v hu hv => abs_le.mpr ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩
  have hD := hdiff _ _ (hbr w.1) (har w.1)
  have he (d z m : ℝ) (hd : c ≤ d) (hz : z ∈ Icc (0 : ℝ) 1) (hm : m ∈ Icc (0 : ℝ) 1) :
      |(z-m)/d| ≤ 1/c := by
    rw [abs_div, abs_of_pos (hc.trans_le hd)]
    exact (div_le_div_of_nonneg_right (hdiff z m hz hm) (hc.le.trans hd)).trans
      (div_le_div_of_nonneg_left zero_le_one hc hd)
  rw [Real.norm_eq_abs]
  have hqc : c ≤ 1 - q w.1 := by linarith [(hqr w.1).2]
  cases h : w.2.1
  · have hh := he (1 - q w.1) w.2.2.1 (a w.1) hqc hw.1 (har w.1)
    simp only [drScore, observe, yObs, h, Bool.false_eq_true, if_false, zero_mul,
      zero_div, add_zero, sub_zero, one_mul]
    exact (abs_sub _ _).trans (add_le_add hD hh)
  · have hh := he (q w.1) w.2.2.2 (b w.1) (hqr w.1).1 hw.2 (hbr w.1)
    simp only [drScore, observe, yObs, h, if_true, one_mul, sub_self, zero_mul, zero_div, sub_zero]
    exact (abs_add_le ..).trans (add_le_add hD hh)

theorem dr_expected_score_kernel (D : Study X) (hY : OutcomesInUnit D) (hU : Unconfounded D)
    (q a b : X → ℝ) (hI : Integrable (fun w => drScore q a b (observe w)) (D : Measure (FullData X))) :
    (∫ w, drScore q a b (observe w) ∂(D : Measure (FullData X))) =
      ∫ x, populationDR ((condDistrib tx Prod.fst (D : Measure (FullData X)) x).real {true})
        (kernelArmMean D false x) (kernelArmMean D true x) (q x) (a x) (b x)
        ∂((D : Measure (FullData X)).map Prod.fst) := by
  let μ : Measure (FullData X) := D
  let k := condDistrib tx Prod.fst μ
  let l := condDistrib ypair Prod.fst μ
  let f : FullData X → ℝ := fun w => drScore q a b (observe w)
  have H : μ = (μ.map Prod.fst) ⊗ₘ (k ×ₖ l) := dr_joint_factor D hU
  have hf : Integrable f ((μ.map Prod.fst) ⊗ₘ (k ×ₖ l)) := H ▸ hI
  change (∫ w, f w ∂μ) = _
  conv_lhs => rw [H, Measure.integral_compProd hf]
  have hsections := ((Measure.integrable_compProd_iff hf.1).mp hf).1
  apply integral_congr_ae
  filter_upwards [dr_outcome_support D hY, hsections] with x hx hfx
  rw [Kernel.prod_apply] at hfx ⊢
  exact dr_integral_score (k x) (l x) q a b hx hfx

theorem dr_ate_kernel (D : Study X) (hY : OutcomesInUnit D) :
    ate D = ∫ w, (kernelArmMean D true w.1 - kernelArmMean D false w.1)
      ∂(D : Measure (FullData X)) := by
  let μ : Measure (FullData X) := D
  let f : ℝ × ℝ → ℝ := fun z => z.2 - z.1
  have hf : Measurable f := measurable_snd.sub measurable_fst
  have hI : Integrable (fun w : FullData X => f (ypair w)) μ := by
    refine Integrable.of_bound (hf.comp measurable_snd.snd).aestronglyMeasurable 1 ?_
    filter_upwards [hY] with w hw
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hw.1.2, hw.2.1], by linarith [hw.1.1, hw.2.2]⟩
  have hc := condExp_ae_eq_integral_condDistrib (μ := μ) (X := Prod.fst) (Y := ypair)
    measurable_fst measurable_snd.snd.aemeasurable hf.stronglyMeasurable hI
  calc
    ate D = ∫ w, condExp (sigmaX X) μ (fun w => f (ypair w)) w ∂μ :=
      (integral_condExp (hm := measurable_fst.comap_le)).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hc, ae_of_ae_map measurable_fst.aemeasurable (dr_outcome_support D hY)]
        with w hw hy
      obtain ⟨h0,h1⟩ := dr_arm_integrability
        (condDistrib ypair Prod.fst μ w.1) hy
      rw [hw]
      exact integral_sub (f := fun z : ℝ × ℝ => z.2) (g := fun z => z.1) h1 h0

theorem dr_kernel_mean_measurable (D : Study X) (b : Bool) : Measurable (kernelArmMean D b) := by
  have hf : StronglyMeasurable (outArm b) := by
    cases b
    · exact measurable_fst.stronglyMeasurable
    · exact measurable_snd.stronglyMeasurable
  exact ((hf.comp_measurable measurable_snd).integral_condDistrib (μ := (D : Measure (FullData X))) (Y := ypair) (X := Prod.fst)).measurable

theorem dr_kernel_mean_range (D : Study X) (hY : OutcomesInUnit D) (b : Bool) :
    ∀ᵐ w ∂(D : Measure (FullData X)), kernelArmMean D b w.1 ∈ Icc (0 : ℝ) 1 := by
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable (dr_outcome_support D hY)] with w hw
  obtain ⟨h0,h1⟩ := dr_arm_integrability _ hw
  have hb : ∀ᵐ z ∂condDistrib ypair Prod.fst (D : Measure (FullData X)) w.1,
      outArm b z ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [hw] with z hz
    cases b <;> simp [outArm, hz.1, hz.2]
  have hi : Integrable (outArm b) (condDistrib ypair Prod.fst (D : Measure (FullData X)) w.1) := by
    cases b
    · exact h0
    · exact h1
  refine ⟨integral_nonneg_of_ae (hb.mono fun _ hz => hz.1), ?_⟩
  simpa only [integral_const, probReal_univ, one_smul] using
    (integral_mono_ae hi (integrable_const (1 : ℝ)) (hb.mono fun _ hz => hz.2))

end MinimaxATE.Learnability

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace MinimaxATE.Learnability

end MinimaxATE.Learnability

open MinimaxATE.Learnability

theorem solution {X : Type*} [MeasurableSpace X] (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1 / 2)
    (D : Study X) (hY : OutcomesInUnit D) (hU : Unconfounded D) (hO : Overlap c D)
    (p m₀ m₁ : X → ℝ) (hR : Realizes D p m₀ m₁)
    (pH m₀H m₁H : X → ℝ) (hpH : Measurable pH) (hm₀H : Measurable m₀H) (hm₁H : Measurable m₁H)
    (hpHr : ∀ x, pH x ∈ Set.Icc c (1 - c)) (hm₀Hr : ∀ x, m₀H x ∈ Set.Icc (0 : ℝ) 1)
    (hm₁Hr : ∀ x, m₁H x ∈ Set.Icc (0 : ℝ) 1) :
    (∫ ω, drScore pH m₀H m₁H (observe ω) ∂(D : Measure (FullData X))) - ate D =
        ∫ ω, (p ω.1 - pH ω.1) *
            ((m₁ ω.1 - m₁H ω.1) / pH ω.1 + (m₀ ω.1 - m₀H ω.1) / (1 - pH ω.1))
          ∂(D : Measure (FullData X)) ∧
      |(∫ ω, drScore pH m₀H m₁H (observe ω) ∂(D : Measure (FullData X))) - ate D| ≤
        (1 / c) * ((∫ ω, |p ω.1 - pH ω.1| * |m₀ ω.1 - m₀H ω.1| ∂(D : Measure (FullData X))) +
          ∫ ω, |p ω.1 - pH ω.1| * |m₁ ω.1 - m₁H ω.1| ∂(D : Measure (FullData X))) := by

  let μ : Measure (FullData X) := D
  let pk : X → ℝ := fun x => (condDistrib tx Prod.fst μ x).real {true}
  let l0 := kernelArmMean D false
  let l1 := kernelArmMean D true
  let PP : FullData X → ℝ := fun w => p w.1
  let M0 : FullData X → ℝ := fun w => m₀ w.1
  let M1 : FullData X → ℝ := fun w => m₁ w.1
  let Q : FullData X → ℝ := fun w => pH w.1
  let A : FullData X → ℝ := fun w => m₀H w.1
  let B : FullData X → ℝ := fun w => m₁H w.1
  have hpv : PP =ᵐ[μ] fun w => pk w.1 :=
    Filter.EventuallyEq.trans hR.1 (dr_propensity_kernel D)
  have hmv := ae_of_ae_map measurable_fst.aemeasurable
    (dr_realized_arm D c hc0 hY hU hO p m₀ m₁ hR)
  have hm0v : M0 =ᵐ[μ] fun w => l0 w.1 := hmv.mono fun _ hw => hw.1
  have hm1v : M1 =ᵐ[μ] fun w => l1 w.1 := hmv.mono fun _ hw => hw.2
  have hpk : Measurable pk := (Kernel.measurable_coe _ (measurableSet_singleton true)).ennreal_toReal
  have hl0 : Measurable l0 := dr_kernel_mean_measurable D false
  have hl1 : Measurable l1 := dr_kernel_mean_measurable D true
  have hsm (f : X → ℝ) (hf : Measurable f) :
      AEStronglyMeasurable (fun w : FullData X => f w.1) μ := (hf.comp measurable_fst).aestronglyMeasurable
  have hpam := (hsm pk hpk).congr hpv.symm
  have hm0am := (hsm l0 hl0).congr hm0v.symm
  have hm1am := (hsm l1 hl1).congr hm1v.symm
  have hqam : AEStronglyMeasurable Q μ := hsm pH hpH
  have haam : AEStronglyMeasurable A μ := hsm m₀H hm₀H
  have hbam : AEStronglyMeasurable B μ := hsm m₁H hm₁H
  have hpr : ∀ᵐ w ∂μ, PP w ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [hO, hR.1] with w hw he
    change c ≤ propensityAtX D w ∧ propensityAtX D w ≤ 1 - c at hw
    change p w.1 = propensityAtX D w at he
    change p w.1 ∈ Icc (0 : ℝ) 1
    rw [he]
    exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have hm0r : ∀ᵐ w ∂μ, M0 w ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [hm0v, dr_kernel_mean_range D hY false] with w he hw
    rwa [he]
  have hm1r : ∀ᵐ w ∂μ, M1 w ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [hm1v, dr_kernel_mean_range D hY true] with w he hw
    rwa [he]
  have hqr : ∀ w, Q w ∈ Icc (0 : ℝ) 1 :=
    fun w => ⟨by linarith [(hpHr w.1).1], by linarith [(hpHr w.1).2]⟩
  have hdiff : ∀ u v : ℝ, u ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 → |u - v| ≤ 1 :=
    fun u v hu hv => abs_le.mpr ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩
  have hErr (M N : FullData X → ℝ) (hm : AEStronglyMeasurable M μ) (hn : AEStronglyMeasurable N μ)
      (hmr : ∀ᵐ w ∂μ, M w ∈ Icc (0 : ℝ) 1) (hnr : ∀ w, N w ∈ Icc (0 : ℝ) 1) :
      Integrable (fun w => |PP w - Q w| * |M w - N w|) μ := by
    have hpa : AEMeasurable (fun w => |PP w - Q w|) μ :=
      continuous_abs.measurable.comp_aemeasurable (hpam.aemeasurable.sub hqam.aemeasurable)
    have hma : AEMeasurable (fun w => |M w - N w|) μ :=
      continuous_abs.measurable.comp_aemeasurable (hm.aemeasurable.sub hn.aemeasurable)
    exact Integrable.of_bound (hpa.mul hma).aestronglyMeasurable 1 (by
      filter_upwards [hpr, hmr] with w hp hm
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
      exact mul_le_one₀ (hdiff _ _ hp (hqr w)) (abs_nonneg _) (hdiff _ _ hm (hnr w)))
  have h0 := hErr M0 A hm0am haam hm0r (fun w => hm₀Hr w.1)
  have h1 := hErr M1 B hm1am hbam hm1r (fun w => hm₁Hr w.1)
  have hAint : Integrable (fun w => M1 w - M0 w) μ := by
    refine Integrable.of_bound (hm1am.sub hm0am) 1 ?_
    filter_upwards [hm0r, hm1r] with w hw0 hw1
    rw [Real.norm_eq_abs]
    exact hdiff _ _ hw1 hw0
  have hDint : Integrable (fun w => populationDR (PP w) (M0 w) (M1 w) (Q w) (A w) (B w)) μ := by
    have hmeas : AEStronglyMeasurable
        (fun w => populationDR (PP w) (M0 w) (M1 w) (Q w) (A w) (B w)) μ := by
      apply AEMeasurable.aestronglyMeasurable
      unfold populationDR
      exact ((hbam.aemeasurable.sub haam.aemeasurable).add
        ((hpam.aemeasurable.mul (hm1am.aemeasurable.sub hbam.aemeasurable)).div hqam.aemeasurable)).sub
          (((aemeasurable_const.sub hpam.aemeasurable).mul
            (hm0am.aemeasurable.sub haam.aemeasurable)).div (aemeasurable_const.sub hqam.aemeasurable))
    refine Integrable.of_bound hmeas (1 + 1 / c + 1 / c) ?_
    filter_upwards [hpr, hm0r, hm1r] with w hwp hwm0 hwm1
    have hq1 : c ≤ 1 - Q w := by linarith [(hpHr w.1).2]
    have hterm (v u m d : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1)
        (hm : m ∈ Icc (0 : ℝ) 1) (hd : c ≤ d) : |v * (u-m)/d| ≤ 1/c := by
      rw [abs_div, abs_of_pos (hc0.trans_le hd), abs_mul, abs_of_nonneg hv.1]
      exact (div_le_div_of_nonneg_right
        (mul_le_one₀ hv.2 (abs_nonneg _) (hdiff _ _ hu hm)) (hc0.le.trans hd)).trans
        (div_le_div_of_nonneg_left zero_le_one hc0 hd)
    rw [Real.norm_eq_abs, populationDR]
    apply (abs_sub _ _).trans
    apply add_le_add
    · exact (abs_add_le ..).trans (add_le_add (hdiff _ _ (hm₁Hr w.1) (hm₀Hr w.1))
        (hterm _ _ _ _ hwp hwm1 (hm₁Hr w.1) (hpHr w.1).1))
    · exact hterm _ _ _ _ ⟨by linarith [hwp.2], by linarith [hwp.1]⟩ hwm0 (hm₀Hr w.1) hq1
  have hFit : ∀ᵐ w ∂μ, c ≤ Q w ∧ c ≤ 1 - Q w :=
    Filter.Eventually.of_forall fun w => ⟨(hpHr w.1).1, by linarith [(hpHr w.1).2]⟩
  have hS : (∫ w, drScore pH m₀H m₁H (observe w) ∂μ) =
      ∫ w, populationDR (PP w) (M0 w) (M1 w) (Q w) (A w) (B w) ∂μ := by
    rw [dr_expected_score_kernel D hY hU pH m₀H m₁H
      (dr_score_integrable D c hc0 hY pH m₀H m₁H hpH hm₀H hm₁H hpHr hm₀Hr hm₁Hr)]
    have hM : Measurable (fun x => populationDR (pk x) (l0 x) (l1 x) (pH x) (m₀H x) (m₁H x)) := by
      unfold populationDR
      fun_prop
    rw [integral_map measurable_fst.aemeasurable hM.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [hpv, hm0v, hm1v] with w hw hw0 hw1
    change populationDR (pk w.1) (l0 w.1) (l1 w.1) (Q w) (A w) (B w) = _
    rw [hw, hw0, hw1]
  have hT : ate D = ∫ w, (M1 w - M0 w) ∂μ := by
    rw [dr_ate_kernel D hY]
    apply integral_congr_ae
    filter_upwards [hm0v, hm1v] with w hw0 hw1
    change l1 w.1 - l0 w.1 = M1 w - M0 w
    rw [hw0, hw1]
  change ((∫ w, drScore pH m₀H m₁H (observe w) ∂μ) - ate D = _) ∧ _
  rw [hS, hT]
  constructor
  · rw [← integral_sub hDint hAint]
    apply integral_congr_ae
    filter_upwards [hFit] with w hw
    exact dr_algebra _ _ _ _ _ _ (hc0.trans_le hw.1).ne' (hc0.trans_le hw.2).ne'
  · exact dr_integral_bound PP M0 M1 Q A B c hc0 hFit h0 h1 hDint hAint


#print axioms solution

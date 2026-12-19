-- Prove2me | solution 1 for PriorAgnosticAgg.linear_pool_BO_general_eq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T01:12:36.257748+00:00
-- url     : https://prove2.me/submissions/3592ae0e-66e7-4cf7-8c9a-8bc73889204d

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret
import Theorems.hex_cb.hex_c1.Thm_PriorAgnosticAgg_lemma_2_1
import Theorems.hex_0b.hex_e3.Thm_PriorAgnosticAgg_corollary_4_2
import Theorems.hex_9c.hex_54.Thm_PriorAgnosticAgg_binRegret_le_Reg_CI_BO

universe u
namespace PriorAgnosticAgg
open MeasureTheory Set

namespace Instance
variable (I : Instance.{u})

lemma theta_mem (p : Bool × I.S₁ × I.S₂) : I.theta p ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨h0, h12, h1⟩ := I.hθ
  unfold theta stateVal; split_ifs <;> constructor <;> linarith

lemma measurable_theta : Measurable I.theta := by
  unfold theta stateVal
  exact (Measurable.of_discrete (f := fun b : Bool => if b then I.θ₂ else I.θ₁)).comp measurable_fst

lemma integrable_theta : Integrable I.theta I.law :=
  Integrable.of_bound I.measurable_theta.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun p => by
      have := I.theta_mem p; rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [this.1, this.2])

lemma sigma₁_le : I.sigma₁ ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂)) :=
  (measurable_fst.comp measurable_snd).comap_le
lemma sigma₂_le : I.sigma₂ ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂)) :=
  (measurable_snd.comp measurable_snd).comap_le
lemma sigma₁₂_le : I.sigma₁₂ ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂)) :=
  measurable_snd.comap_le
lemma sigma₁_le_sigma₁₂ : I.sigma₁ ≤ I.sigma₁₂ := by
  show MeasurableSpace.comap ((fun q : I.S₁ × I.S₂ => q.1) ∘ (fun p : Bool × I.S₁ × I.S₂ => p.2)) _ ≤ _
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono measurable_fst.comap_le
lemma sigma₂_le_sigma₁₂ : I.sigma₂ ≤ I.sigma₁₂ := by
  show MeasurableSpace.comap ((fun q : I.S₁ × I.S₂ => q.2) ∘ (fun p : Bool × I.S₁ × I.S₂ => p.2)) _ ≤ _
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono measurable_snd.comap_le

/-- conditional expectations of `θ` lie in `[0,1]` a.e. -/
lemma condExp_theta_mem (m : MeasurableSpace (Bool × I.S₁ × I.S₂))
    (hm : m ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂))) :
    ∀ᵐ p ∂I.law, condExp m I.law I.theta p ∈ Set.Icc (0:ℝ) 1 := by
  have h0 : 0 ≤ᵐ[I.law] condExp m I.law I.theta :=
    condExp_nonneg (Filter.Eventually.of_forall fun p => (I.theta_mem p).1)
  have h1 : condExp m I.law I.theta ≤ᵐ[I.law] condExp m I.law (fun _ => (1:ℝ)) :=
    condExp_mono I.integrable_theta (integrable_const _)
      (Filter.Eventually.of_forall fun p => (I.theta_mem p).2)
  rw [condExp_const (μ := I.law) hm] at h1
  filter_upwards [h0, h1] with p hp0 hp1 using ⟨hp0, hp1⟩


/-- conditional expectations of `[0,1]`-valued measurable functions lie in `[0,1]` a.e. -/
lemma condExp_mem_Icc (m : MeasurableSpace (Bool × I.S₁ × I.S₂))
    (hm : m ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂)))
    (g : Bool × I.S₁ × I.S₂ → ℝ)
    (hgm : @Measurable _ _ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂)) _ g) (hg : ∀ p, g p ∈ Icc (0:ℝ) 1) :
    ∀ᵐ p ∂I.law, condExp m I.law g p ∈ Icc (0:ℝ) 1 := by
  have hgi : Integrable g I.law := Integrable.of_bound hgm.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [(hg p).1, (hg p).2])
  have h0 : 0 ≤ᵐ[I.law] condExp m I.law g :=
    condExp_nonneg (Filter.Eventually.of_forall fun p => (hg p).1)
  have h1 : condExp m I.law g ≤ᵐ[I.law] condExp m I.law (fun _ => (1:ℝ)) :=
    condExp_mono hgi (integrable_const _) (Filter.Eventually.of_forall fun p => (hg p).2)
  rw [condExp_const (μ := I.law) hm] at h1
  filter_upwards [h0, h1] with p hp0 hp1 using ⟨hp0, hp1⟩

/-- the event `θ = θ₂` -/
def highSet : Set (Bool × I.S₁ × I.S₂) := {p | p.1 = true}

lemma measurableSet_highSet : MeasurableSet I.highSet :=
  measurable_fst (measurableSet_singleton true)

lemma highInd_eq : I.highInd = I.highSet.indicator 1 := by
  funext p; unfold highInd highSet; by_cases h : p.1 = true <;> simp [h]

lemma measurable_highInd : Measurable I.highInd := by
  rw [highInd_eq]; exact measurable_one.indicator I.measurableSet_highSet

lemma highInd_mem (p : Bool × I.S₁ × I.S₂) : I.highInd p ∈ Icc (0:ℝ) 1 := by
  unfold highInd; split_ifs <;> norm_num

lemma integrable_highInd : Integrable I.highInd I.law :=
  Integrable.of_bound I.measurable_highInd.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [(I.highInd_mem p).1, (I.highInd_mem p).2])


lemma theta_eq : I.theta = fun p => I.θ₁ + (I.θ₂ - I.θ₁) * I.highInd p := by
  funext p; unfold theta stateVal highInd; split_ifs <;> ring

lemma condExp_theta (m : MeasurableSpace (Bool × I.S₁ × I.S₂))
    (hm : m ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂))) :
    condExp m I.law I.theta =ᵐ[I.law]
      fun p => I.θ₁ + (I.θ₂ - I.θ₁) * condExp m I.law I.highInd p := by
  rw [theta_eq]
  have e1 := condExp_add (m := m) (μ := I.law) (integrable_const I.θ₁)
    (I.integrable_highInd.const_mul (I.θ₂ - I.θ₁))
  have e2 := condExp_smul (m := m) (μ := I.law) (I.θ₂ - I.θ₁) I.highInd
  rw [condExp_const hm] at e1
  filter_upwards [e1, e2] with p hp1 hp2
  have : (fun p => I.θ₁ + (I.θ₂ - I.θ₁) * I.highInd p)
      = (fun _ => I.θ₁) + (fun p => (I.θ₂ - I.θ₁) * I.highInd p) := rfl
  rw [this, hp1]
  have : (fun p => (I.θ₂ - I.θ₁) * I.highInd p) = (I.θ₂ - I.θ₁) • I.highInd := rfl
  simp only [Pi.add_apply, this, hp2, Pi.smul_apply, smul_eq_mul]


lemma bdd_of_mem {f : Bool × I.S₁ × I.S₂ → ℝ} (h : ∀ᵐ p ∂I.law, f p ∈ Icc (0:ℝ) 1) :
    ∀ᵐ p ∂I.law, ‖f p‖ ≤ 1 := by
  filter_upwards [h] with p hp
  rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hp.1, hp.2]

lemma int_of_mem {f : Bool × I.S₁ × I.S₂ → ℝ} (hf : AEStronglyMeasurable f I.law)
    (h : ∀ᵐ p ∂I.law, f p ∈ Icc (0:ℝ) 1) : Integrable f I.law :=
  Integrable.of_bound hf 1 (I.bdd_of_mem h)

/-- pulling a bounded `m`-measurable factor out of `E[θ | m]` under the integral -/
lemma int_mul_condExp (m : MeasurableSpace (Bool × I.S₁ × I.S₂))
    (hm : m ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂)))
    (h : Bool × I.S₁ × I.S₂ → ℝ) (hh : StronglyMeasurable[m] h)
    (hb : ∀ᵐ p ∂I.law, h p ∈ Icc (0:ℝ) 1) :
    ∫ p, h p * condExp m I.law I.theta p ∂I.law = ∫ p, h p * I.theta p ∂I.law := by
  have e := condExp_stronglyMeasurable_mul_of_bound hm hh I.integrable_theta 1 (I.bdd_of_mem hb)
  calc ∫ p, h p * condExp m I.law I.theta p ∂I.law
      = ∫ p, condExp m I.law (h * I.theta) p ∂I.law := integral_congr_ae e.symm
    _ = ∫ p, (h * I.theta) p ∂I.law := integral_condExp hm
    _ = ∫ p, h p * I.theta p ∂I.law := rfl

lemma condExp_sm (m : MeasurableSpace (Bool × I.S₁ × I.S₂)) (hm : m ≤ I.sigma₁₂) :
    StronglyMeasurable[I.sigma₁₂] (condExp m I.law I.theta) :=
  stronglyMeasurable_condExp.mono hm

/-- `E[(E[θ|m] − E[θ|s])²] = E[E[θ|s]²] − E[E[θ|m]²]` for `m ⊆ σ(s₁,s₂)`. -/
lemma int_sq_diff (m : MeasurableSpace (Bool × I.S₁ × I.S₂)) (hm : m ≤ I.sigma₁₂) :
    ∫ p, (condExp m I.law I.theta p - I.bayes p) ^ 2 ∂I.law =
      ∫ p, I.bayes p ^ 2 ∂I.law - ∫ p, condExp m I.law I.theta p ^ 2 ∂I.law := by
  have hm0 := hm.trans I.sigma₁₂_le
  let _ : MeasurableSpace (Bool × I.S₁ × I.S₂) := Prod.instMeasurableSpace
  set r := condExp m I.law I.theta with hr
  set b := I.bayes with hbdef
  have hrm : ∀ᵐ p ∂I.law, r p ∈ Icc (0:ℝ) 1 := I.condExp_theta_mem m hm0
  have hbm : ∀ᵐ p ∂I.law, b p ∈ Icc (0:ℝ) 1 := I.condExp_theta_mem _ I.sigma₁₂_le
  have rsm : StronglyMeasurable[I.sigma₁₂] r := I.condExp_sm m hm
  have rsm' : StronglyMeasurable[m] r := stronglyMeasurable_condExp
  have bsm : StronglyMeasurable[I.sigma₁₂] b := stronglyMeasurable_condExp
  have rae : AEStronglyMeasurable r I.law := (rsm.mono I.sigma₁₂_le).aestronglyMeasurable
  have bae : AEStronglyMeasurable b I.law := (bsm.mono I.sigma₁₂_le).aestronglyMeasurable
  have prod_mem : ∀ {f g : Bool × I.S₁ × I.S₂ → ℝ}, (∀ᵐ p ∂I.law, f p ∈ Icc (0:ℝ) 1) →
      (∀ᵐ p ∂I.law, g p ∈ Icc (0:ℝ) 1) → ∀ᵐ p ∂I.law, f p * g p ∈ Icc (0:ℝ) 1 := by
    intro f g hf hg
    filter_upwards [hf, hg] with p h1 h2
    exact ⟨mul_nonneg h1.1 h2.1, by nlinarith [h1.1, h1.2, h2.1, h2.2]⟩
  have irr : Integrable (fun p => r p * r p) I.law := I.int_of_mem (rae.mul rae) (prod_mem hrm hrm)
  have irb : Integrable (fun p => r p * b p) I.law := I.int_of_mem (rae.mul bae) (prod_mem hrm hbm)
  have ibb : Integrable (fun p => b p * b p) I.law := I.int_of_mem (bae.mul bae) (prod_mem hbm hbm)
  -- ∫ r b = ∫ r θ = ∫ r r
  have e1 : ∫ p, r p * b p ∂I.law = ∫ p, r p * I.theta p ∂I.law :=
    I.int_mul_condExp _ I.sigma₁₂_le r rsm hrm
  have e2 : ∫ p, r p * r p ∂I.law = ∫ p, r p * I.theta p ∂I.law :=
    I.int_mul_condExp m hm0 r rsm' hrm
  have hsq : ∀ p, (r p - b p) ^ 2 = (b p * b p - r p * r p) + 2 * (r p * r p - r p * b p) := by
    intro p; ring
  simp_rw [hsq]
  have i0 : ∫ p, (b p * b p - r p * r p + 2 * (r p * r p - r p * b p)) ∂I.law
      = ∫ p, (b p * b p - r p * r p) ∂I.law + ∫ p, 2 * (r p * r p - r p * b p) ∂I.law :=
    integral_add (ibb.sub irr) ((irr.sub irb).const_mul 2)
  have i1 : ∫ p, (b p * b p - r p * r p) ∂I.law = ∫ p, b p * b p ∂I.law - ∫ p, r p * r p ∂I.law :=
    integral_sub ibb irr
  have i2 : ∫ p, 2 * (r p * r p - r p * b p) ∂I.law
      = 2 * (∫ p, r p * r p ∂I.law - ∫ p, r p * b p ∂I.law) := by
    rw [integral_const_mul]; congr 1; exact integral_sub irr irb
  rw [i0, i1, i2, e1, ← e2]
  simp only [sq]; ring

lemma bayes_eq_of_hi (m : MeasurableSpace (Bool × I.S₁ × I.S₂))
    (hm : m ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂)))
    (h : condExp I.sigma₁₂ I.law I.highInd =ᵐ[I.law] condExp m I.law I.highInd) :
    I.bayes =ᵐ[I.law] condExp m I.law I.theta := by
  filter_upwards [I.condExp_theta _ I.sigma₁₂_le, I.condExp_theta m hm, h] with p h1 h2 h3
  unfold bayes; rw [h1, h2, h3]

lemma measurable_report₁ : Measurable I.report₁ :=
  (stronglyMeasurable_condExp.mono I.sigma₁_le).measurable
lemma measurable_report₂ : Measurable I.report₂ :=
  (stronglyMeasurable_condExp.mono I.sigma₂_le).measurable


/-- Jensen for `[0,1]`-valued functions: `(∫ f)² ≤ ∫ f²`. -/
lemma sq_integral_le (f : Bool × I.S₁ × I.S₂ → ℝ) (hf : AEStronglyMeasurable f I.law)
    (h : ∀ᵐ p ∂I.law, f p ∈ Icc (0:ℝ) 1) :
    (∫ p, f p ∂I.law) ^ 2 ≤ ∫ p, f p ^ 2 ∂I.law := by
  have hi : Integrable f I.law := I.int_of_mem hf h
  have hi2 : Integrable (fun p => f p ^ 2) I.law := I.int_of_mem (hf.pow 2) (by
    filter_upwards [h] with p hp
    exact ⟨sq_nonneg _, by nlinarith [hp.1, hp.2]⟩)
  set c := ∫ p, f p ∂I.law with hc
  have h0 : 0 ≤ ∫ p, (f p - c) ^ 2 ∂I.law := integral_nonneg fun _ => sq_nonneg _
  have hsq : ∀ p, (f p - c) ^ 2 = f p ^ 2 - (2 * c) * f p + c ^ 2 := fun p => by ring
  simp_rw [hsq] at h0
  have a1 : ∫ p, (f p ^ 2 - 2 * c * f p + c ^ 2) ∂I.law
      = ∫ p, (f p ^ 2 - 2 * c * f p) ∂I.law + ∫ _p, c ^ 2 ∂I.law :=
    integral_add (hi2.sub (hi.const_mul _)) (integrable_const _)
  have a2 : ∫ p, (f p ^ 2 - 2 * c * f p) ∂I.law
      = ∫ p, f p ^ 2 ∂I.law - ∫ p, 2 * c * f p ∂I.law :=
    integral_sub hi2 (hi.const_mul _)
  rw [a1, a2, integral_const_mul, integral_const] at h0
  simp only [probReal_univ, smul_eq_mul, one_mul] at h0
  rw [← hc] at h0
  nlinarith

/-- The mean squared distance between a coarser forecast `E[θ | m]` and the Bayes forecast is at
most `1/4`. -/
lemma sq_dist_bayes_le (m : MeasurableSpace (Bool × I.S₁ × I.S₂)) (hm : m ≤ I.sigma₁₂) :
    ∫ p, (condExp m I.law I.theta p - I.bayes p) ^ 2 ∂I.law ≤ 1 / 4 := by
  have hm0 := hm.trans I.sigma₁₂_le
  let _ : MeasurableSpace (Bool × I.S₁ × I.S₂) := Prod.instMeasurableSpace
  rw [I.int_sq_diff m hm]
  have hrm : ∀ᵐ p ∂I.law, condExp m I.law I.theta p ∈ Icc (0:ℝ) 1 := I.condExp_theta_mem m hm0
  have hbm : ∀ᵐ p ∂I.law, I.bayes p ∈ Icc (0:ℝ) 1 := I.condExp_theta_mem _ I.sigma₁₂_le
  have rae : AEStronglyMeasurable (condExp m I.law I.theta) I.law :=
    (stronglyMeasurable_condExp.mono hm0).aestronglyMeasurable
  have bae : AEStronglyMeasurable I.bayes I.law :=
    (stronglyMeasurable_condExp.mono I.sigma₁₂_le).aestronglyMeasurable
  have J := I.sq_integral_le _ rae hrm
  have e1 : ∫ p, condExp m I.law I.theta p ∂I.law = ∫ p, I.theta p ∂I.law := integral_condExp hm0
  have e2 : ∫ p, I.bayes p ∂I.law = ∫ p, I.theta p ∂I.law := integral_condExp I.sigma₁₂_le
  have hb2 : ∫ p, I.bayes p ^ 2 ∂I.law ≤ ∫ p, I.bayes p ∂I.law := by
    refine integral_mono_ae (I.int_of_mem (bae.pow 2) ?_) (I.int_of_mem bae hbm) ?_
    · filter_upwards [hbm] with p hp
      exact ⟨sq_nonneg _, by nlinarith [hp.1, hp.2]⟩
    · filter_upwards [hbm] with p hp
      show I.bayes p ^ 2 ≤ I.bayes p
      nlinarith [hp.1, hp.2]
  rw [e1] at J; rw [e2] at hb2
  nlinarith [sq_nonneg (∫ p, I.theta p ∂I.law - 1 / 2)]

end Instance

namespace LinPoolBO

lemma pool_isAggFn (w : ℝ) (hw : w ∈ Set.Icc (0:ℝ) 1) :
    IsAggFn (fun x₁ x₂ : ℝ => w * x₁ + (1 - w) * x₂) := by
  intro x₁ hx₁ x₂ hx₂
  obtain ⟨h1, h2⟩ := hx₁; obtain ⟨h3, h4⟩ := hx₂; obtain ⟨h5, h6⟩ := hw
  constructor <;> nlinarith

lemma pool_measurable (w : ℝ) :
    Measurable (Function.uncurry (fun x₁ x₂ : ℝ => w * x₁ + (1 - w) * x₂)) :=
  (measurable_fst.const_mul w).add (measurable_snd.const_mul (1 - w))

lemma ae_sq_mem (I : Instance.{u}) (m : MeasurableSpace (Bool × I.S₁ × I.S₂)) (hm : m ≤ I.sigma₁₂) :
    Integrable (fun p => (condExp m I.law I.theta p - I.bayes p) ^ 2) I.law := by
  have hm0 := hm.trans I.sigma₁₂_le
  let _ : MeasurableSpace (Bool × I.S₁ × I.S₂) := Prod.instMeasurableSpace
  have hrm := I.condExp_theta_mem m hm0
  have hbm := I.condExp_theta_mem _ I.sigma₁₂_le
  refine I.int_of_mem ((((stronglyMeasurable_condExp.mono hm0).aestronglyMeasurable).sub
    (stronglyMeasurable_condExp.mono I.sigma₁₂_le).aestronglyMeasurable).pow 2) ?_
  filter_upwards [hrm, hbm] with p h1 h2
  have h2' : I.bayes p ∈ Icc (0:ℝ) 1 := h2
  exact ⟨sq_nonneg _, by nlinarith [h1.1, h1.2, h2'.1, h2'.2]⟩

/-- On every instance, the linear pool has regret at most `1/4`. -/
lemma regret_le_quarter (w : ℝ) (hw : w ∈ Set.Icc (0:ℝ) 1) (I : Instance.{u}) :
    regret (fun x₁ x₂ => w * x₁ + (1 - w) * x₂) I ≤ 1 / 4 := by
  rw [lemma_2_1 _ (pool_isAggFn w hw) (pool_measurable w) I]
  have V1 : ∫ p, (I.report₁ p - I.bayes p) ^ 2 ∂I.law ≤ 1 / 4 :=
    I.sq_dist_bayes_le I.sigma₁ I.sigma₁_le_sigma₁₂
  have V2 : ∫ p, (I.report₂ p - I.bayes p) ^ 2 ∂I.law ≤ 1 / 4 :=
    I.sq_dist_bayes_le I.sigma₂ I.sigma₂_le_sigma₁₂
  have i1 : Integrable (fun p => (I.report₁ p - I.bayes p) ^ 2) I.law :=
    ae_sq_mem I I.sigma₁ I.sigma₁_le_sigma₁₂
  have i2 : Integrable (fun p => (I.report₂ p - I.bayes p) ^ 2) I.law :=
    ae_sq_mem I I.sigma₂ I.sigma₂_le_sigma₁₂
  have key : ∫ p, (w * I.report₁ p + (1 - w) * I.report₂ p - I.bayes p) ^ 2 ∂I.law
      ≤ ∫ p, (w * (I.report₁ p - I.bayes p) ^ 2 + (1 - w) * (I.report₂ p - I.bayes p) ^ 2) ∂I.law := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      ((i1.const_mul w).add (i2.const_mul (1 - w))) (Filter.Eventually.of_forall fun p => ?_)
    have h5 := hw.1; have h6 := hw.2
    nlinarith [mul_nonneg (mul_nonneg h5 (sub_nonneg.2 h6)) (sq_nonneg (I.report₁ p - I.report₂ p))]
  rw [integral_add (i1.const_mul w) (i2.const_mul (1 - w)), integral_const_mul, integral_const_mul]
    at key
  have h5 := hw.1; have h6 := hw.2
  nlinarith

/-- On a Blackwell-ordered instance, the linear pool has regret at most `max(w,1-w)²/4`. -/
lemma regret_le_BO (w : ℝ) (hw : w ∈ Set.Icc (0:ℝ) 1) (I : Instance.{u})
    (hBO : I.IsBlackwellOrdered) :
    regret (fun x₁ x₂ => w * x₁ + (1 - w) * x₂) I ≤ max w (1 - w) ^ 2 / 4 := by
  rw [lemma_2_1 _ (pool_isAggFn w hw) (pool_measurable w) I]
  have hmw : w ^ 2 ≤ max w (1 - w) ^ 2 :=
    pow_le_pow_left₀ hw.1 (le_max_left _ _) 2
  have hmw' : (1 - w) ^ 2 ≤ max w (1 - w) ^ 2 :=
    pow_le_pow_left₀ (sub_nonneg.2 hw.2) (le_max_right _ _) 2
  rcases hBO with h | h
  · have hb := I.bayes_eq_of_hi _ I.sigma₂_le h
    have V := I.sq_dist_bayes_le I.sigma₁ I.sigma₁_le_sigma₁₂
    have e : ∫ p, (w * I.report₁ p + (1 - w) * I.report₂ p - I.bayes p) ^ 2 ∂I.law
        = w ^ 2 * ∫ p, (condExp I.sigma₁ I.law I.theta p - I.bayes p) ^ 2 ∂I.law := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hb] with p hp
      have : I.report₂ p = I.bayes p := by rw [hp]; rfl
      rw [this]; unfold Instance.report₁; ring
    rw [e]; nlinarith [sq_nonneg w]
  · have hb := I.bayes_eq_of_hi _ I.sigma₁_le h
    have V := I.sq_dist_bayes_le I.sigma₂ I.sigma₂_le_sigma₁₂
    have e : ∫ p, (w * I.report₁ p + (1 - w) * I.report₂ p - I.bayes p) ^ 2 ∂I.law
        = (1 - w) ^ 2 * ∫ p, (condExp I.sigma₂ I.law I.theta p - I.bayes p) ^ 2 ∂I.law := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hb] with p hp
      have : I.report₁ p = I.bayes p := by rw [hp]; rfl
      rw [this]; unfold Instance.report₂; ring
    rw [e]; nlinarith [sq_nonneg (1 - w)]

lemma inst1 (w : ℝ) :
    binRegret (fun x₁ x₂ => w * x₁ + (1 - w) * x₂) 0 1 (1/2) (1/2) (1/2) 0 1 = w ^ 2 / 4 := by
  unfold binRegret wavg
  simp only [Fintype.sum_bool, lik, if_true, Bool.false_eq_true, if_false]
  norm_num
  ring

lemma inst2 (w : ℝ) :
    binRegret (fun x₁ x₂ => w * x₁ + (1 - w) * x₂) 0 1 (1/2) 0 1 (1/2) (1/2) = (1 - w) ^ 2 / 4 := by
  unfold binRegret wavg
  simp only [Fintype.sum_bool, lik, if_true, Bool.false_eq_true, if_false]
  norm_num
  ring

lemma Reg_pool_ge (w : ℝ) (P : Instance.{u} → Prop)
    (hP : ∀ I : Instance.{u}, (I.IsCI ∧ I.IsBlackwellOrdered ∧ I.θ₁ = 0 ∧ I.θ₂ = 1 ∧ I.TwoSignals)
      → P I) :
    ((max w (1 - w) ^ 2 / 4 : ℝ) : EReal) ≤ Reg.{u} (fun x₁ x₂ => w * x₁ + (1 - w) * x₂) P := by
  have mono : Reg.{u} (fun x₁ x₂ => w * x₁ + (1 - w) * x₂)
      (fun I => I.IsCI ∧ I.IsBlackwellOrdered ∧ I.θ₁ = 0 ∧ I.θ₂ = 1 ∧ I.TwoSignals)
      ≤ Reg.{u} (fun x₁ x₂ => w * x₁ + (1 - w) * x₂) P := by
    unfold Reg
    exact iSup₂_le fun I hI => le_iSup₂ (f := fun (J : Instance.{u}) (_ : P J) =>
      ((regret (fun x₁ x₂ => w * x₁ + (1 - w) * x₂) J : ℝ) : EReal)) I (hP I hI)
  refine le_trans ?_ mono
  have hh : (1/2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_refl _, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one, le_refl _⟩
  rcases le_total (1 - w) w with h | h
  · rw [max_eq_left h]
    have := binRegret_le_Reg_CI_BO.{u} (fun x₁ x₂ => w * x₁ + (1 - w) * x₂) 0 1
      ⟨le_refl _, zero_le_one, le_refl _⟩ (1/2) (1/2) (1/2) 0 1 hh hh hh h0 h1 (Or.inl rfl)
    rwa [inst1] at this
  · rw [max_eq_right h]
    have := binRegret_le_Reg_CI_BO.{u} (fun x₁ x₂ => w * x₁ + (1 - w) * x₂) 0 1
      ⟨le_refl _, zero_le_one, le_refl _⟩ (1/2) 0 1 (1/2) (1/2) hh h0 h1 hh hh (Or.inr rfl)
    rwa [inst2] at this

end LinPoolBO

/-- **Linear opinion pools on Blackwell-ordered and general structures.** For every weight
`w ∈ [0,1]`, the pool `f_w(x₁,x₂) = w x₁ + (1-w) x₂` has worst-case regret `max(w,1-w)²/4` over
Blackwell-ordered structures (also over conditionally independent Blackwell-ordered ones), and
worst-case regret exactly `1/4` over all information structures, the minimax value of
Corollary 4.2. -/
theorem linear_pool_BO_general_eq (w : ℝ) (hw : w ∈ Set.Icc (0:ℝ) 1) :
    RegBO.{u} (fun x₁ x₂ => w * x₁ + (1 - w) * x₂) = ((max w (1 - w) ^ 2 / 4 : ℝ) : EReal) ∧
    Reg.{u} (fun x₁ x₂ => w * x₁ + (1 - w) * x₂) (fun I => I.IsCI ∧ I.IsBlackwellOrdered)
      = ((max w (1 - w) ^ 2 / 4 : ℝ) : EReal) ∧
    RegGen.{u} (fun x₁ x₂ => w * x₁ + (1 - w) * x₂) = ((1 / 4 : ℝ) : EReal) := by
  refine ⟨le_antisymm ?_ (LinPoolBO.Reg_pool_ge w _ fun _ h => h.2.1),
    le_antisymm ?_ (LinPoolBO.Reg_pool_ge w _ fun _ h => ⟨h.1, h.2.1⟩), le_antisymm ?_ ?_⟩
  · exact iSup₂_le fun I hI => EReal.coe_le_coe_iff.2 (LinPoolBO.regret_le_BO w hw I hI)
  · exact iSup₂_le fun I hI => EReal.coe_le_coe_iff.2 (LinPoolBO.regret_le_BO w hw I hI.2)
  · exact iSup₂_le fun I _ => EReal.coe_le_coe_iff.2 (LinPoolBO.regret_le_quarter w hw I)
  · rw [← corollary_4_2.{u}.1]
    exact iInf_le (fun f : {f : ℝ → ℝ → ℝ // IsAggFn f} => RegGen.{u} f.1)
      ⟨_, LinPoolBO.pool_isAggFn w hw⟩

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (w : ℝ) (hw : w ∈ Set.Icc (0:ℝ) 1) :
    RegBO.{u} (fun x₁ x₂ => w * x₁ + (1 - w) * x₂) = ((max w (1 - w) ^ 2 / 4 : ℝ) : EReal) ∧
    Reg.{u} (fun x₁ x₂ => w * x₁ + (1 - w) * x₂) (fun I => I.IsCI ∧ I.IsBlackwellOrdered)
      = ((max w (1 - w) ^ 2 / 4 : ℝ) : EReal) ∧
    RegGen.{u} (fun x₁ x₂ => w * x₁ + (1 - w) * x₂) = ((1 / 4 : ℝ) : EReal) :=
  PriorAgnosticAgg.linear_pool_BO_general_eq w hw

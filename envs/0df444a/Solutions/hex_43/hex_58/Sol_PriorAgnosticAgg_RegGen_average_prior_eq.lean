-- Prove2me | solution 1 for PriorAgnosticAgg.RegGen_average_prior_eq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T02:23:37.142057+00:00
-- url     : https://prove2.me/submissions/4018e954-bd85-432b-9989-4348b741f8a4

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_cb.hex_c1.Thm_PriorAgnosticAgg_lemma_2_1
import Theorems.hex_0b.hex_e3.Thm_PriorAgnosticAgg_corollary_4_2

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



/-- pulling a bounded `m`-measurable factor out of `E[θ | m]` under the integral -/
lemma int_mul_condExp' (m : MeasurableSpace (Bool × I.S₁ × I.S₂))
    (hm : m ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂)))
    (h : Bool × I.S₁ × I.S₂ → ℝ) (hh : StronglyMeasurable[m] h)
    (hb : ∀ᵐ p ∂I.law, ‖h p‖ ≤ 1) :
    ∫ p, h p * condExp m I.law I.theta p ∂I.law = ∫ p, h p * I.theta p ∂I.law := by
  have e := condExp_stronglyMeasurable_mul_of_bound hm hh I.integrable_theta 1 hb
  calc ∫ p, h p * condExp m I.law I.theta p ∂I.law
      = ∫ p, condExp m I.law (h * I.theta) p ∂I.law := integral_congr_ae e.symm
    _ = ∫ p, (h * I.theta) p ∂I.law := integral_condExp hm
    _ = ∫ p, h p * I.theta p ∂I.law := rfl

end Instance

namespace APGen

open Set

/-- the dual multiplier `φ(x) = (1 - 2x)/(1 + 4x - 4x²)` -/
noncomputable def gphi (x : ℝ) : ℝ := (1 - 2 * x) / (1 + 4 * x - 4 * x ^ 2)

lemma den_pos {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 0 < 1 + 4 * x - 4 * x ^ 2 := by
  nlinarith [hx.1, hx.2]

lemma gphi_mul_le {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : gphi x * x ≤ 1 / 4 := by
  have hd := den_pos hx
  unfold gphi; rw [div_mul_eq_mul_div, div_le_iff₀ hd]; nlinarith [sq_nonneg x]

lemma gphi_mul_ge {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : -(1 / 4) ≤ gphi x * (1 - x) := by
  have hd := den_pos hx
  unfold gphi; rw [div_mul_eq_mul_div, le_div_iff₀ hd]; nlinarith [sq_nonneg (x - 1)]

lemma gphi_abs {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : |gphi x| ≤ 1 := by
  have hd := den_pos hx
  unfold gphi; rw [abs_div, abs_of_pos hd, div_le_iff₀ hd, abs_le]
  constructor <;> nlinarith [hx.1, hx.2]

lemma gphi_zero : gphi 0 = 1 := by norm_num [gphi]
lemma gphi_one : gphi 1 = -1 := by norm_num [gphi]


/-- the Average Prior aggregator `g((x₁+x₂)/2, x₁, x₂)`, with its limit value `1` at `(1,1)` -/
noncomputable def apf (x₁ x₂ : ℝ) : ℝ :=
  if x₁ = 1 ∧ x₂ = 1 then 1 else
    x₁ * x₂ * (1 - (x₁ + x₂) / 2) /
      (x₁ * x₂ * (1 - (x₁ + x₂) / 2) + (1 - x₁) * (1 - x₂) * ((x₁ + x₂) / 2))

lemma apf_agg : IsAggFn apf := by
  intro x₁ hx₁ x₂ hx₂
  obtain ⟨l1, u1⟩ := hx₁; obtain ⟨l2, u2⟩ := hx₂
  unfold apf; split_ifs
  · norm_num
  · have hA : 0 ≤ x₁ * x₂ * (1 - (x₁ + x₂) / 2) :=
      mul_nonneg (mul_nonneg l1 l2) (by linarith)
    have hB : 0 ≤ (1 - x₁) * (1 - x₂) * ((x₁ + x₂) / 2) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    exact ⟨div_nonneg hA (by linarith), div_le_one_of_le₀ (by linarith) (by linarith)⟩

lemma apf_meas : Measurable (Function.uncurry apf) := by
  have hs : MeasurableSet {p : ℝ × ℝ | p.1 = 1 ∧ p.2 = 1} :=
    (measurableSet_eq_fun measurable_fst measurable_const).inter
      (measurableSet_eq_fun measurable_snd measurable_const)
  show Measurable (fun p : ℝ × ℝ => apf p.1 p.2)
  unfold apf
  exact Measurable.ite hs measurable_const (by fun_prop)

lemma polyA (P S : ℝ) (hP : 0 ≤ P) (hS : 0 ≤ S) (hD : 0 < (P^2+S^2+2*P^2*S^2)) :
    ((P^2*S^2*(2+P^2+S^2)) / ((P^2+S^2+2*P^2*S^2) + (P^2*S^2*(2+P^2+S^2)))) ^ 2 ≤
      1 / 4 + P ^ 2 * (P ^ 2 - 1) / (P ^ 4 + 6 * P ^ 2 + 1)
        + S ^ 2 * (S ^ 2 - 1) / (S ^ 4 + 6 * S ^ 2 + 1) := by
  have hE : 0 ≤ (P^2*S^2*(2+P^2+S^2)) := by positivity
  have h2 : 0 < P ^ 4 + 6 * P ^ 2 + 1 := by positivity
  have h3 : 0 < S ^ 4 + 6 * S ^ 2 + 1 := by positivity
  have hDE : 0 < (P^2+S^2+2*P^2*S^2) + (P^2*S^2*(2+P^2+S^2)) := by linarith
  rw [← sub_nonneg]
  have key : 1 / 4 + P ^ 2 * (P ^ 2 - 1) / (P ^ 4 + 6 * P ^ 2 + 1)
        + S ^ 2 * (S ^ 2 - 1) / (S ^ 4 + 6 * S ^ 2 + 1) - ((P^2*S^2*(2+P^2+S^2)) / ((P^2+S^2+2*P^2*S^2) + (P^2*S^2*(2+P^2+S^2)))) ^ 2
      = (4*(P*S)^2*((P*S)-1)^2*((P*S)+1)^2*((P*S)^2+6*(P*S)+1)*(5*(P*S)^2+2*(P*S)+1)
          + (P-S)^2 * (20*(P*S)^9 + (P*S)^6*(80*((P*S)-1/2)^2+300) + 936*(P*S)^5 + 592*(P*S)^4
              + 144*(P*S)^3 + 32*(P*S)^2 + 4*(P*S))
          + ((P-S)^2)^2 * (5*(P*S)^8 + (P*S)^5*(12*((P*S)-1/6)^2+971/3) + 394*(P*S)^4 + 420*(P*S)^3
              + 116*(P*S)^2 + 12*(P*S) + 1)
          + ((P-S)^2)^3 * (2*(P*S)^6+8*(P*S)^5+54*(P*S)^4+80*(P*S)^3+70*(P*S)^2+40*(P*S)+2)
          + ((P-S)^2)^4 * ((P*S)^4+10*(P*S)^2+5))
        / (4 * (P ^ 4 + 6 * P ^ 2 + 1) * (S ^ 4 + 6 * S ^ 2 + 1) * ((P^2+S^2+2*P^2*S^2) + (P^2*S^2*(2+P^2+S^2))) ^ 2) := by
    set Y := (P^2+S^2+2*P^2*S^2) + (P^2*S^2*(2+P^2+S^2)) with hY
    have hY0 : Y ≠ 0 := hDE.ne'
    field_simp
    rw [hY]
    ring
  rw [key]; positivity

lemma polyB (P S : ℝ) (hP : 0 ≤ P) (hS : 0 ≤ S) (hD : 0 < (P^2+S^2+2*P^2*S^2)) :
    ((P^2+S^2+2*P^2*S^2) / ((P^2+S^2+2*P^2*S^2) + (P^2*S^2*(2+P^2+S^2)))) ^ 2 ≤
      1 / 4 + (1 - P ^ 2) / (P ^ 4 + 6 * P ^ 2 + 1)
        + (1 - S ^ 2) / (S ^ 4 + 6 * S ^ 2 + 1) := by
  have hE : 0 ≤ (P^2*S^2*(2+P^2+S^2)) := by positivity
  have h2 : 0 < P ^ 4 + 6 * P ^ 2 + 1 := by positivity
  have h3 : 0 < S ^ 4 + 6 * S ^ 2 + 1 := by positivity
  have hDE : 0 < (P^2+S^2+2*P^2*S^2) + (P^2*S^2*(2+P^2+S^2)) := by linarith
  rw [← sub_nonneg]
  have key : 1 / 4 + (1 - P ^ 2) / (P ^ 4 + 6 * P ^ 2 + 1)
        + (1 - S ^ 2) / (S ^ 4 + 6 * S ^ 2 + 1) - ((P^2+S^2+2*P^2*S^2) / ((P^2+S^2+2*P^2*S^2) + (P^2*S^2*(2+P^2+S^2)))) ^ 2
      = (4*(P*S)^2*((P*S)-1)^2*((P*S)+1)^2*((P*S)^2+2*(P*S)+5)*((P*S)^2+6*(P*S)+1)
          + (P-S)^2 * (4*(P*S)^9+32*(P*S)^8+144*(P*S)^7+592*(P*S)^6+936*(P*S)^5
              + (P*S)^2*(320*((P*S)-1/8)^2+75) + 20*(P*S))
          + ((P-S)^2)^2 * ((P*S)^8+12*(P*S)^7+116*(P*S)^6+420*(P*S)^5+394*(P*S)^4
              + (P*S)*(324*((P*S)-1/162)^2+971/81) + 5)
          + ((P-S)^2)^3 * (2*(P*S)^6+40*(P*S)^5+70*(P*S)^4+80*(P*S)^3+54*(P*S)^2+8*(P*S)+2)
          + ((P-S)^2)^4 * (5*(P*S)^4+10*(P*S)^2+1))
        / (4 * (P ^ 4 + 6 * P ^ 2 + 1) * (S ^ 4 + 6 * S ^ 2 + 1) * ((P^2+S^2+2*P^2*S^2) + (P^2*S^2*(2+P^2+S^2))) ^ 2) := by
    set Y := (P^2+S^2+2*P^2*S^2) + (P^2*S^2*(2+P^2+S^2)) with hY
    have hY0 : Y ≠ 0 := hDE.ne'
    field_simp
    rw [hY]
    ring
  rw [key]; positivity

/-- odds coordinates of an interior report -/
lemma odds_coord {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    ∃ P : ℝ, 0 < P ∧ x = 1 / (1 + P ^ 2) ∧
      gphi x * (1 - x) = P ^ 2 * (P ^ 2 - 1) / (P ^ 4 + 6 * P ^ 2 + 1) ∧
      -(gphi x * x) = (1 - P ^ 2) / (P ^ 4 + 6 * P ^ 2 + 1) := by
  have hq : 0 < (1 - x) / x := div_pos (by linarith) h0
  refine ⟨Real.sqrt ((1 - x) / x), Real.sqrt_pos.2 hq, ?_⟩
  have hP2 : Real.sqrt ((1 - x) / x) ^ 2 = (1 - x) / x := Real.sq_sqrt hq.le
  set P := Real.sqrt ((1 - x) / x)
  have hx : x = 1 / (1 + P ^ 2) := by
    rw [hP2]; field_simp; ring
  refine ⟨hx, ?_⟩
  have hden : 0 < 1 + P ^ 2 := by positivity
  have hD : 0 < P ^ 4 + 6 * P ^ 2 + 1 := by positivity
  have e : 1 + 4 * (1 / (1 + P ^ 2)) - 4 * (1 / (1 + P ^ 2)) ^ 2
      = (P ^ 4 + 6 * P ^ 2 + 1) / (1 + P ^ 2) ^ 2 := by field_simp; ring
  rw [hx]; unfold gphi; rw [e]
  constructor
  · field_simp; ring
  · field_simp; ring

lemma apf_odds (P S : ℝ) (hP : 0 < P) (hS : 0 < S) :
    apf (1 / (1 + P ^ 2)) (1 / (1 + S ^ 2)) = (P^2+S^2+2*P^2*S^2) / ((P^2+S^2+2*P^2*S^2) + (P^2*S^2*(2+P^2+S^2))) := by
  have h1 : 0 < 1 + P ^ 2 := by positivity
  have h2 : 0 < 1 + S ^ 2 := by positivity
  have hne : ¬ (1 / (1 + P ^ 2) = 1 ∧ 1 / (1 + S ^ 2) = 1) := by
    rintro ⟨h, -⟩
    rw [div_eq_one_iff_eq h1.ne'] at h
    nlinarith [pow_pos hP 2]
  have hD : 0 < (P^2+S^2+2*P^2*S^2) := by positivity
  have hE : 0 < (P^2*S^2*(2+P^2+S^2)) := by positivity
  unfold apf; rw [if_neg hne]
  have hc : 0 < 2 * (1 + P ^ 2) ^ 2 * (1 + S ^ 2) ^ 2 := by positivity
  have hA : 1 / (1 + P ^ 2) * (1 / (1 + S ^ 2)) * (1 - (1 / (1 + P ^ 2) + 1 / (1 + S ^ 2)) / 2)
      = (P^2+S^2+2*P^2*S^2) / (2 * (1 + P ^ 2) ^ 2 * (1 + S ^ 2) ^ 2) := by field_simp; ring
  have hB : (1 - 1 / (1 + P ^ 2)) * (1 - 1 / (1 + S ^ 2)) * ((1 / (1 + P ^ 2) + 1 / (1 + S ^ 2)) / 2)
      = (P^2*S^2*(2+P^2+S^2)) / (2 * (1 + P ^ 2) ^ 2 * (1 + S ^ 2) ^ 2) := by field_simp; ring
  rw [hA, hB, ← add_div, div_div_div_cancel_right₀ hc.ne']

/-- the pointwise dual certificate, at `q = 1` and `q = 0`. -/
lemma pt01 {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Icc (0:ℝ) 1) (hx₂ : x₂ ∈ Icc (0:ℝ) 1) :
    (1 - apf x₁ x₂) ^ 2 ≤ 1 / 4 + gphi x₁ * (1 - x₁) + gphi x₂ * (1 - x₂) ∧
    apf x₁ x₂ ^ 2 ≤ 1 / 4 - gphi x₁ * x₁ - gphi x₂ * x₂ := by
  have a1 := gphi_mul_le hx₁; have a2 := gphi_mul_le hx₂
  have b1 := gphi_mul_ge hx₁; have b2 := gphi_mul_ge hx₂
  obtain ⟨l1, u1⟩ := hx₁; obtain ⟨l2, u2⟩ := hx₂
  by_cases hz : x₁ = 0 ∨ x₂ = 0
  · have hf : apf x₁ x₂ = 0 := by
      unfold apf
      rcases hz with h | h <;> subst h <;> simp
    rw [hf]
    rcases hz with h | h <;> subst h <;> rw [gphi_zero] <;> constructor <;> nlinarith
  by_cases ho : x₁ = 1 ∨ x₂ = 1
  · have hf : apf x₁ x₂ = 1 := by
      push Not at hz
      unfold apf
      by_cases hb : x₁ = 1 ∧ x₂ = 1
      · rw [if_pos hb]
      · rw [if_neg hb]
        rcases ho with h | h
        · subst h
          have hx2 : x₂ < 1 := lt_of_le_of_ne u2 (fun e => hb ⟨rfl, e⟩)
          have hpos : 0 < 1 * x₂ * (1 - (1 + x₂) / 2) :=
            mul_pos (by linarith [lt_of_le_of_ne l2 (Ne.symm hz.2)]) (by linarith)
          simp only [sub_self, zero_mul, add_zero]
          exact div_self hpos.ne'
        · subst h
          have hx1 : x₁ < 1 := lt_of_le_of_ne u1 (fun e => hb ⟨e, rfl⟩)
          have hpos : 0 < x₁ * 1 * (1 - (x₁ + 1) / 2) :=
            mul_pos (by linarith [lt_of_le_of_ne l1 (Ne.symm hz.1)]) (by linarith)
          simp only [sub_self, mul_zero, zero_mul, add_zero]
          exact div_self hpos.ne'
    rw [hf]
    rcases ho with h | h <;> subst h <;> rw [gphi_one] <;> constructor <;> nlinarith
  push Not at hz ho
  obtain ⟨P, hP, hxP, gP1, gP0⟩ :=
    odds_coord (lt_of_le_of_ne l1 (Ne.symm hz.1)) (lt_of_le_of_ne u1 ho.1)
  obtain ⟨S, hS, hxS, gS1, gS0⟩ :=
    odds_coord (lt_of_le_of_ne l2 (Ne.symm hz.2)) (lt_of_le_of_ne u2 ho.2)
  have hD : 0 < (P^2+S^2+2*P^2*S^2) := by positivity
  have hE : 0 < (P^2*S^2*(2+P^2+S^2)) := by positivity
  have hf : apf x₁ x₂ = (P^2+S^2+2*P^2*S^2) / ((P^2+S^2+2*P^2*S^2) + (P^2*S^2*(2+P^2+S^2))) := by rw [hxP, hxS]; exact apf_odds P S hP hS
  rw [hf, gP1, gS1]
  constructor
  · have e : 1 - (P^2+S^2+2*P^2*S^2) / ((P^2+S^2+2*P^2*S^2) + (P^2*S^2*(2+P^2+S^2))) = (P^2*S^2*(2+P^2+S^2)) / ((P^2+S^2+2*P^2*S^2) + (P^2*S^2*(2+P^2+S^2))) := by field_simp; ring
    rw [e]; exact polyA P S hP.le hS.le hD
  · have := polyB P S hP.le hS.le hD
    rw [← gP0, ← gS0] at this
    linarith

/-- the pointwise dual certificate for every `q ∈ [0,1]`. -/
lemma pt {x₁ x₂ q : ℝ} (hx₁ : x₁ ∈ Icc (0:ℝ) 1) (hx₂ : x₂ ∈ Icc (0:ℝ) 1)
    (hq : q ∈ Icc (0:ℝ) 1) :
    (apf x₁ x₂ - q) ^ 2 ≤ 1 / 4 + gphi x₁ * (q - x₁) + gphi x₂ * (q - x₂) := by
  obtain ⟨A, B⟩ := pt01 hx₁ hx₂
  have h0 := hq.1; have h1 := hq.2
  set f := apf x₁ x₂
  have conv : (f - q) ^ 2 = (1 - q) * f ^ 2 + q * (1 - f) ^ 2 - q * (1 - q) := by ring
  rw [conv]
  nlinarith [mul_le_mul_of_nonneg_left A h0, mul_le_mul_of_nonneg_left B (sub_nonneg.2 h1),
    mul_nonneg h0 (sub_nonneg.2 h1)]

lemma measurable_gphi : Measurable gphi := by
  unfold gphi; fun_prop

lemma integrable_of_bdd (I : Instance.{u}) {g : Bool × I.S₁ × I.S₂ → ℝ}
    (hg : AEStronglyMeasurable g I.law) (hb : ∀ᵐ p ∂I.law, ‖g p‖ ≤ 1) : Integrable g I.law :=
  Integrable.of_bound hg 1 hb

/-- `E[φ(x_i)(q - x_i)] = 0` for a forecast `x_i = E[θ | m]`, `m ⊆ σ(s₁,s₂)`. -/
lemma int_phi_zero (I : Instance.{u}) (m : MeasurableSpace (Bool × I.S₁ × I.S₂))
    (hm : m ≤ I.sigma₁₂) :
    ∫ p, gphi (condExp m I.law I.theta p) * (I.bayes p - condExp m I.law I.theta p) ∂I.law = 0 := by
  have hm0 : m ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂)) :=
    hm.trans I.sigma₁₂_le
  let _ : MeasurableSpace (Bool × I.S₁ × I.S₂) := Prod.instMeasurableSpace
  set r := condExp m I.law I.theta with hr
  have hrm : ∀ᵐ p ∂I.law, r p ∈ Icc (0:ℝ) 1 := I.condExp_theta_mem m hm0
  have hbm : ∀ᵐ p ∂I.law, I.bayes p ∈ Icc (0:ℝ) 1 := I.condExp_theta_mem _ I.sigma₁₂_le
  have rsm' : StronglyMeasurable[m] r := stronglyMeasurable_condExp
  have hsm : StronglyMeasurable[m] (fun p => gphi (r p)) :=
    (measurable_gphi.comp rsm'.measurable).stronglyMeasurable
  have hsm12 : StronglyMeasurable[I.sigma₁₂] (fun p => gphi (r p)) := hsm.mono hm
  have hb : ∀ᵐ p ∂I.law, ‖gphi (r p)‖ ≤ 1 := by
    filter_upwards [hrm] with p hp
    rw [Real.norm_eq_abs]; exact gphi_abs hp
  have hae : AEStronglyMeasurable (fun p => gphi (r p)) I.law := (hsm.mono hm0).aestronglyMeasurable
  have rae : AEStronglyMeasurable r I.law := (rsm'.mono hm0).aestronglyMeasurable
  have bae : AEStronglyMeasurable I.bayes I.law :=
    (stronglyMeasurable_condExp.mono I.sigma₁₂_le).aestronglyMeasurable
  have i1 : Integrable (fun p => gphi (r p) * I.bayes p) I.law := by
    refine integrable_of_bdd I (hae.mul bae) ?_
    filter_upwards [hb, hbm] with p h1 h2
    rw [norm_mul]
    have : ‖I.bayes p‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [h2.1, h2.2]
    nlinarith [norm_nonneg (gphi (r p)), norm_nonneg (I.bayes p)]
  have i2 : Integrable (fun p => gphi (r p) * r p) I.law := by
    refine integrable_of_bdd I (hae.mul rae) ?_
    filter_upwards [hb, hrm] with p h1 h2
    rw [norm_mul]
    have : ‖r p‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [h2.1, h2.2]
    nlinarith [norm_nonneg (gphi (r p)), norm_nonneg (r p)]
  have e1 : ∫ p, gphi (r p) * I.bayes p ∂I.law = ∫ p, gphi (r p) * I.theta p ∂I.law :=
    I.int_mul_condExp' _ I.sigma₁₂_le _ hsm12 hb
  have e2 : ∫ p, gphi (r p) * r p ∂I.law = ∫ p, gphi (r p) * I.theta p ∂I.law :=
    I.int_mul_condExp' m hm0 _ hsm hb
  have : (fun p => gphi (r p) * (I.bayes p - r p))
      = fun p => gphi (r p) * I.bayes p - gphi (r p) * r p := by funext p; ring
  rw [this, integral_sub i1 i2, e1, e2, sub_self]

/-- On every information structure, the Average Prior aggregator has regret at most `1/4`. -/
lemma regret_le (I : Instance.{u}) : regret apf I ≤ 1 / 4 := by
  have hagg := apf_agg; have hmeas := apf_meas
  rw [lemma_2_1 _ hagg hmeas I]
  have z1 : ∫ p, gphi (I.report₁ p) * (I.bayes p - I.report₁ p) ∂I.law = 0 :=
    int_phi_zero I I.sigma₁ I.sigma₁_le_sigma₁₂
  have z2 : ∫ p, gphi (I.report₂ p) * (I.bayes p - I.report₂ p) ∂I.law = 0 :=
    int_phi_zero I I.sigma₂ I.sigma₂_le_sigma₁₂
  have m1 : ∀ᵐ p ∂I.law, I.report₁ p ∈ Icc (0:ℝ) 1 := I.condExp_theta_mem _ I.sigma₁_le
  have m2 : ∀ᵐ p ∂I.law, I.report₂ p ∈ Icc (0:ℝ) 1 := I.condExp_theta_mem _ I.sigma₂_le
  have mb : ∀ᵐ p ∂I.law, I.bayes p ∈ Icc (0:ℝ) 1 := I.condExp_theta_mem _ I.sigma₁₂_le
  have int_of_ne : ∀ {g : Bool × I.S₁ × I.S₂ → ℝ}, ∫ p, g p ∂I.law ≠ 0 → Integrable g I.law :=
    fun h => by
      by_contra hc; exact h (integral_undef hc)
  -- integrability of the two multiplier terms
  have J : ∀ (m : MeasurableSpace (Bool × I.S₁ × I.S₂)), m ≤ I.sigma₁₂ →
      Integrable (fun p => gphi (condExp m I.law I.theta p)
        * (I.bayes p - condExp m I.law I.theta p)) I.law := by
    intro m hm
    have hm0 : m ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂)) :=
      hm.trans I.sigma₁₂_le
    let _ : MeasurableSpace (Bool × I.S₁ × I.S₂) := Prod.instMeasurableSpace
    have hrm : ∀ᵐ p ∂I.law, condExp m I.law I.theta p ∈ Icc (0:ℝ) 1 := I.condExp_theta_mem m hm0
    have rsm : StronglyMeasurable[m] (condExp m I.law I.theta) := stronglyMeasurable_condExp
    have hae : AEStronglyMeasurable (fun p => gphi (condExp m I.law I.theta p)) I.law :=
      ((measurable_gphi.comp rsm.measurable).stronglyMeasurable.mono hm0).aestronglyMeasurable
    have rae : AEStronglyMeasurable (condExp m I.law I.theta) I.law :=
      (rsm.mono hm0).aestronglyMeasurable
    have bae : AEStronglyMeasurable I.bayes I.law :=
      (stronglyMeasurable_condExp.mono I.sigma₁₂_le).aestronglyMeasurable
    refine integrable_of_bdd I (hae.mul (bae.sub rae)) ?_
    filter_upwards [hrm, mb] with p h1 h2
    have h2' : I.bayes p ∈ Icc (0:ℝ) 1 := h2
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have a := gphi_abs h1
    have b : |I.bayes p - condExp m I.law I.theta p| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2'.1, h2'.2]
    nlinarith [abs_nonneg (gphi (condExp m I.law I.theta p)),
      abs_nonneg (I.bayes p - condExp m I.law I.theta p)]
  have j1 : Integrable (fun p => gphi (I.report₁ p) * (I.bayes p - I.report₁ p)) I.law :=
    J I.sigma₁ I.sigma₁_le_sigma₁₂
  have j2 : Integrable (fun p => gphi (I.report₂ p) * (I.bayes p - I.report₂ p)) I.law :=
    J I.sigma₂ I.sigma₂_le_sigma₁₂
  have key : ∫ p, (apf (I.report₁ p) (I.report₂ p) - I.bayes p) ^ 2 ∂I.law
      ≤ ∫ p, (1 / 4 + gphi (I.report₁ p) * (I.bayes p - I.report₁ p)
          + gphi (I.report₂ p) * (I.bayes p - I.report₂ p)) ∂I.law := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (((integrable_const _).add j1).add j2) ?_
    filter_upwards [m1, m2, mb] with p h1 h2 h3
    have := pt h1 h2 h3
    have e : (apf (I.report₁ p) (I.report₂ p) - I.bayes p) ^ 2
        = (apf (I.report₁ p) (I.report₂ p) - I.bayes p) ^ 2 := rfl
    linarith
  have j0 : Integrable (fun p => 1 / 4 + gphi (I.report₁ p) * (I.bayes p - I.report₁ p)) I.law :=
    (integrable_const _).add j1
  have s1 : ∫ p, (1 / 4 + gphi (I.report₁ p) * (I.bayes p - I.report₁ p)
          + gphi (I.report₂ p) * (I.bayes p - I.report₂ p)) ∂I.law
      = ∫ p, (1 / 4 + gphi (I.report₁ p) * (I.bayes p - I.report₁ p)) ∂I.law
        + ∫ p, gphi (I.report₂ p) * (I.bayes p - I.report₂ p) ∂I.law := integral_add j0 j2
  have s2 : ∫ p, (1 / 4 + gphi (I.report₁ p) * (I.bayes p - I.report₁ p)) ∂I.law
      = ∫ _p, (1 / 4 : ℝ) ∂I.law + ∫ p, gphi (I.report₁ p) * (I.bayes p - I.report₁ p) ∂I.law :=
    integral_add (integrable_const _) j1
  rw [s1, s2, z1, z2, integral_const] at key
  simpa using key


end APGen

/-- **The Average Prior aggregator is minimax-optimal on general information structures.** -/
theorem RegGen_average_prior_eq :
    RegGen.{u} (fun x₁ x₂ : ℝ => if x₁ = 1 ∧ x₂ = 1 then 1 else
        x₁ * x₂ * (1 - (x₁ + x₂) / 2) /
          (x₁ * x₂ * (1 - (x₁ + x₂) / 2) + (1 - x₁) * (1 - x₂) * ((x₁ + x₂) / 2))) = ((1 / 4 : ℝ) : EReal) := by
  show RegGen.{u} APGen.apf = _
  refine le_antisymm ?_ ?_
  · exact iSup₂_le fun I _ => EReal.coe_le_coe_iff.2 (APGen.regret_le I)
  · rw [← corollary_4_2.{u}.1]
    exact iInf_le (fun f : {f : ℝ → ℝ → ℝ // IsAggFn f} => RegGen.{u} f.1) ⟨_, APGen.apf_agg⟩

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution :
    RegGen.{u} (fun x₁ x₂ : ℝ => if x₁ = 1 ∧ x₂ = 1 then 1 else
        x₁ * x₂ * (1 - (x₁ + x₂) / 2) /
          (x₁ * x₂ * (1 - (x₁ + x₂) / 2) + (1 - x₁) * (1 - x₂) * ((x₁ + x₂) / 2))) = ((1 / 4 : ℝ) : EReal) :=
  PriorAgnosticAgg.RegGen_average_prior_eq

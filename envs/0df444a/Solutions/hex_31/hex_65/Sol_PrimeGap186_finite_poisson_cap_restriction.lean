-- Prove2me | solution 1 for PrimeGap186.finite_poisson_cap_restriction
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T12:37:57.442622+00:00
-- url     : https://prove2.me/submissions/6deea305-b149-44d9-a08e-0fbd368ddb01

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
namespace PrimeGap186.Thin
abbrev A := FiniteMeasure ℝ
lemma liftMeas {Ω : Type} [MeasurableSpace Ω] (f : Ω → A)
    (hf : Measurable (fun x => (f x : Measure ℝ))) : Measurable f :=
  hf.subtype_mk (p := fun m => IsFiniteMeasure m) (h := fun x => (f x).property)
def mark (u : ℝ) : A := by
  let atom : FiniteMeasure ℝ := ⟨Measure.dirac u, inferInstance⟩
  exact u.toNNReal • atom
lemma markMeas : Measurable mark := by
  apply liftMeas
  apply Measure.measurable_of_measurable_coe
  intro s hs
  change Measurable (fun u : ℝ => ENNReal.ofReal u * Measure.dirac u s)
  exact measurable_id.ennreal_ofReal.mul ((Measure.measurable_coe hs).comp Measure.measurable_dirac)
lemma madd {Ω : Type} [MeasurableSpace Ω] {f g : Ω → A}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun x => f x + g x) := by
  apply liftMeas
  exact (measurable_subtype_coe.comp hf).add (measurable_subtype_coe.comp hg)
lemma empMeas (n : ℕ) : Measurable (weightedEmpirical n) := by
  change Measurable (fun x : Fin n → ℝ => ∑ i, mark (x i))
  generalize (Finset.univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact madd (markMeas.comp (measurable_pi_apply i)) ih
def pick (n : ℕ) (x : ℕ → ℝ) (i : Fin n) := x i.val
lemma pick_meas (n : ℕ) : Measurable (pick n) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply i.val
lemma pick_law (P : Measure ℝ) [IsProbabilityMeasure P] (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => P)).map (pick n) = Measure.pi (fun _ : Fin n => P) := by
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply (pick_meas _) (MeasurableSet.pi (Set.to_countable _) (fun i _ => hs i))]
  let I := Finset.range n
  let t := fun j : ℕ => if h : j < n then s ⟨j,h⟩ else Set.univ
  have he : pick n ⁻¹' (Set.univ.pi s) = (I:Set ℕ).pi t := by
    ext x
    constructor
    · intro hx j hj
      have hj' : j < n := Finset.mem_range.mp hj
      simpa [t,hj',pick] using hx ⟨j,hj'⟩ (Set.mem_univ _)
    · intro hx i _
      simpa [t,pick] using hx i.val (Finset.mem_range.mpr i.isLt)
  rw [he, Measure.infinitePi_pi _ (by intro i _; unfold t; split <;> simp [hs])]
  symm
  exact Finset.prod_bij (fun i _ => i.val) (by intro i _; exact Finset.mem_range.mpr i.isLt)
    (by intro i _ j _ h; exact Fin.ext h)
    (by intro i hi; exact ⟨⟨i,Finset.mem_range.mp hi⟩,Finset.mem_univ _,rfl⟩)
    (by intro i _; simp [t])

def iid (μ : A) (n : ℕ) := Measure.pi (fun _ : Fin n => (μ.normalize : Measure ℝ))
def draw (p : ℕ × (ℕ → ℝ)) := weightedEmpirical p.1 (pick p.1 p.2)
lemma drawMeas : Measurable draw :=
  measurable_from_prod_countable_right (fun n => (empMeas n).comp (pick_meas n))

lemma expand (μ : A) (f : A → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ a, f a ∂finitePoissonLaw μ) =
    ∑' n, (∫⁻ x, f (weightedEmpirical n x) ∂iid μ n) * poissonMeasure μ.mass {n} := by
  change (∫⁻ a, f a ∂Measure.map draw ((poissonMeasure μ.mass).prod
      (Measure.infinitePi (fun _ : ℕ => (μ.normalize : Measure ℝ))))) = _
  rw [lintegral_map hf drawMeas, lintegral_prod (fun a => f (draw a)) (hf.comp drawMeas).aemeasurable, lintegral_countable']
  apply tsum_congr
  intro n
  congr 1
  unfold iid
  rw [← pick_law, lintegral_map (f := fun x => f (weightedEmpirical n x)) (hf.comp (empMeas n)) (pick_meas n)]
  rfl

lemma raw (μ : A) (f : A → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ a, f a ∂finitePoissonLaw μ) =
    ENNReal.ofReal (Real.exp (-(μ.mass:ℝ))) *
      ∑' n : ℕ, (∫⁻ x, f (weightedEmpirical n x) ∂Measure.pi (fun _ : Fin n => (μ : Measure ℝ))) *
        ENNReal.ofReal (1 / (n.factorial:ℝ)) := by
  rw [expand μ f hf, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro n
  have pm : Measure.pi (fun _ : Fin n => (μ : Measure ℝ)) = (μ.mass : ℝ≥0∞)^n • iid μ n := by
    apply Measure.pi_eq
    intro s _
    rw [Measure.smul_apply, smul_eq_mul, iid, Measure.pi_pi]
    have hm (t : Set ℝ) : (μ : Measure ℝ) t = (μ.mass : ℝ≥0∞) * (μ.normalize : Measure ℝ) t := by
      exact congrArg (fun z : A => (z : Measure ℝ) t) μ.self_eq_mass_smul_normalize
    simp_rw [hm]
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [pm, lintegral_smul_measure, smul_eq_mul, poissonMeasure_singleton,
    show Real.exp (-(μ.mass:ℝ)) * (μ.mass:ℝ)^n / (n.factorial:ℝ) =
      Real.exp (-(μ.mass:ℝ)) * ((μ.mass:ℝ)^n * (1 / (n.factorial:ℝ))) by ring,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_coe_nnreal]
  ac_rfl

lemma good (c : ℝ) (hc : 0 ≤ c) (n : ℕ) (x : Fin n → ℝ) :
    (weightedEmpirical n x : Measure ℝ) (Set.Ioi c) = 0 ↔
      x ∈ Set.univ.pi (fun _ => Set.Iic c) := by
  change ((↑(∑ i, mark (x i))) : Measure ℝ) (Set.Ioi c) = 0 ↔ _
  rw [FiniteMeasure.toMeasure_sum, Measure.coe_finsetSum, Finset.sum_apply,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => zero_le)]
  simp only [Finset.mem_univ, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Iic]
  apply forall_congr'
  intro i
  change ENNReal.ofReal (x i) * Measure.dirac (x i) (Set.Ioi c) = 0 ↔ _
  rw [Measure.dirac_apply' _ measurableSet_Ioi]
  by_cases h : c < x i
  · simp [Set.indicator_of_mem (Set.mem_Ioi.mpr h), h.not_ge, (ENNReal.ofReal_pos.mpr (hc.trans_lt h)).ne']
  · simp [Set.indicator_of_notMem (show x i ∉ Set.Ioi c from h), le_of_not_gt h]
end PrimeGap186.Thin
open PrimeGap186 PrimeGap186.Thin
set_option maxHeartbeats 1200000 in
theorem solution (μ ν : FiniteMeasure ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hν : (ν : Measure ℝ) = (μ : Measure ℝ).restrict (Set.Iic c))
    (f : FiniteMeasure ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ a, (if (a : Measure ℝ) (Set.Ioi c) = 0 then f a else 0) ∂finitePoissonLaw μ) =
      ENNReal.ofReal (Real.exp ((ν.mass:ℝ) - (μ.mass:ℝ))) * ∫⁻ a, f a ∂finitePoissonLaw ν := by
  have hs : MeasurableSet {a : FiniteMeasure ℝ | (a : Measure ℝ) (Set.Ioi c) = 0} :=
    ((Measure.measurable_coe measurableSet_Ioi).comp measurable_subtype_coe) (measurableSet_singleton 0)
  rw [raw μ _ (Measurable.ite hs hf measurable_const),raw ν f hf, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add, show (ν.mass:ℝ) - (μ.mass:ℝ) + -(ν.mass:ℝ) = -(μ.mass:ℝ) by ring]
  congr 1
  apply tsum_congr
  intro n
  congr 1
  rw [hν]
  rw [← Measure.restrict_pi_pi (fun _ : Fin n => (μ : Measure ℝ)) (fun _ => Set.Iic c),
    ← lintegral_indicator (MeasurableSet.univ_pi (fun _ => measurableSet_Iic))]
  apply lintegral_congr_ae
  filter_upwards with x
  change (if (weightedEmpirical n x : Measure ℝ) (Set.Ioi c) = 0 then f (weightedEmpirical n x) else 0) = _
  by_cases hx : x ∈ Set.univ.pi (fun _ => Set.Iic c)
  · rw [if_pos ((good c hc n x).mpr hx), Set.indicator_of_mem hx]
  · rw [if_neg (mt (good c hc n x).mp hx), Set.indicator_of_notMem hx]

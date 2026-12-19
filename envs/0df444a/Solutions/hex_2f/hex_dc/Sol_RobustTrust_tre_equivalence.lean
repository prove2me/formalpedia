-- Prove2me | solution 1 for RobustTrust.tre_equivalence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:36:28.637364+00:00
-- url     : https://prove2.me/submissions/a8afcda1-b318-4e7f-9361-c41af1e1b73c

import Mathlib
import Definitions.hex_c4.hex_02.Def_RobustTrust_Menus
import Definitions.hex_1d.hex_08.Def_RobustTrust_Rationalizable
import Theorems.hex_a0.hex_ef.Thm_RobustTrust_lemma_2
import Theorems.hex_e2.hex_74.Thm_RobustTrust_rr_optimal
open MeasureTheory ProbabilityTheory Set
set_option linter.style.haveILetI false

namespace RobustTrust
namespace TE
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
variable {Ω : Type} [Fintype Ω]

lemma meas_coord (ω : Ω) : Measurable (fun a : Belief Ω => a.1 ω) :=
  ((continuous_apply ω).comp continuous_subtype_val).measurable

lemma coord_mem (a : Belief Ω) (ω : Ω) : a.1 ω ∈ Icc (0:ℝ) 1 :=
  ⟨a.2.1 ω, by
    have h := a.2.2
    rw [← h]
    exact Finset.single_le_sum (fun i _ => a.2.1 i) (Finset.mem_univ ω)⟩

lemma bdd_int (ρ : Measure (Belief Ω)) [IsFiniteMeasure ρ] (f : Belief Ω → ℝ) (hf : Measurable f)
    (K : ℝ) (hK : ∀ x, |f x| ≤ K) : Integrable f ρ :=
  Integrable.of_bound hf.aestronglyMeasurable K
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hK x)

lemma inner_meas (β : ReportStrat Ω) (F : Belief Ω × Belief Ω → ℝ) (hF : Measurable F) :
    Measurable (fun s => ∫ m, F (s, m) ∂(β.1 s)) := by
  haveI := β.2
  exact (StronglyMeasurable.integral_kernel_prod_right' (κ := β.1) hF.stronglyMeasurable).measurable

lemma dot_abs_le (s : Belief Ω) (w : Ω → ℝ) : |dot s.1 w| ≤ ‖w‖ := by
  unfold dot
  calc |∑ ω, s.1 ω * w ω| ≤ ∑ ω, |s.1 ω * w ω| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ω, s.1 ω * ‖w‖ := Finset.sum_le_sum fun ω _ => by
        rw [abs_mul, abs_of_nonneg (coord_mem s ω).1]
        exact mul_le_mul_of_nonneg_left (by simpa using norm_le_pi_norm w ω) (coord_mem s ω).1
    _ = ‖w‖ := by rw [← Finset.sum_mul, s.2.2, one_mul]

lemma integrable_coord0 (τ : Measure (Belief Ω)) [IsFiniteMeasure τ] (ω : Ω) :
    Integrable (fun s : Belief Ω => s.1 ω) τ :=
  Integrable.of_bound (meas_coord ω).aestronglyMeasurable 1
    (Filter.Eventually.of_forall (fun s => by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [(coord_mem s ω).1, (coord_mem s ω).2]))

lemma comp_integral (ρ : Measure (Belief Ω)) [IsFiniteMeasure ρ] (β : ReportStrat Ω)
    (φ : Belief Ω → ℝ) (hφ : Measurable φ) (K : ℝ) (hK : ∀ x, |φ x| ≤ K) :
    ∫ m, φ m ∂(ρ.bind β.1) = ∫ s, ∫ m, φ m ∂(β.1 s) ∂ρ := by
  haveI := β.2
  have h1 : ρ.bind β.1 = (ρ ⊗ₘ β.1).snd := (Measure.snd_compProd ρ β.1).symm
  rw [h1, Measure.snd, integral_map measurable_snd.aemeasurable hφ.aestronglyMeasurable,
    Measure.integral_compProd]
  exact Integrable.of_bound (hφ.comp measurable_snd).aestronglyMeasurable K
    (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hK p.2)

noncomputable def dens (τ : Measure (Belief Ω)) (ω : Ω) : Measure (Belief Ω) :=
  τ.withDensity (fun s => ENNReal.ofReal (s.1 ω))

lemma dens_apply (τ : Measure (Belief Ω)) [IsFiniteMeasure τ] (ω : Ω) (A : Set (Belief Ω))
    (hA : MeasurableSet A) : (dens τ ω A).toReal = ∫ s in A, s.1 ω ∂τ := by
  unfold dens
  rw [withDensity_apply _ hA, integral_eq_lintegral_of_nonneg_ae]
  · exact Filter.Eventually.of_forall (fun s => (coord_mem s ω).1)
  · exact (meas_coord ω).aestronglyMeasurable

instance dens_finite (τ : Measure (Belief Ω)) [IsFiniteMeasure τ] (ω : Ω) :
    IsFiniteMeasure (dens τ ω) := by
  unfold dens
  exact isFiniteMeasure_withDensity_ofReal (integrable_coord0 τ ω).hasFiniteIntegral

lemma dens_integral (τ : Measure (Belief Ω)) [IsFiniteMeasure τ] (ω : Ω) (φ : Belief Ω → ℝ) :
    ∫ s, φ s ∂(dens τ ω) = ∫ s, s.1 ω * φ s ∂τ := by
  unfold dens
  rw [integral_withDensity_eq_integral_toReal_smul₀ ((meas_coord ω).ennreal_ofReal.aemeasurable)
    (Filter.Eventually.of_forall (fun s => ENNReal.ofReal_lt_top))]
  congr 1; funext s
  rw [ENNReal.toReal_ofReal (coord_mem s ω).1, smul_eq_mul]

lemma bind_dens_apply (τ : Measure (Belief Ω)) [IsFiniteMeasure τ] (ω : Ω) (β : ReportStrat Ω)
    (A : Set (Belief Ω)) (hA : MeasurableSet A) :
    ((dens τ ω).bind β.1 A).toReal = ∫ s, s.1 ω * (β.1 s A).toReal ∂τ := by
  haveI := β.2
  have : ((dens τ ω).bind β.1 A).toReal =
      ∫ m, A.indicator (fun _ => (1:ℝ)) m ∂((dens τ ω).bind β.1) := by
    rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
  rw [this, comp_integral _ β _ (measurable_const.indicator hA) 1 (fun x => by
    by_cases hx : x ∈ A <;> simp [hx]), dens_integral]
  congr 1; funext s
  rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]

lemma msgLaw_real (τ : Measure (Belief Ω)) [IsProbabilityMeasure τ] (α : ℝ) (hα : α ∈ Icc (0:ℝ) 1)
    (β : ReportStrat Ω) (A : Set (Belief Ω)) (hA : MeasurableSet A) :
    (msgLaw τ α β A).toReal = α * (τ A).toReal + (1 - α) * ∫ s, (β.1 s A).toReal ∂τ := by
  haveI := β.2
  unfold msgLaw
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.bind_apply hA β.1.aemeasurable, smul_eq_mul, smul_eq_mul]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_)]
  · rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hα.1,
      ENNReal.toReal_ofReal (by linarith [hα.2])]
    congr 2
    rw [integral_toReal]
    · exact (β.1.measurable_coe hA).aemeasurable
    · exact Filter.Eventually.of_forall (fun s => measure_lt_top _ _)
  · refine ne_top_of_le_ne_top (ENNReal.one_ne_top) ?_
    calc ∫⁻ s, β.1 s A ∂τ ≤ ∫⁻ _s, 1 ∂τ := lintegral_mono (fun s => prob_le_one)
      _ = 1 := by simp

section Post
variable (τ : Measure (Belief Ω)) [IsProbabilityMeasure τ] (α : ℝ) (hα : α ∈ Icc (0 : ℝ) 1)
  (β : ReportStrat Ω)

noncomputable def nu (ω : Ω) : Measure (Belief Ω) :=
  ENNReal.ofReal α • dens τ ω + ENNReal.ofReal (1 - α) • (dens τ ω).bind β.1

instance nu_finite (ω : Ω) : IsFiniteMeasure (nu τ α β ω) := by
  haveI := β.2
  unfold nu
  haveI : IsFiniteMeasure ((dens τ ω).bind β.1) := by
    constructor
    rw [Measure.bind_apply MeasurableSet.univ β.1.aemeasurable]
    simp only [measure_univ, lintegral_const, one_mul]
    exact measure_lt_top _ _
  have hfin : ∀ (c : ENNReal) (μ : Measure (Belief Ω)) [IsFiniteMeasure μ], c ≠ ⊤ →
      IsFiniteMeasure (c • μ) := fun c μ _ hc => ⟨by
    rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top _ _)⟩
  haveI := hfin (ENNReal.ofReal α) (dens τ ω) ENNReal.ofReal_ne_top
  haveI := hfin (ENNReal.ofReal (1 - α)) ((dens τ ω).bind β.1) ENNReal.ofReal_ne_top
  infer_instance

instance msgLaw_finite : IsFiniteMeasure (msgLaw τ α β) := by
  haveI := β.2
  unfold msgLaw
  haveI : IsFiniteMeasure (τ.bind β.1) := by
    constructor
    rw [Measure.bind_apply MeasurableSet.univ β.1.aemeasurable]
    simp
  have hfin : ∀ (c : ENNReal) (μ : Measure (Belief Ω)) [IsFiniteMeasure μ], c ≠ ⊤ →
      IsFiniteMeasure (c • μ) := fun c μ _ hc => ⟨by
    rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top _ _)⟩
  haveI := hfin (ENNReal.ofReal α) τ ENNReal.ofReal_ne_top
  haveI := hfin (ENNReal.ofReal (1 - α)) (τ.bind β.1) ENNReal.ofReal_ne_top
  infer_instance

include hα

lemma nu_real (ω : Ω) (A : Set (Belief Ω)) (hA : MeasurableSet A) :
    (nu τ α β ω A).toReal = α * ∫ s in A, s.1 ω ∂τ + (1 - α) * ∫ s, s.1 ω * (β.1 s A).toReal ∂τ := by
  haveI := β.2
  haveI : IsFiniteMeasure ((dens τ ω).bind β.1) := by
    constructor
    rw [Measure.bind_apply MeasurableSet.univ β.1.aemeasurable]
    simp only [measure_univ, lintegral_const, one_mul]
    exact measure_lt_top _ _
  unfold nu
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hα.1,
    ENNReal.toReal_ofReal (by linarith [hα.2]), dens_apply τ ω A hA, bind_dens_apply τ ω β A hA]

lemma nu_sum (A : Set (Belief Ω)) (hA : MeasurableSet A) :
    ∑ ω, (nu τ α β ω A).toReal = (msgLaw τ α β A).toReal := by
  haveI := β.2
  simp_rw [nu_real τ α hα β _ A hA]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, msgLaw_real τ α hα β A hA]
  have h1 : ∑ ω, ∫ s in A, s.1 ω ∂τ = (τ A).toReal := by
    rw [← integral_finsetSum _ fun ω _ => (integrable_coord0 τ ω).integrableOn]
    rw [show (fun s : Belief Ω => ∑ ω, s.1 ω) = fun _ => (1:ℝ) from funext fun s => s.2.2]
    rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
  have h2 : ∑ ω, ∫ s, s.1 ω * (β.1 s A).toReal ∂τ = ∫ s, (β.1 s A).toReal ∂τ := by
    rw [← integral_finsetSum _ fun ω _ => ?_]
    · congr 1; funext s; rw [← Finset.sum_mul, s.2.2, one_mul]
    · refine Integrable.of_bound (((meas_coord ω).mul
        (β.1.measurable_coe hA).ennreal_toReal)).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun s => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (coord_mem s ω).1,
        abs_of_nonneg ENNReal.toReal_nonneg]
      have h1 := (coord_mem s ω).2
      have h2 : (β.1 s A).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by simpa using prob_le_one (μ := β.1 s) (s := A))
      nlinarith [ENNReal.toReal_nonneg (a := β.1 s A), (coord_mem s ω).1]
  rw [h1, h2]

lemma nu_ac (ω : Ω) : nu τ α β ω ≪ msgLaw τ α β := by
  refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
  have h1 := nu_sum τ α hα β A hA
  rw [h0, ENNReal.toReal_zero] at h1
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun ω _ => ENNReal.toReal_nonneg)).1 h1 ω
    (Finset.mem_univ _)
  rcases (ENNReal.toReal_eq_zero_iff _).1 h2 with h | h
  · exact h
  · exact absurd h (measure_ne_top _ _)

omit hα in
noncomputable def pw (ω : Ω) (m : Belief Ω) : ℝ :=
  ((nu τ α β ω).rnDeriv (msgLaw τ α β) m).toReal

lemma pw_set (ω : Ω) (A : Set (Belief Ω)) :
    ∫ m in A, pw τ α β ω m ∂(msgLaw τ α β) = (nu τ α β ω A).toReal := by
  unfold pw
  rw [Measure.setIntegral_toReal_rnDeriv (nu_ac τ α hα β ω) A, measureReal_def]

omit hα in
lemma pw_int (ω : Ω) : Integrable (pw τ α β ω) (msgLaw τ α β) :=
  Measure.integrable_toReal_rnDeriv

omit hα in
lemma pw_meas (ω : Ω) : Measurable (pw τ α β ω) :=
  (Measure.measurable_rnDeriv _ _).ennreal_toReal

omit hα in
lemma abs_coord_mul {ω : Ω} (s : Belief Ω) (x B : ℝ) (hx : |x| ≤ B) : |s.1 ω * x| ≤ B := by
  rw [abs_mul, abs_of_nonneg (coord_mem s ω).1]
  have := abs_nonneg x
  nlinarith [(coord_mem s ω).2]

omit hα in
lemma abs_int_le (μ : Measure (Belief Ω)) [IsProbabilityMeasure μ] (f : Belief Ω → ℝ) (B : ℝ)
    (hB : ∀ x, |f x| ≤ B) : |∫ x, f x ∂μ| ≤ B := by
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := B)
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hB x)
  simpa using this

lemma nu_integral (ω : Ω) (f : Belief Ω → ℝ) (hf : Measurable f) (B : ℝ) (hB : ∀ x, |f x| ≤ B) :
    ∫ m, f m ∂(nu τ α β ω) =
      α * ∫ s, s.1 ω * f s ∂τ + (1 - α) * ∫ s, s.1 ω * ∫ m, f m ∂(β.1 s) ∂τ := by
  haveI := β.2
  haveI : IsFiniteMeasure ((dens τ ω).bind β.1) := by
    constructor
    rw [Measure.bind_apply MeasurableSet.univ β.1.aemeasurable]
    simp only [measure_univ, lintegral_const, one_mul]
    exact measure_lt_top _ _
  have hi1 : Integrable f (dens τ ω) := bdd_int _ f hf B hB
  have hi2 : Integrable f ((dens τ ω).bind β.1) := bdd_int _ f hf B hB
  unfold nu
  rw [integral_add_measure (hi1.smul_measure ENNReal.ofReal_ne_top)
    (hi2.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal hα.1, ENNReal.toReal_ofReal (by linarith [hα.2]), smul_eq_mul,
    smul_eq_mul, dens_integral, comp_integral _ β f hf B hB, dens_integral]

lemma payoff_eq (h : Belief Ω → Ω → ℝ) (hm : Measurable h) (B : ℝ)
    (hB : ∀ m ω, |h m ω| ≤ B) :
    payoffVg τ α β h = ∫ m, ∑ ω, pw τ α β ω m * h m ω ∂(msgLaw τ α β) := by
  haveI := β.2
  have hcm : ∀ ω, Measurable fun m => h m ω := fun ω => (measurable_pi_apply ω).comp hm
  haveI : ∀ ω, (nu τ α β ω).HaveLebesgueDecomposition (msgLaw τ α β) := fun ω =>
    Measure.haveLebesgueDecomposition_of_sigmaFinite _ _
  have hint : ∀ ω, Integrable (fun m => pw τ α β ω m * h m ω) (msgLaw τ α β) := fun ω =>
    (integrable_toReal_rnDeriv_mul_iff (nu_ac τ α hα β ω)).2
      (bdd_int _ _ (hcm ω) B (fun m => hB m ω))
  rw [integral_finsetSum _ fun ω _ => hint ω]
  have h2 : ∀ ω, ∫ m, pw τ α β ω m * h m ω ∂(msgLaw τ α β) = ∫ m, h m ω ∂(nu τ α β ω) := fun ω => by
    have := integral_rnDeriv_smul (μ := nu τ α β ω) (ν := msgLaw τ α β) (f := fun m => h m ω)
      (nu_ac τ α hα β ω)
    simpa [pw, smul_eq_mul] using this
  simp_rw [h2, nu_integral τ α hα β _ _ (hcm _) B (fun m => hB m _)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  unfold payoffVg dot
  have hinner : ∀ ω, Measurable fun s => ∫ m, h m ω ∂(β.1 s) := fun ω =>
    inner_meas β (fun p => h p.2 ω) ((hcm ω).comp measurable_snd)
  congr 2
  · exact integral_finsetSum (f := fun ω (s : Belief Ω) => s.1 ω * h s ω) _
      fun ω _ => bdd_int τ _ ((meas_coord ω).mul (hcm ω)) B (fun s => abs_coord_mul s _ B (hB s ω))
  · have : ∀ s : Belief Ω, ∫ m, ∑ ω, s.1 ω * h m ω ∂(β.1 s) = ∑ ω, s.1 ω * ∫ m, h m ω ∂(β.1 s) :=
      fun s => by
        rw [integral_finsetSum _ fun ω _ => (bdd_int _ _ (hcm ω) B (fun m => hB m ω)).const_mul _]
        simp_rw [integral_const_mul]
    simp_rw [this]
    exact integral_finsetSum (f := fun ω (s : Belief Ω) => s.1 ω * ∫ m, h m ω ∂(β.1 s)) _
      fun ω _ => bdd_int τ _ ((meas_coord ω).mul (hinner ω)) B
        (fun s => abs_coord_mul s _ B (abs_int_le _ _ B fun m => hB m ω))

/-- The payoff written with an arbitrary version `p` of the posterior. -/
lemma payoff_eq_post (p : Belief Ω → Belief Ω) (hp : IsPosterior τ α β p)
    (h : Belief Ω → Ω → ℝ) (hm : Measurable h) (B : ℝ) (hB : ∀ m ω, |h m ω| ≤ B) :
    payoffVg τ α β h = ∫ m, dot (p m).1 (h m) ∂(msgLaw τ α β) := by
  rw [payoff_eq τ α hα β h hm B hB]
  have hae : ∀ ω, (fun m => (p m).1 ω) =ᵐ[msgLaw τ α β] pw τ α β ω := fun ω => by
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
      (fun A _ _ => (bdd_int _ (fun m => (p m).1 ω) ((meas_coord ω).comp hp.1) 1 (fun m => by
        rw [abs_le]; constructor <;> linarith [(coord_mem (p m) ω).1, (coord_mem (p m) ω).2])).integrableOn)
      (fun A _ _ => (pw_int τ α β ω).integrableOn) fun A hA _ => ?_
    rw [pw_set τ α hα β ω A, nu_real τ α hα β ω A hA, hp.2 ω A hA]
  have hall : ∀ᵐ m ∂(msgLaw τ α β), ∀ ω, (p m).1 ω = pw τ α β ω m := by
    rw [ae_all_iff]; exact hae
  refine integral_congr_ae ?_
  filter_upwards [hall] with m hm
  unfold dot
  exact Finset.sum_congr rfl fun ω _ => by rw [hm ω]

end Post

end TE
end RobustTrust

open RobustTrust RobustTrust.TE in
theorem solution {Ω : Type} [Fintype Ω] (D : DecisionProblem Ω) (hD : D.IsAdmissible)
    (hreg : IsRegular D) (μ₀ : Belief Ω) (τ : Measure (Belief Ω)) (hτ : IsAdviserInfo μ₀ τ)
    (α : ℝ) (hα : α ∈ Icc (0 : ℝ) 1) (σs : AgentStrat D) (βs : ReportStrat Ω)
    (p : Belief Ω → Belief Ω) (T : Set (Belief Ω)) (P : Belief Ω → Belief Ω)
    (hβM : ∀ s ∈ adviserSupport τ, βs.1 s (adviserSupport τ)ᶜ = 0)
    (hadv : IsAdversarial D τ α σs βs) (hp : IsPosterior τ α βs p)
    (hbo : ∀ m, IsBayesOptimal D (p m) (privAt D σs m)) (htrs : IsTRS D σs T P) :
    IsOptimal D τ α σs ∧ ∀ σ : AgentStrat D, IsOptimal D τ α σ →
      ∃ σ' : AgentStrat D, IsTRS D σ' T P ∧ IsRR D τ α σ' ∧ Equivalent D τ α σ σ' := by
  classical
  haveI : IsProbabilityMeasure τ := hτ.1
  haveI := βs.2
  haveI : Nonempty (ReportStrat Ω) := ⟨βs⟩
  obtain ⟨hopt, hsad⟩ := rr_optimal D hD μ₀ τ hτ α hα σs βs p hβM hadv hp
    (Filter.Eventually.of_forall fun m _ => hbo m)
  refine ⟨hopt, fun σ hσ => ?_⟩
  have hW := lemma_2 D hD
  obtain ⟨B, hB⟩ : ∃ B, ∀ w ∈ feasibleProfiles D, ‖w‖ ≤ B := by
    obtain ⟨B, hB⟩ := hW.1.isBounded.subset_closedBall 0
    exact ⟨B, fun w hw => by simpa using hB hw⟩
  have hprof : ∀ σ0 : AgentStrat D, IsProfileMap D (stratProfile D σ0) := hW.2.2.1
  have hcoord : ∀ σ0 : AgentStrat D, ∀ m ω, |stratProfile D σ0 m ω| ≤ B := fun σ0 m ω =>
    (show |stratProfile D σ0 m ω| ≤ ‖stratProfile D σ0 m‖ by
      simpa using norm_le_pi_norm (stratProfile D σ0 m) ω).trans (hB _ ((hprof σ0).2 m))
  have hdotB : ∀ σ0 : AgentStrat D, ∀ s m : Belief Ω, |dot s.1 (stratProfile D σ0 m)| ≤ B :=
    fun σ0 s m => (dot_abs_le s _).trans (hB _ ((hprof σ0).2 m))
  -- bound for payoffV
  have hVabs : ∀ (σ0 : AgentStrat D) (β : ReportStrat Ω), |payoffV D τ α β σ0| ≤ B := by
    intro σ0 β
    haveI := β.2
    unfold payoffV
    have h1 : |∫ s, dot s.1 (stratProfile D σ0 s) ∂τ| ≤ B := abs_int_le τ _ B fun s => hdotB σ0 s s
    have h2 : |∫ s, ∫ m, dot s.1 (stratProfile D σ0 m) ∂(β.1 s) ∂τ| ≤ B :=
      abs_int_le τ _ B fun s => abs_int_le _ _ B fun m => hdotB σ0 s m
    have ha : 0 ≤ 1 - α := by linarith [hα.2]
    calc |α * ∫ s, dot s.1 (stratProfile D σ0 s) ∂τ +
          (1 - α) * ∫ s, ∫ m, dot s.1 (stratProfile D σ0 m) ∂(β.1 s) ∂τ|
        ≤ |α * ∫ s, dot s.1 (stratProfile D σ0 s) ∂τ| +
          |(1 - α) * ∫ s, ∫ m, dot s.1 (stratProfile D σ0 m) ∂(β.1 s) ∂τ| := abs_add_le _ _
      _ = α * |∫ s, dot s.1 (stratProfile D σ0 s) ∂τ| +
          (1 - α) * |∫ s, ∫ m, dot s.1 (stratProfile D σ0 m) ∂(β.1 s) ∂τ| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hα.1, abs_of_nonneg ha]
      _ ≤ α * B + (1 - α) * B := add_le_add (mul_le_mul_of_nonneg_left h1 hα.1)
          (mul_le_mul_of_nonneg_left h2 ha)
      _ = B := by ring
  have hbdd : ∀ σ0 : AgentStrat D, BddBelow (Set.range fun β => payoffV D τ α β σ0) :=
    fun σ0 => ⟨-B, by
      rintro _ ⟨β, rfl⟩; have := hVabs σ0 β; rw [abs_le] at this; exact this.1⟩
  have hwcs : worstCase D τ α σs = payoffV D τ α βs σs :=
    le_antisymm (ciInf_le (hbdd σs) βs) (le_ciInf hadv)
  have hwc_le : worstCase D τ α σ ≤ payoffV D τ α βs σ := ciInf_le (hbdd σ) βs
  have h1 := hσ σs
  have h2 := (hsad σ βs).1
  have hVeq : payoffV D τ α βs σ = payoffV D τ α βs σs := by linarith
  have hadvσ : IsAdversarial D τ α σ βs := fun β => by
    have := ciInf_le (hbdd σ) β
    have h3 : worstCase D τ α σ = payoffV D τ α βs σ := by linarith
    unfold worstCase at h3
    linarith
  -- a.e. Bayes-optimality of σ under the message law
  set q := msgLaw τ α βs
  have hpe : ∀ σ0 : AgentStrat D, payoffV D τ α βs σ0 =
      ∫ m, dot (p m).1 (stratProfile D σ0 m) ∂q := fun σ0 =>
    payoff_eq_post τ α hα βs p hp (stratProfile D σ0) (hprof σ0).1 B (hcoord σ0)
  have hdotm : ∀ σ0 : AgentStrat D, Measurable fun m => dot (p m).1 (stratProfile D σ0 m) := by
    intro σ0
    unfold dot
    exact Finset.measurable_sum _ fun ω _ => ((meas_coord ω).comp hp.1).mul
      ((measurable_pi_apply ω).comp (hprof σ0).1)
  set f : Belief Ω → ℝ := fun m => dot (p m).1 (stratProfile D σs m) - dot (p m).1 (stratProfile D σ m)
  have hfint : Integrable f q := by
    refine bdd_int q f ((hdotm σs).sub (hdotm σ)) (B + B) fun m => ?_
    exact (abs_sub _ _).trans (add_le_add (hdotB σs _ _) (hdotB σ _ _))
  have hfnn : ∀ m, 0 ≤ f m := fun m => by
    have := hbo m (privAt D σ m)
    simp only [f]
    unfold privPayoff at this
    exact sub_nonneg.2 this
  have hf0 : f =ᵐ[q] 0 := by
    have hnn : 0 ≤ᵐ[q] f := Filter.Eventually.of_forall hfnn
    refine (integral_eq_zero_iff_of_nonneg_ae hnn hfint).1 ?_
    simp only [f]
    rw [integral_sub (bdd_int q _ (hdotm σs) B fun m => hdotB σs _ _)
      (bdd_int q _ (hdotm σ) B fun m => hdotB σ _ _), ← hpe, ← hpe, hVeq, sub_self]
  set G : Set (Belief Ω) := {m | stratProfile D σ m = stratProfile D σs m}
  have hG : MeasurableSet G := by
    have : G = ⋂ ω, {m | stratProfile D σ m ω = stratProfile D σs m ω} := by
      ext m; simp only [G, mem_setOf_eq, mem_iInter]; exact funext_iff
    rw [this]
    exact MeasurableSet.iInter fun ω => measurableSet_eq_fun
      ((measurable_pi_apply ω).comp (hprof σ).1) ((measurable_pi_apply ω).comp (hprof σs).1)
  have hqG : q Gᶜ = 0 := by
    have : ∀ᵐ m ∂q, m ∈ G := by
      filter_upwards [hf0] with m hm
      simp only [f, Pi.zero_apply, sub_eq_zero] at hm
      have hbo' : IsBayesOptimal D (p m) (privAt D σ m) := fun σ' => by
        have := hbo m σ'
        unfold privPayoff at this ⊢
        unfold stratProfile at hm
        linarith
      exact hreg.1 (p m) _ _ hbo' (hbo m)
    exact ae_iff.1 this
  -- the modified strategy
  have hGU : MeasurableSet (G ×ˢ (univ : Set D.Θ)) := hG.prod MeasurableSet.univ
  haveI := σ.2
  haveI := σs.2
  let σ' : AgentStrat D := ⟨Kernel.piecewise hGU σ.1 σs.1, inferInstance⟩
  have hpriv : ∀ m, privAt D σ' m = if m ∈ G then privAt D σ m else privAt D σs m := by
    intro m
    by_cases hm : m ∈ G
    · rw [if_pos hm]; apply Subtype.ext; ext θ : 1
      simp only [privAt, σ', Kernel.comap_apply, Kernel.piecewise_apply, mem_prod, hm, mem_univ,
        and_self, if_true]
    · rw [if_neg hm]; apply Subtype.ext; ext θ : 1
      simp only [privAt, σ', Kernel.comap_apply, Kernel.piecewise_apply, mem_prod, hm, false_and,
        if_false]
  have hprof' : ∀ m, stratProfile D σ' m = stratProfile D σs m := by
    intro m
    unfold stratProfile
    rw [hpriv m]
    by_cases hm : m ∈ G
    · rw [if_pos hm]; exact hm
    · rw [if_neg hm]
  have hpp : ∀ m μ, privPayoff D (privAt D σ' m) μ = privPayoff D (privAt D σs m) μ := by
    intro m μ; unfold privPayoff; rw [← stratProfile, ← stratProfile, hprof']
  have hbo' : ∀ m μ, IsBayesOptimal D μ (privAt D σs m) → IsBayesOptimal D μ (privAt D σ' m) :=
    fun m μ h σ0 => by rw [hpp]; exact h σ0
  have hV' : ∀ β, payoffV D τ α β σ' = payoffV D τ α β σs := by
    intro β; unfold payoffV; simp_rw [hprof']
  refine ⟨σ', ?_, ?_, ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := htrs
    exact ⟨h1, h2, h3, fun m hm => hbo' m m (h4 m hm),
      fun m hm => ⟨(h5 m hm).1, hbo' m _ (h5 m hm).2⟩⟩
  · exact ⟨βs, p, hβM, fun β => by rw [hV', hV']; exact hadv β, hp, fun m _ => hbo' m _ (hbo m)⟩
  · refine ⟨βs, βs, hadvσ, fun β => by rw [hV', hV']; exact hadv β, fun ω S _ => ?_⟩
    -- a.e. agreement
    have hτG : α ≠ 0 → τ Gᶜ = 0 := fun h0 => by
      have : q Gᶜ = ENNReal.ofReal α * τ Gᶜ + ENNReal.ofReal (1 - α) * (τ.bind βs.1) Gᶜ := by
        simp only [q, msgLaw, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
      rw [hqG] at this
      have h' := (add_eq_zero.1 this.symm).1
      rcases mul_eq_zero.1 h' with h | h
      · exact absurd (ENNReal.ofReal_eq_zero.1 h) (by
          intro h2; exact h0 (le_antisymm h2 hα.1))
      · exact h
    have hbG : α ≠ 1 → ∀ᵐ s ∂τ, βs.1 s Gᶜ = 0 := fun h1 => by
      have : q Gᶜ = ENNReal.ofReal α * τ Gᶜ + ENNReal.ofReal (1 - α) * (τ.bind βs.1) Gᶜ := by
        simp only [q, msgLaw, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
      rw [hqG] at this
      have h' := (add_eq_zero.1 this.symm).2
      rcases mul_eq_zero.1 h' with h | h
      · exact absurd (ENNReal.ofReal_eq_zero.1 h) (by intro h2; exact h1 (by linarith [hα.2]))
      · rw [Measure.bind_apply hG.compl βs.1.aemeasurable] at h
        exact (lintegral_eq_zero_iff (βs.1.measurable_coe hG.compl)).1 h
    set X : AgentStrat D → Belief Ω → ℝ := fun σ0 m =>
      ∫ θ, ∫ a, S.indicator (fun _ => (1 : ℝ)) (θ, m, a) ∂(σ0.1 (m, θ)) ∂(D.f ω) with hX
    have hXG : ∀ m ∈ G, X σ m = X σ' m := by
      intro m hm
      simp only [X]
      congr 1; funext θ
      have : σ'.1 (m, θ) = σ.1 (m, θ) := by
        simp only [σ', Kernel.piecewise_apply, mem_prod, hm, mem_univ, and_self, if_true]
      rw [this]
    have e1 : ∀ σ0 : AgentStrat D, outcomeProb D τ α βs σ0 ω S =
        ∫ s, s.1 ω * (α * X σ0 s + (1 - α) * ∫ m, X σ0 m ∂(βs.1 s)) ∂τ := fun σ0 => rfl
    rw [e1, e1]
    refine integral_congr_ae ?_
    have hA : ∀ᵐ s ∂τ, α * X σ s = α * X σ' s := by
      by_cases h0 : α = 0
      · exact Filter.Eventually.of_forall fun s => by rw [h0, zero_mul, zero_mul]
      · have := hτG h0
        have hae : ∀ᵐ s ∂τ, s ∈ G := by
          rw [ae_iff]; simpa [compl_def] using this
        filter_upwards [hae] with s hs
        rw [hXG s hs]
    have hB' : ∀ᵐ s ∂τ, (1 - α) * ∫ m, X σ m ∂(βs.1 s) = (1 - α) * ∫ m, X σ' m ∂(βs.1 s) := by
      by_cases h1 : α = 1
      · exact Filter.Eventually.of_forall fun s => by rw [h1, sub_self, zero_mul, zero_mul]
      · filter_upwards [hbG h1] with s hs
        congr 1
        refine integral_congr_ae ?_
        have hae : ∀ᵐ m ∂(βs.1 s), m ∈ G := by
          rw [ae_iff]; simpa [compl_def] using hs
        filter_upwards [hae] with m hm
        exact hXG m hm
    filter_upwards [hA, hB'] with s h1 h2
    rw [h1, h2]


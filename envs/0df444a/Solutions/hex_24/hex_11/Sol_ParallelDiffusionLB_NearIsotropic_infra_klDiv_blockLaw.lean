-- Prove2me | solution 1 for ParallelDiffusionLB.NearIsotropic.infra_klDiv_blockLaw
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T22:55:23.426798+00:00
-- url     : https://prove2.me/submissions/66f608a0-418d-4413-8a77-c783725948e8

import Definitions.hex_35.hex_fe.Def_ParallelDiffusionLB_NearIsotropic_Product
import Theorems.hex_c7.hex_5e.Thm_ParallelDiffusionLB_NearIsotropic_infra_uniform_laws
import Theorems.hex_49.hex_5b.Thm_ParallelDiffusionLB_NearIsotropic_infra_smoothLaw_density
import Theorems.hex_9d.hex_c1.Thm_ParallelDiffusionLB_NearIsotropic_infra_logLikelihood_coord
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
noncomputable section
open ParallelDiffusionLB.NearIsotropic

lemma F5_sum_prod {ι α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (s : Finset ι)
    (μ : ι → Measure α) [∀ i, IsFiniteMeasure (μ i)] (ν : Measure β) [SFinite ν] :
    (∑ i ∈ s, μ i).prod ν = ∑ i ∈ s, (μ i).prod ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have : IsFiniteMeasure (∑ i ∈ s, μ i) := by
      constructor; rw [Measure.coe_finsetSum, Finset.sum_apply]
      exact ENNReal.sum_lt_top.2 (fun i _ => measure_lt_top _ _)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.add_prod, ih]

lemma F5_map_sum {ι α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (s : Finset ι)
    (μ : ι → Measure α) (f : α → β) (hf : Measurable f) :
    (∑ i ∈ s, μ i).map f = ∑ i ∈ s, (μ i).map f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.map_add _ _ hf, ih]

lemma F5_blockLaw_eq {m : ℕ} (S : Finset (Cube m)) (τ : ℝ) :
    blockLaw S τ = (S.card : ℝ≥0∞)⁻¹ •
      ∑ y ∈ S, (stdGaussian (E m)).map (fun z => vertex y + τ • z) := by
  have hf : Measurable (fun p : E m × E m => p.1 + τ • p.2) := by fun_prop
  unfold blockLaw smoothLaw codePrior uniformFinset
  rw [Measure.map_smul, F5_map_sum _ _ _ (measurable_of_countable _), Measure.prod_smul_left,
    F5_sum_prod, Measure.map_smul, F5_map_sum _ _ _ hf]
  congr 1
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Measure.map_dirac' (measurable_of_countable (vertex (m := m))), Measure.dirac_prod, Measure.map_map hf (by fun_prop)]
  rfl

lemma F5_vertex_inj {m : ℕ} : Function.Injective (vertex (m := m)) := by
  intro a b h
  funext i
  have := congrArg (fun v : E m => v i) h
  simp only [vertex] at this
  by_cases ha : a i <;> by_cases hb : b i <;> simp_all <;> norm_num at this

lemma F5_gd_pos {m : ℕ} {τ : ℝ} (hτ : 0 < τ) (u : E m) : 0 < gaussianDensity m τ u := by
  unfold gaussianDensity
  have : 0 < Real.sqrt (2 * Real.pi) * τ := by positivity
  positivity

lemma F5_gd_le {m : ℕ} {τ : ℝ} (hτ : 0 < τ) (u : E m) :
    gaussianDensity m τ u ≤ (Real.sqrt (2 * Real.pi) * τ) ^ (-(m : ℤ)) := by
  unfold gaussianDensity
  have h0 : 0 < Real.sqrt (2 * Real.pi) * τ := by positivity
  have h1 : Real.exp (-‖u‖ ^ 2 / (2 * τ ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ ‖u‖ ^ 2 / (2 * τ ^ 2) := by positivity
    rw [neg_div]; linarith
  have h2 : 0 < (Real.sqrt (2 * Real.pi) * τ) ^ (-(m : ℤ)) := zpow_pos h0 _
  nlinarith

lemma F5_gd_smul {m : ℕ} {τ : ℝ} (hτ : 0 < τ) (z : E m) :
    gaussianDensity m τ (τ • z) = (Real.sqrt (2 * Real.pi) * τ) ^ (-(m : ℤ)) *
      Real.exp (-‖z‖ ^ 2 / 2) := by
  unfold gaussianDensity
  congr 2
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hτ]
  field_simp

lemma F5_gd_meas {m : ℕ} (τ : ℝ) (c : E m) : Measurable (fun x : E m => gaussianDensity m τ (x - c)) := by
  unfold gaussianDensity; fun_prop

/-- the dummy layout, used to instantiate `infra_uniform_laws` -/
def F5_L : Layout := ⟨1, 1, 0, by norm_num, by norm_num⟩

lemma F5_codePrior {m : ℕ} (T : Finset (Cube m)) : codePrior T = uniformFinset (T.image vertex) :=
  (infra_uniform_laws F5_L (fun _ => ∅) (fun _ => 0) m T).1

lemma F5_cubePrior (m : ℕ) : cubePrior m = uniformFinset ((Finset.univ : Finset (Cube m)).image vertex) :=
  (infra_uniform_laws F5_L (fun _ => ∅) (fun _ => 0) m ∅).2.1

/-- explicit formula for the cube density -/
lemma F5_q_eq {m : ℕ} {τ : ℝ} (hτ : 0 < τ) (x : E m) :
    smoothDensity (cubePrior m) τ x =
      ((2 : ℝ) ^ m)⁻¹ * ∑ y : Cube m, gaussianDensity m τ (x - vertex y) := by
  rw [F5_cubePrior, (infra_smoothLaw_density _ τ hτ).2, Finset.card_image_of_injective _ F5_vertex_inj,
    Finset.sum_image (fun a _ b _ h => F5_vertex_inj h)]
  simp [Finset.card_univ, Fintype.card_fun, Fintype.card_bool]

lemma F5_q_pos {m : ℕ} {τ : ℝ} (hτ : 0 < τ) (x : E m) : 0 < smoothDensity (cubePrior m) τ x := by
  rw [F5_q_eq hτ]
  have : 0 < ∑ y : Cube m, gaussianDensity m τ (x - vertex y) :=
    Finset.sum_pos (fun y _ => F5_gd_pos hτ _) Finset.univ_nonempty
  positivity

lemma F5_q_le {m : ℕ} {τ : ℝ} (hτ : 0 < τ) (x : E m) :
    smoothDensity (cubePrior m) τ x ≤ (Real.sqrt (2 * Real.pi) * τ) ^ (-(m : ℤ)) := by
  rw [F5_q_eq hτ]
  have h := Finset.sum_le_sum (fun y (_ : y ∈ (Finset.univ : Finset (Cube m))) => F5_gd_le hτ (x - vertex y))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul] at h
  push_cast at h
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  calc ((2 : ℝ) ^ m)⁻¹ * ∑ y : Cube m, gaussianDensity m τ (x - vertex y)
      ≤ ((2 : ℝ) ^ m)⁻¹ * (2 ^ m * (Real.sqrt (2 * Real.pi) * τ) ^ (-(m : ℤ))) := by gcongr
    _ = _ := by field_simp

lemma F5_lik_eq {m : ℕ} {τ : ℝ} (hτ : 0 < τ) (y : Cube m) :
    (fun x => likelihood τ y x) = fun x => gaussianDensity m τ (x - vertex y) /
      (((2 : ℝ) ^ m)⁻¹ * ∑ y' : Cube m, gaussianDensity m τ (x - vertex y')) := by
  funext x; unfold likelihood; rw [F5_q_eq hτ]

lemma F5_lik_meas {m : ℕ} {τ : ℝ} (hτ : 0 < τ) (y : Cube m) : Measurable (fun x => likelihood τ y x) := by
  rw [F5_lik_eq hτ]
  exact (F5_gd_meas τ _).div (measurable_const.mul (Finset.measurable_sum _ (fun y' _ => F5_gd_meas τ _)))

lemma F5_lik_le {m : ℕ} {τ : ℝ} (hτ : 0 < τ) (y : Cube m) (x : E m) : likelihood τ y x ≤ 2 ^ m := by
  have h := (infra_logLikelihood_coord m τ hτ).2.1 x
  rw [← h]
  exact Finset.single_le_sum (fun y' _ => ((infra_logLikelihood_coord m τ hτ).1 y' x).1.le) (Finset.mem_univ y)

lemma F5_lik_lower {m : ℕ} {τ : ℝ} (hτ : 0 < τ) (y : Cube m) (z : E m) :
    Real.exp (-‖z‖ ^ 2 / 2) ≤ likelihood τ y (vertex y + τ • z) := by
  unfold likelihood
  rw [add_sub_cancel_left, F5_gd_smul hτ, le_div_iff₀ (F5_q_pos hτ _)]
  have := F5_q_le hτ (vertex y + τ • z)
  have : 0 < Real.exp (-‖z‖ ^ 2 / 2) := Real.exp_pos _
  nlinarith

lemma F5_isProb_uniform {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] (C : Finset α)
    (hC : C.Nonempty) : IsProbabilityMeasure (uniformFinset C) := by
  constructor
  unfold uniformFinset
  rw [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply]
  simp only [Measure.dirac_apply_of_mem (Set.mem_univ _), Finset.sum_const, nsmul_eq_mul, mul_one, smul_eq_mul]
  have : (C.card : ℝ≥0∞) ≠ 0 := by simp [hC.ne_empty]
  exact ENNReal.inv_mul_cancel this (by simp)

lemma F5_isProb_smooth {d : ℕ} (μ : Measure (E d)) [IsProbabilityMeasure μ] (τ : ℝ) :
    IsProbabilityMeasure (smoothLaw μ τ) := by
  unfold smoothLaw
  exact Measure.isProbabilityMeasure_map (by fun_prop)

lemma F5_isProb_block {m : ℕ} (S : Finset (Cube m)) (hS : S.Nonempty) (τ : ℝ) :
    IsProbabilityMeasure (blockLaw S τ) := by
  unfold blockLaw
  rw [F5_codePrior]
  haveI := F5_isProb_uniform _ (hS.image vertex)
  exact F5_isProb_smooth _ _

lemma F5_isProb_null (m : ℕ) (τ : ℝ) : IsProbabilityMeasure (nullLaw m τ) := by
  unfold nullLaw
  rw [F5_cubePrior]
  haveI := F5_isProb_uniform _ ((Finset.univ_nonempty (α := Cube m)).image vertex)
  exact F5_isProb_smooth _ _

/-- the likelihood ratio `p^S/q` -/
def F5_r {m : ℕ} (S : Finset (Cube m)) (τ : ℝ) (x : E m) : ℝ :=
  (S.card : ℝ)⁻¹ * ∑ y ∈ S, likelihood τ y x

lemma F5_r_meas {m : ℕ} (S : Finset (Cube m)) {τ : ℝ} (hτ : 0 < τ) : Measurable (F5_r S τ) := by
  unfold F5_r
  exact measurable_const.mul (Finset.measurable_sum _ (fun y _ => F5_lik_meas hτ y))

lemma F5_r_pos {m : ℕ} {S : Finset (Cube m)} (hS : S.Nonempty) {τ : ℝ} (hτ : 0 < τ) (x : E m) :
    0 < F5_r S τ x := by
  unfold F5_r
  have : 0 < ∑ y ∈ S, likelihood τ y x :=
    Finset.sum_pos (fun y _ => ((infra_logLikelihood_coord m τ hτ).1 y x).1) hS
  have : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  positivity

lemma F5_log_r_bound {m : ℕ} {S : Finset (Cube m)} (hS : S.Nonempty) {τ : ℝ} (hτ : 0 < τ)
    {y : Cube m} (hy : y ∈ S) (z : E m) :
    ‖Real.log (F5_r S τ (vertex y + τ • z))‖ ≤
      (m * Real.log 2 + Real.log S.card) + ‖z‖ ^ 2 / 2 := by
  have hn : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hn1 : (1 : ℝ) ≤ S.card := by exact_mod_cast hS.card_pos
  set x := vertex y + τ • z
  have hpos := F5_r_pos hS hτ x
  have hup : F5_r S τ x ≤ 2 ^ m := by
    unfold F5_r
    have h := Finset.sum_le_sum (fun y' (_ : y' ∈ S) => F5_lik_le hτ y' x)
    simp only [Finset.sum_const, nsmul_eq_mul] at h
    calc (S.card : ℝ)⁻¹ * ∑ y ∈ S, likelihood τ y x ≤ (S.card : ℝ)⁻¹ * (S.card * 2 ^ m) := by gcongr
      _ = 2 ^ m := by field_simp
  have hlow : (S.card : ℝ)⁻¹ * Real.exp (-‖z‖ ^ 2 / 2) ≤ F5_r S τ x := by
    unfold F5_r
    gcongr
    exact (F5_lik_lower hτ y z).trans
      (Finset.single_le_sum (fun y' _ => ((infra_logLikelihood_coord m τ hτ).1 y' x).1.le) hy)
  have hl1 : Real.log (F5_r S τ x) ≤ m * Real.log 2 := by
    rw [← Real.log_pow]; exact Real.log_le_log hpos hup
  have hl2 : -Real.log S.card - ‖z‖ ^ 2 / 2 ≤ Real.log (F5_r S τ x) := by
    have := Real.log_le_log (by positivity) hlow
    rw [Real.log_mul (by positivity) (by positivity), Real.log_inv, Real.log_exp] at this
    linarith
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlogn : 0 ≤ Real.log S.card := Real.log_nonneg hn1
  have : 0 ≤ ‖z‖ ^ 2 / 2 := by positivity
  have : (0 : ℝ) ≤ m * Real.log 2 := by positivity
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

lemma F5_integrable_log_r {m : ℕ} {S : Finset (Cube m)} (hS : S.Nonempty) {τ : ℝ} (hτ : 0 < τ) :
    Integrable (fun x => Real.log (F5_r S τ x)) (blockLaw S τ) := by
  rw [F5_blockLaw_eq]
  refine Integrable.smul_measure ?_ (ENNReal.inv_ne_top.2 (by simp [hS.ne_empty]))
  refine (integrable_finsetSum_measure).2 (fun y hy => ?_)
  have hmeas : Measurable (fun x => Real.log (F5_r S τ x)) := (F5_r_meas S hτ).log
  rw [integrable_map_measure hmeas.aestronglyMeasurable (by fun_prop)]
  refine Integrable.mono' (g := fun z : E m => (m * Real.log 2 + Real.log S.card) + ‖z‖ ^ 2 / 2) ?_
    (hmeas.comp (by fun_prop)).aestronglyMeasurable (ae_of_all _ (fun z => F5_log_r_bound hS hτ hy z))
  exact (integrable_const _).add ((IsGaussian.memLp_two_id.integrable_norm_pow' (μ := stdGaussian (E m))).div_const 2)

lemma F5_null_eq (m : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    nullLaw m τ = volume.withDensity (fun x => ENNReal.ofReal (smoothDensity (cubePrior m) τ x)) := by
  unfold nullLaw
  conv_lhs => rw [F5_cubePrior]
  rw [(infra_smoothLaw_density _ τ hτ).1, ← F5_cubePrior]

lemma F5_block_eq_withDensity {m : ℕ} (S : Finset (Cube m)) {τ : ℝ} (hτ : 0 < τ) :
    blockLaw S τ = (nullLaw m τ).withDensity (fun x => ENNReal.ofReal (F5_r S τ x)) := by
  have hqm : Measurable (fun x => ENNReal.ofReal (smoothDensity (cubePrior m) τ x)) := by
    simp_rw [F5_q_eq hτ]
    exact (measurable_const.mul (Finset.measurable_sum _ (fun y _ => F5_gd_meas τ _))).ennreal_ofReal
  rw [F5_null_eq m hτ, ← withDensity_mul _ hqm (F5_r_meas S hτ).ennreal_ofReal]
  unfold blockLaw
  rw [F5_codePrior, (infra_smoothLaw_density _ τ hτ).1]
  congr 1
  funext x
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (F5_q_pos hτ x).le, (infra_smoothLaw_density _ τ hτ).2,
    Finset.card_image_of_injective _ F5_vertex_inj, Finset.sum_image (fun a _ b _ h => F5_vertex_inj h)]
  congr 1
  unfold F5_r likelihood
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  have := F5_q_pos hτ x
  field_simp

theorem F5_klDiv_main {m : ℕ} (S : Finset (Cube m)) (hS : S.Nonempty) (τ : ℝ) (hτ : 0 < τ) :
    Integrable (fun x => Real.log ((S.card : ℝ)⁻¹ * ∑ y ∈ S, likelihood τ y x)) (blockLaw S τ) ∧
    InformationTheory.klDiv (blockLaw S τ) (nullLaw m τ) =
      ENNReal.ofReal (∫ x, Real.log ((S.card : ℝ)⁻¹ * ∑ y ∈ S, likelihood τ y x) ∂(blockLaw S τ)) := by
  have hint : Integrable (fun x => Real.log (F5_r S τ x)) (blockLaw S τ) := F5_integrable_log_r hS hτ
  refine ⟨hint, ?_⟩
  haveI := F5_isProb_block S hS τ
  haveI := F5_isProb_null m τ
  have hac : blockLaw S τ ≪ nullLaw m τ := by
    rw [F5_block_eq_withDensity S hτ]; exact withDensity_absolutelyContinuous _ _
  have h1 := Measure.rnDeriv_withDensity (nullLaw m τ) (F5_r_meas S hτ).ennreal_ofReal
  rw [← F5_block_eq_withDensity S hτ] at h1
  have hllr : llr (blockLaw S τ) (nullLaw m τ) =ᵐ[blockLaw S τ] fun x => Real.log (F5_r S τ x) := by
    filter_upwards [hac.ae_le h1] with x hx
    simp only [llr, hx, ENNReal.toReal_ofReal (F5_r_pos hS hτ x).le]
  rw [InformationTheory.klDiv_of_ac_of_integrable hac (hint.congr hllr.symm), integral_congr_ae hllr]
  simp [F5_r]

theorem solution {m : ℕ} (S : Finset (Cube m)) (hS : S.Nonempty) (τ : ℝ) (hτ : 0 < τ) :
    Integrable (fun x => Real.log ((S.card : ℝ)⁻¹ * ∑ y ∈ S, likelihood τ y x)) (blockLaw S τ) ∧
    InformationTheory.klDiv (blockLaw S τ) (nullLaw m τ) =
      ENNReal.ofReal (∫ x, Real.log ((S.card : ℝ)⁻¹ * ∑ y ∈ S, likelihood τ y x) ∂(blockLaw S τ)) :=
  F5_klDiv_main S hS τ hτ

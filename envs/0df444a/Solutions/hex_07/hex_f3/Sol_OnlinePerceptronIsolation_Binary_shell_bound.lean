-- Prove2me | solution 1 for OnlinePerceptronIsolation.Binary.shell_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:13:26.988425+00:00
-- url     : https://prove2.me/submissions/f1974d2a-b528-4567-8eb7-a28f0e721988

import Definitions.hex_48.hex_1c.Def_OnlinePerceptronIsolation_CLT_U2
import Definitions.hex_c7.hex_9b.Def_OnlinePerceptronIsolation_Binary_Uniqueness
section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open MeasureTheory ProbabilityTheory
namespace OPI
theorem G6_section_integral {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S : Set (α × β)} (hS : MeasurableSet S) :
    ∫ y, μ.real ((fun x => (x, y)) ⁻¹' S) ∂ν = (μ.prod ν).real S := by
  rw [measureReal_def, Measure.prod_apply_symm hS, ← integral_toReal]
  · rfl
  · exact (measurable_measure_prodMk_right hS).aemeasurable
  · exact Filter.Eventually.of_forall fun y => measure_lt_top _ _
theorem G6_swap4 {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSpace δ] (μ1 : Measure α) (μ2 : Measure β) (μ3 : Measure γ) (μ4 : Measure δ)
    [IsProbabilityMeasure μ1] [IsProbabilityMeasure μ2] [IsProbabilityMeasure μ3]
    [IsProbabilityMeasure μ4] :
    MeasurePreserving (fun q : (α × β) × (γ × δ) => ((q.1.1, q.2.1), (q.1.2, q.2.2)))
      ((μ1.prod μ2).prod (μ3.prod μ4)) ((μ1.prod μ3).prod (μ2.prod μ4)) := by
  have h1 := measurePreserving_prodAssoc μ1 μ2 (μ3.prod μ4)
  have h2 : MeasurePreserving (Prod.map (id : α → α) (MeasurableEquiv.prodAssoc.symm :
      β × γ × δ ≃ᵐ (β × γ) × δ)) (μ1.prod (μ2.prod (μ3.prod μ4))) (μ1.prod ((μ2.prod μ3).prod μ4)) :=
    (MeasurePreserving.id μ1).prod (measurePreserving_prodAssoc μ2 μ3 μ4).symm
  have h3 : MeasurePreserving (Prod.map (id : α → α) (Prod.map (Prod.swap : β × γ → γ × β) (id : δ → δ)))
      (μ1.prod ((μ2.prod μ3).prod μ4)) (μ1.prod ((μ3.prod μ2).prod μ4)) :=
    (MeasurePreserving.id μ1).prod ((Measure.measurePreserving_swap).prod (MeasurePreserving.id μ4))
  have h4 : MeasurePreserving (Prod.map (id : α → α) (MeasurableEquiv.prodAssoc :
      (γ × β) × δ ≃ᵐ γ × β × δ)) (μ1.prod ((μ3.prod μ2).prod μ4)) (μ1.prod (μ3.prod (μ2.prod μ4))) :=
    (MeasurePreserving.id μ1).prod (measurePreserving_prodAssoc μ3 μ2 μ4)
  have h5 := (measurePreserving_prodAssoc μ1 μ3 (μ2.prod μ4)).symm
  have := h5.comp (h4.comp (h3.comp (h2.comp h1)))
  convert this using 1
  funext q
  rfl
end OPI
open MeasureTheory ProbabilityTheory
namespace OPI
theorem G6_gR_stable (a c : ℝ) (h : a ^ 2 + c ^ 2 = 1) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun q : ℝ × ℝ => a * q.1 + c * q.2) =
      gaussianReal 0 1 := by
  have e1 : (fun q : ℝ × ℝ => a * q.1 + c * q.2) =
      (fun x : ℝ × ℝ => x.1 + x.2) ∘ Prod.map (fun y => a * y) (fun y => c * y) := rfl
  rw [e1, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    gaussianReal_map_const_mul, gaussianReal_map_const_mul]
  change Measure.conv _ _ = _
  rw [gaussianReal_conv_gaussianReal]
  congr 1
  · simp
  · apply NNReal.eq; simp [h]
theorem G6_stdG_stable {d : ℕ} (a c : ℝ) (h : a ^ 2 + c ^ 2 = 1) :
    ((stdG d).prod (stdG d)).map (fun p => a • p.1 + c • p.2) = stdG d := by
  have hmeas : Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) => a • p.1 + c • p.2) := by fun_prop
  symm
  unfold stdG
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hmp := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin d)
    (fun _ => gaussianReal 0 1) (fun _ => gaussianReal 0 1)
  rw [← hmp.measure_preimage (hmeas (MeasurableSet.univ_pi hs)).nullMeasurableSet]
  have : (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin d)) ⁻¹'
      ((fun p : (Fin d → ℝ) × (Fin d → ℝ) => a • p.1 + c • p.2) ⁻¹' Set.univ.pi s) =
      Set.univ.pi (fun i => (fun q : ℝ × ℝ => a * q.1 + c * q.2) ⁻¹' s i) := by
    ext x
    simp [MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]
  rw [this, Measure.pi_pi]
  congr 1
  funext i
  rw [← Measure.map_apply (by fun_prop) (hs i), G6_gR_stable a c h]
theorem G6_pair_stable {d : ℕ} (a c : ℝ) (h : a ^ 2 + c ^ 2 = 1) :
    (((stdG d).prod (stdG d)).prod ((stdG d).prod (stdG d))).map
      (fun q => (a • q.1.1 + c • q.2.1, a • q.1.2 + c • q.2.2)) = (stdG d).prod (stdG d) := by
  have hsw := (G6_swap4 (stdG d) (stdG d) (stdG d) (stdG d))
  have e1 : (fun q : ((Fin d → ℝ) × (Fin d → ℝ)) × ((Fin d → ℝ) × (Fin d → ℝ)) =>
      (a • q.1.1 + c • q.2.1, a • q.1.2 + c • q.2.2)) =
      Prod.map (fun p : (Fin d → ℝ) × (Fin d → ℝ) => a • p.1 + c • p.2)
        (fun p : (Fin d → ℝ) × (Fin d → ℝ) => a • p.1 + c • p.2) ∘
      (fun q : ((Fin d → ℝ) × (Fin d → ℝ)) × ((Fin d → ℝ) × (Fin d → ℝ)) =>
        ((q.1.1, q.2.1), (q.1.2, q.2.2))) := rfl
  rw [e1, ← Measure.map_map (by fun_prop) hsw.measurable, hsw.map_eq,
    ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), G6_stdG_stable a c h]
theorem G6_int_exp_gR (c : ℝ) : ∫ y, Real.exp (c * y) ∂(gaussianReal 0 1) = Real.exp (c ^ 2 / 2) := by
  have := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) c
  simp only [mgf, id] at this
  rw [this]; congr 1; push_cast; ring
theorem G6_int_exp_coord {d : ℕ} (j : Fin d) (c : ℝ) :
    ∫ g, Real.exp (c * g j) ∂(stdG d) = Real.exp (c ^ 2 / 2) := by
  have hmp := measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) j
  have := integral_map (μ := Measure.pi fun _ : Fin d => gaussianReal 0 1)
    hmp.measurable.aemeasurable (f := fun y : ℝ => Real.exp (c * y)) (by fun_prop)
  rw [hmp.map_eq] at this
  rw [← G6_int_exp_gR c, this]
  rfl
theorem G6_integrable_exp_coord {d : ℕ} (j : Fin d) (c : ℝ) :
    Integrable (fun g : Fin d → ℝ => Real.exp (c * g j)) (stdG d) := by
  have hmp := measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) j
  have hi : Integrable (fun y : ℝ => Real.exp (c * y)) (gaussianReal 0 1) :=
    integrable_exp_mul_gaussianReal c
  unfold stdG
  rw [← hmp.map_eq] at hi
  exact (integrable_map_measure (by fun_prop) hmp.measurable.aemeasurable).mp hi
theorem G6_int_exp_lin {d : ℕ} (e : Fin d → ℝ) :
    ∫ v, Real.exp (∑ k, e k * v k) ∂(stdG d) = Real.exp ((∑ k, e k ^ 2) / 2) := by
  have h1 : (fun v : Fin d → ℝ => Real.exp (∑ k, e k * v k)) =
      fun v => ∏ k, (fun k (y : ℝ) => Real.exp (e k * y)) k (v k) := by
    funext v; rw [Real.exp_sum]
  rw [h1]
  unfold stdG
  have := integral_fintype_prod_eq_prod (ι := Fin d) (fun k (y : ℝ) => Real.exp (e k * y))
    (μ := fun _ => gaussianReal 0 1)
  rw [this]
  simp only [G6_int_exp_gR]
  rw [← Real.exp_sum, Finset.sum_div]
theorem G6_integrable_exp_lin {d : ℕ} (e : Fin d → ℝ) :
    Integrable (fun v : Fin d → ℝ => Real.exp (∑ k, e k * v k)) (stdG d) := by
  have h1 : (fun v : Fin d → ℝ => Real.exp (∑ k, e k * v k)) =
      fun v => ∏ k, (fun k (y : ℝ) => Real.exp (e k * y)) k (v k) := by
    funext v; rw [Real.exp_sum]
  rw [h1]
  unfold stdG
  exact Integrable.fintype_prod (f := fun k (y : ℝ) => Real.exp (e k * y))
    (fun k => integrable_exp_mul_gaussianReal (e k))
theorem G6_coord_tail {d : ℕ} (b : ℝ) (hb : 0 ≤ b) (A : Matrix (Fin d) (Fin d) ℝ) (j : Fin d)
    (hA : b + (A * A.transpose) j j ≤ 1) (σ : ℝ) (hσ : σ ^ 2 = 1) (x : ℝ) (hx : 0 ≤ x) :
    ((stdG d).prod (stdG d)).real
      {p | x ≤ σ * (Real.sqrt b * p.1 j + A.mulVec p.2 j)} ≤ Real.exp (-x ^ 2 / 2) := by
  have hexp : ∀ p : (Fin d → ℝ) × (Fin d → ℝ),
      Real.exp (x * (σ * (Real.sqrt b * p.1 j + A.mulVec p.2 j))) =
      Real.exp ((x * σ * Real.sqrt b) * p.1 j) *
        Real.exp (∑ k, (x * σ * A j k) * p.2 k) := by
    intro p
    rw [← Real.exp_add]; congr 1
    simp only [Matrix.mulVec, dotProduct]
    rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · ring
    · apply Finset.sum_congr rfl; intros; ring
  have hint : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
      Real.exp (x * (σ * (Real.sqrt b * p.1 j + A.mulVec p.2 j)))) ((stdG d).prod (stdG d)) := by
    simp_rw [hexp]
    exact Integrable.mul_prod (G6_integrable_exp_coord j _) (G6_integrable_exp_lin _)
  refine (measure_ge_le_exp_mul_mgf x hx hint).trans ?_
  have hm : mgf (fun p : (Fin d → ℝ) × (Fin d → ℝ) => σ * (Real.sqrt b * p.1 j + A.mulVec p.2 j))
      ((stdG d).prod (stdG d)) x = Real.exp (x ^ 2 * (b + (A * A.transpose) j j) / 2) := by
    simp only [mgf]
    simp_rw [hexp]
    rw [integral_prod_mul (fun g : Fin d → ℝ => Real.exp ((x * σ * Real.sqrt b) * g j))
      (fun v : Fin d → ℝ => Real.exp (∑ k, (x * σ * A j k) * v k)),
      G6_int_exp_coord, G6_int_exp_lin, ← Real.exp_add]
    congr 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    have hs : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
    have : ∑ k, (x * σ * A j k) ^ 2 = x ^ 2 * σ ^ 2 * ∑ k, A j k * A j k := by
      rw [Finset.mul_sum]; congr 1; funext k; ring
    rw [this, hσ]
    have : (x * σ * Real.sqrt b) ^ 2 = x ^ 2 * σ ^ 2 * Real.sqrt b ^ 2 := by ring
    rw [this, hσ, hs]; ring
  rw [hm, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have : x ^ 2 * (b + (A * A.transpose) j j) ≤ x ^ 2 := by
    have := mul_le_mul_of_nonneg_left hA (sq_nonneg x); linarith
  nlinarith
end OPI
open MeasureTheory ProbabilityTheory
namespace OPI
theorem G6_sup_tail {d : ℕ} (b : ℝ) (hb : 0 ≤ b) (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ j, b + (A * A.transpose) j j ≤ 1) (x : ℝ) (hx : 0 ≤ x) :
    1 - 2 * d * Real.exp (-x ^ 2 / 2) ≤ ((stdG d).prod (stdG d)).real
      {p | ∀ j, |Real.sqrt b * p.1 j + A.mulVec p.2 j| ≤ x} := by
  set P := (stdG d).prod (stdG d)
  set S := {p : (Fin d → ℝ) × (Fin d → ℝ) | ∀ j, |Real.sqrt b * p.1 j + A.mulVec p.2 j| ≤ x}
  have hS : MeasurableSet S := by
    simp only [S, Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le (by fun_prop) measurable_const
  have hc := measureReal_compl (μ := P) hS
  rw [probReal_univ] at hc
  have hsub : Sᶜ ⊆ ⋃ j, ({p | x ≤ 1 * (Real.sqrt b * p.1 j + A.mulVec p.2 j)} ∪
      {p | x ≤ (-1) * (Real.sqrt b * p.1 j + A.mulVec p.2 j)}) := by
    intro p hp
    simp only [S, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hp
    obtain ⟨j, hj⟩ := hp
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq]
    refine ⟨j, ?_⟩
    rcases le_or_gt 0 (Real.sqrt b * p.1 j + A.mulVec p.2 j) with h | h
    · left; rw [abs_of_nonneg h] at hj; linarith
    · right; rw [abs_of_neg h] at hj; linarith
  have h1 := measureReal_mono (μ := P) hsub
  have h2 := measureReal_iUnion_fintype_le (μ := P) (fun j => ({p : (Fin d → ℝ) × (Fin d → ℝ) |
      x ≤ 1 * (Real.sqrt b * p.1 j + A.mulVec p.2 j)} ∪
      {p | x ≤ (-1) * (Real.sqrt b * p.1 j + A.mulVec p.2 j)}))
  have h3 : ∀ j : Fin d, P.real ({p : (Fin d → ℝ) × (Fin d → ℝ) |
      x ≤ 1 * (Real.sqrt b * p.1 j + A.mulVec p.2 j)} ∪
      {p | x ≤ (-1) * (Real.sqrt b * p.1 j + A.mulVec p.2 j)}) ≤ 2 * Real.exp (-x ^ 2 / 2) := by
    intro j
    refine (measureReal_union_le _ _).trans ?_
    have := G6_coord_tail b hb A j (hA j) 1 (by norm_num) x hx
    have := G6_coord_tail b hb A j (hA j) (-1) (by norm_num) x hx
    linarith
  have h4 : ∑ j : Fin d, P.real ({p : (Fin d → ℝ) × (Fin d → ℝ) |
      x ≤ 1 * (Real.sqrt b * p.1 j + A.mulVec p.2 j)} ∪
      {p | x ≤ (-1) * (Real.sqrt b * p.1 j + A.mulVec p.2 j)}) ≤ d * (2 * Real.exp (-x ^ 2 / 2)) := by
    have := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => h3 j)
    simpa using this
  nlinarith
theorem G6_conv_psi {d : ℕ} (μW : Measure (Fin d → ℝ)) [IsProbabilityMeasure μW] (b : ℝ) (hb : 0 < b)
    (A : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) (r : Fin d → ℝ) :
    ((μW.map (fun w => Real.sqrt (1 - t) • w)).prod
      (((stdG d).prod (stdG d)).map (fun p => Real.sqrt t • (Real.sqrt b • p.1 + A.mulVec p.2)))).real
        {p | p.1 + p.2 ≤ r} = psiInterp μW b A r t := by
  rw [psiInterp_eq μW b hb A r t ht0 ht1, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
  have hS : MeasurableSet {p : (Fin d → ℝ) × (Fin d → ℝ) | p.1 + p.2 ≤ r} :=
    measurableSet_le (by fun_prop) measurable_const
  rw [measureReal_def, Measure.map_apply (by fun_prop) hS]
  have hmp := measurePreserving_prodAssoc μW (stdG d) (stdG d)
  rw [← hmp.measure_preimage ((by fun_prop : Measurable _) hS).nullMeasurableSet, measureReal_def]
  congr 2
theorem G6_conv_gauss {d : ℕ} (b : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) (a c : ℝ)
    (h : a ^ 2 + c ^ 2 = 1) (r : Fin d → ℝ) :
    ((((stdG d).prod (stdG d)).map (fun p => a • (Real.sqrt b • p.1 + A.mulVec p.2))).prod
      (((stdG d).prod (stdG d)).map (fun p => c • (Real.sqrt b • p.1 + A.mulVec p.2)))).real
        {p | p.1 + p.2 ≤ r} = gaussOrth b A r := by
  rw [Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
  have hS : MeasurableSet {p : (Fin d → ℝ) × (Fin d → ℝ) | p.1 + p.2 ≤ r} :=
    measurableSet_le (by fun_prop) measurable_const
  rw [measureReal_def, Measure.map_apply (by fun_prop) hS]
  have hT : MeasurableSet {p : (Fin d → ℝ) × (Fin d → ℝ) |
      ∀ j, Real.sqrt b * p.1 j + (A.mulVec p.2) j ≤ r j} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le (by fun_prop) measurable_const
  have hst := G6_pair_stable (d := d) a c h
  have key : ((stdG d).prod (stdG d)) {p : (Fin d → ℝ) × (Fin d → ℝ) |
      ∀ j, Real.sqrt b * p.1 j + (A.mulVec p.2) j ≤ r j} =
      (((stdG d).prod (stdG d)).prod ((stdG d).prod (stdG d)))
        ((fun q : ((Fin d → ℝ) × (Fin d → ℝ)) × ((Fin d → ℝ) × (Fin d → ℝ)) =>
          (a • q.1.1 + c • q.2.1, a • q.1.2 + c • q.2.2)) ⁻¹'
          {p : (Fin d → ℝ) × (Fin d → ℝ) | ∀ j, Real.sqrt b * p.1 j + (A.mulVec p.2) j ≤ r j}) := by
    rw [← Measure.map_apply (by fun_prop) hT, hst]
  unfold gaussOrth
  rw [measureReal_def, key]
  congr 2
  ext q
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Prod.map, Pi.le_def, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.mulVec_add, Matrix.mulVec_smul]
  refine forall_congr' fun j => ?_
  constructor <;> intro hh <;> linarith
theorem G6_map_smul_Iic {d : ℕ} (μ : Measure (Fin d → ℝ)) (α : ℝ) (hα : 0 < α) (r : Fin d → ℝ) :
    (μ.map (fun w => α • w)).real (Set.Iic r) = μ.real (Set.Iic (α⁻¹ • r)) := by
  rw [measureReal_def, Measure.map_apply (by fun_prop) measurableSet_Iic, measureReal_def]
  congr 2
  ext w
  simp only [Set.mem_preimage, Set.mem_Iic, Pi.le_def, Pi.smul_apply, smul_eq_mul]
  refine forall_congr' fun j => ?_
  rw [le_inv_mul_iff₀ hα]
theorem G6_gaussLaw_Iic {d : ℕ} (b : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) (α : ℝ) (hα : 0 < α)
    (r : Fin d → ℝ) :
    (((stdG d).prod (stdG d)).map (fun p => α • (Real.sqrt b • p.1 + A.mulVec p.2))).real
      (Set.Iic r) = gaussOrth b A (α⁻¹ • r) := by
  rw [measureReal_def, Measure.map_apply (by fun_prop) measurableSet_Iic]
  unfold gaussOrth
  rw [measureReal_def]
  congr 2
  ext w
  simp only [Set.mem_preimage, Set.mem_Iic, Pi.le_def, Pi.smul_apply, smul_eq_mul, Pi.add_apply,
    Set.mem_ofPred_eq]
  refine forall_congr' fun j => ?_
  rw [le_inv_mul_iff₀ hα]
theorem G6_x_bound (d : ℕ) (hd : 3 ≤ d) (t : ℝ) (ht12 : t ≤ 1 / 2) :
    Real.sqrt (2 * Real.log (8 * d)) * Real.sqrt (Real.log d) ≤
      4 * Real.log d * Real.sqrt (1 - t) := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hL : 0 ≤ Real.log d := Real.log_nonneg (by linarith)
  have h8 : Real.log (8 * d) ≤ 3 * Real.log d := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    have : Real.log 8 ≤ 2 * Real.log d := by
      rw [← Real.log_rpow (by linarith)]
      apply Real.log_le_log (by norm_num)
      have : (d : ℝ) ^ (2 : ℝ) = d ^ 2 := by norm_cast
      rw [this]; nlinarith
    linarith
  have hlog8 : 0 ≤ Real.log (8 * d) := Real.log_nonneg (by linarith)
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (two_ne_zero)]
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hL,
    Real.sq_sqrt (by linarith)]
  nlinarith
theorem G6_smooth : ∃ Cs : ℝ, 0 < Cs ∧ ∀ (d : ℕ), 3 ≤ d → ∀ (μW : Measure (Fin d → ℝ)),
    IsProbabilityMeasure μW → ∀ (b : ℝ), 0 < b → ∀ (A : Matrix (Fin d) (Fin d) ℝ),
    (∀ j, b + (A * A.transpose) j j ≤ 1) → ∀ (t : ℝ), 0 < t → t ≤ 1 / 2 → ∀ Γ : ℝ,
    (∀ r, |psiInterp μW b A r t - gaussOrth b A r| ≤ Γ) → ∀ u : Fin d → ℝ,
    |μW.real (Set.Iic u) - gaussOrth b A u| ≤ 2 * Γ + Cs * Real.sqrt t * Real.log d / Real.sqrt b := by
  obtain ⟨Cg, hCg, hstrip⟩ := gaussOrth_strip
  refine ⟨6 * Cg, by positivity, ?_⟩
  intro d hd μW hμW b hb A hA t ht0 ht12 Γ hΓ u
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  set α := Real.sqrt (1 - t) with hαdef
  have hα : 0 < α := Real.sqrt_pos.mpr (by linarith)
  have hαsq : α ^ 2 + Real.sqrt t ^ 2 = 1 := by
    rw [Real.sq_sqrt (by linarith), Real.sq_sqrt ht0.le]; ring
  set x := Real.sqrt (2 * Real.log (8 * d)) with hxdef
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  set ε0 := Real.sqrt t * x with hε0
  have hε00 : 0 ≤ ε0 := by positivity
  set P2 := (stdG d).prod (stdG d)
  set μX := μW.map (fun w => α • w)
  set μY := P2.map (fun p => α • (Real.sqrt b • p.1 + A.mulVec p.2))
  set ν := P2.map (fun p => Real.sqrt t • (Real.sqrt b • p.1 + A.mulVec p.2))
  have : IsProbabilityMeasure μX := Measure.isProbabilityMeasure_map (by fun_prop)
  have : IsProbabilityMeasure μY := Measure.isProbabilityMeasure_map (by fun_prop)
  have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (by fun_prop)
  have hν : 3 / 4 ≤ ν.real {z | ∀ j, |z j| ≤ ε0} := by
    have hS : MeasurableSet {z : Fin d → ℝ | ∀ j, |z j| ≤ ε0} := by
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun j => measurableSet_le (by fun_prop) measurable_const
    rw [measureReal_def, Measure.map_apply (by fun_prop) hS]
    have hset : (fun p : (Fin d → ℝ) × (Fin d → ℝ) => Real.sqrt t • (Real.sqrt b • p.1 + A.mulVec p.2))
        ⁻¹' {z | ∀ j, |z j| ≤ ε0} =
        {p | ∀ j, |Real.sqrt b * p.1 j + A.mulVec p.2 j| ≤ x} := by
      ext p
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        abs_mul, hε0]
      refine forall_congr' fun j => ?_
      rw [abs_of_pos (Real.sqrt_pos.mpr ht0)]
      exact mul_le_mul_iff_of_pos_left (Real.sqrt_pos.mpr ht0)
    rw [hset, ← measureReal_def]
    refine le_trans ?_ (G6_sup_tail b hb.le A hA x hx0)
    have hx2 : -x ^ 2 / 2 = -Real.log (8 * d) := by
      rw [hxdef, Real.sq_sqrt (by have := Real.log_nonneg (show (1:ℝ) ≤ 8 * d by linarith); linarith)]
      ring
    rw [hx2, Real.exp_neg, Real.exp_log (by linarith)]
    field_simp
    nlinarith
  have hγ : ∀ r : Fin d → ℝ, |(μX.prod ν).real {p | p.1 + p.2 ≤ r} -
      (μY.prod ν).real {p | p.1 + p.2 ≤ r}| ≤ Γ := by
    intro r
    rw [G6_conv_psi μW b hb A t ht0 (by linarith) r, G6_conv_gauss b A α (Real.sqrt t) hαsq r]
    exact hΓ r
  set τ := Cg * ((ε0 / α) / Real.sqrt b) * Real.sqrt (Real.log d)
  have hτ : ∀ r : Fin d → ℝ, μY.real (Set.Iic (fun j => r j + 2 * ε0)) - μY.real (Set.Iic r) ≤ τ := by
    intro r
    rw [G6_gaussLaw_Iic b A α hα, G6_gaussLaw_Iic b A α hα]
    have := hstrip d (by omega) b hb A (α⁻¹ • (fun j => r j + ε0)) (ε0 / α) (by positivity)
    convert this using 3
    · funext j; simp only [Pi.smul_apply, smul_eq_mul]; field_simp; ring
    · funext j; simp only [Pi.smul_apply, smul_eq_mul]; field_simp; ring
  have key := smoothing_ineq μX μY ν ε0 (3 / 4) Γ τ hε00 hν (by norm_num) hγ hτ (α • u)
  rw [G6_map_smul_Iic μW α hα, G6_gaussLaw_Iic b A α hα, inv_smul_smul₀ hα.ne'] at key
  refine key.trans ?_
  have hxb := G6_x_bound d hd t ht12
  have hτb : τ ≤ 4 * Cg * Real.sqrt t * Real.log d / Real.sqrt b := by
    have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
    have e : τ = Cg * Real.sqrt t * (x * Real.sqrt (Real.log d)) / (α * Real.sqrt b) := by
      simp only [τ, hε0]; field_simp
    rw [e, div_le_div_iff₀ (by positivity) hsb]
    have h1 := mul_le_mul_of_nonneg_left hxb
      (by positivity : (0:ℝ) ≤ Cg * Real.sqrt t * Real.sqrt b)
    nlinarith
  have hΓ0 : 0 ≤ Γ := (abs_nonneg _).trans (hΓ 0)
  have e6 : 6 * Cg * Real.sqrt t * Real.log d / Real.sqrt b =
      6 * (Cg * Real.sqrt t * Real.log d / Real.sqrt b) := by ring
  have e4 : 4 * Cg * Real.sqrt t * Real.log d / Real.sqrt b =
      4 * (Cg * Real.sqrt t * Real.log d / Real.sqrt b) := by ring
  rw [e4] at hτb
  rw [e6]
  norm_num
  linarith
end OPI
open MeasureTheory
namespace OPI
theorem G6_hasDerivAt_g (a c1 c2 s : ℝ) (hs : 0 < s) :
    HasDerivAt (fun s : ℝ => a * Real.log s - 2 * c1 / Real.sqrt s - c2 / s)
      (a / s + c1 / (s * Real.sqrt s) + c2 / s ^ 2) s := by
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have h1 := (Real.hasDerivAt_log hs.ne').const_mul a
  have h2 := ((Real.hasDerivAt_sqrt hs.ne').inv hsq.ne').const_mul (2 * c1)
  have h3 := (hasDerivAt_inv hs.ne').const_mul c2
  have := (h1.sub h2).sub h3
  have hf : (fun s : ℝ => a * Real.log s - 2 * c1 / Real.sqrt s - c2 / s) =
      ((fun y => a * Real.log y) - fun y => 2 * c1 * (fun x => Real.sqrt x)⁻¹ y) -
        fun y => c2 * y⁻¹ := by
    funext x; simp [div_eq_mul_inv]
  rw [hf]
  refine this.congr_deriv ?_
  have hss : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
  rw [hss]
  field_simp
  ring
theorem G6_ftc_bound (f f' : ℝ → ℝ) (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hc : ContinuousOn f (Set.Icc t 1)) (hd : ∀ s ∈ Set.Ioo t 1, HasDerivAt f (f' s) s)
    (a c1 c2 : ℝ) (ha : 0 ≤ a) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
    (hb : ∀ s ∈ Set.Ioo t 1, |f' s| ≤ a / s + c1 / (s * Real.sqrt s) + c2 / s ^ 2) :
    |f t - f 1| ≤ a * Real.log (1 / t) + 2 * c1 / Real.sqrt t + c2 / t := by
  set g := fun s : ℝ => a * Real.log s - 2 * c1 / Real.sqrt s - c2 / s
  have hgc : ContinuousOn g (Set.Icc t 1) := by
    intro s hs
    have : 0 < s := lt_of_lt_of_le ht0 hs.1
    exact (G6_hasDerivAt_g a c1 c2 s this).continuousAt.continuousWithinAt
  have hint : interior (Set.Icc t 1) = Set.Ioo t 1 := interior_Icc
  have m1 : MonotoneOn (fun s => g s - f s) (Set.Icc t 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc t 1) (hgc.sub hc)
    · rw [hint]; intro s hs
      exact ((G6_hasDerivAt_g a c1 c2 s (ht0.trans hs.1)).sub (hd s hs)).differentiableAt.differentiableWithinAt
    · rw [hint]; intro s hs
      rw [((G6_hasDerivAt_g a c1 c2 s (ht0.trans hs.1)).sub (hd s hs)).deriv]
      have := hb s hs; have := neg_abs_le (f' s); have := le_abs_self (f' s); linarith
  have m2 : MonotoneOn (fun s => g s + f s) (Set.Icc t 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc t 1) (hgc.add hc)
    · rw [hint]; intro s hs
      exact ((G6_hasDerivAt_g a c1 c2 s (ht0.trans hs.1)).add (hd s hs)).differentiableAt.differentiableWithinAt
    · rw [hint]; intro s hs
      rw [((G6_hasDerivAt_g a c1 c2 s (ht0.trans hs.1)).add (hd s hs)).deriv]
      have := hb s hs; have := neg_abs_le (f' s); have := le_abs_self (f' s); linarith
  have hT : t ∈ Set.Icc t 1 := ⟨le_rfl, ht1⟩
  have h1 : (1 : ℝ) ∈ Set.Icc t 1 := ⟨ht1, le_rfl⟩
  have e1 := m1 hT h1 ht1
  have e2 := m2 hT h1 ht1
  simp only [g, Real.log_one, Real.sqrt_one] at e1 e2
  have hlog : Real.log (1 / t) = - Real.log t := by rw [one_div, Real.log_inv]
  rw [hlog, abs_le]
  have : 0 ≤ 2 * c1 / Real.sqrt t := by positivity
  have : 0 ≤ c2 / t := by positivity
  constructor <;> nlinarith
end OPI
open MeasureTheory ProbabilityTheory
namespace OPI
instance G6_iidLaw_prob {d n : ℕ} (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (iidLaw n μ) := by
  unfold iidLaw; infer_instance
theorem G6_measurable_sumW {d n : ℕ} : Measurable (sumW : (Fin n → Fin d → ℝ) → Fin d → ℝ) := by
  unfold sumW; fun_prop
theorem G6_pi_bdd {d n : ℕ} (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] (B : ℝ)
    (hbdd : ∀ᵐ x ∂μ, ∀ j, |x j| ≤ B) : ∀ᵐ X ∂(iidLaw n μ), ∀ i j, |X i j| ≤ B := by
  rw [ae_all_iff]
  intro i
  exact (measurePreserving_eval (fun _ : Fin n => μ) i).quasiMeasurePreserving.ae hbdd
theorem G6_sumW_bdd {d n : ℕ} (B : ℝ) (X : Fin n → Fin d → ℝ) (hX : ∀ i j, |X i j| ≤ B) (j : Fin d) :
    |sumW X j| ≤ Real.sqrt n * B := by
  unfold sumW
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  rw [abs_div, abs_of_pos hsn, div_le_iff₀ hsn]
  have h1 : |∑ i, X i j| ≤ ∑ i, |X i j| := Finset.abs_sum_le_sum_abs _ _
  have h2 : ∑ i, |X i j| ≤ ∑ _i : Fin n, B := Finset.sum_le_sum fun i _ => hX i j
  have h3 : Real.sqrt n * B * Real.sqrt n = n * B := by
    have := Real.mul_self_sqrt (show (0:ℝ) ≤ n by positivity)
    calc Real.sqrt n * B * Real.sqrt n = (Real.sqrt n * Real.sqrt n) * B := by ring
      _ = n * B := by rw [this]
  simp at h2; rw [h3]; linarith
theorem G6_muW_bdd {d n : ℕ} (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] (B : ℝ)
    (hbdd : ∀ᵐ x ∂μ, ∀ j, |x j| ≤ B) :
    ∀ᵐ w ∂((iidLaw n μ).map sumW), ∀ j, |w j| ≤ Real.sqrt n * B := by
  rw [ae_map_iff G6_measurable_sumW.aemeasurable]
  · filter_upwards [G6_pi_bdd μ B hbdd] with X hX j using G6_sumW_bdd B X hX j
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le (by fun_prop) measurable_const
theorem G6_muW_int {d n : ℕ} (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] (B : ℝ)
    (hbdd : ∀ᵐ x ∂μ, ∀ j, |x j| ≤ B) (j : Fin d) :
    Integrable (fun w : Fin d → ℝ => w j) ((iidLaw n μ).map sumW) := by
  have : IsProbabilityMeasure ((iidLaw n μ).map sumW) :=
    Measure.isProbabilityMeasure_map G6_measurable_sumW.aemeasurable
  refine Integrable.of_bound (measurable_pi_apply j).aestronglyMeasurable (Real.sqrt n * B) ?_
  filter_upwards [G6_muW_bdd μ B hbdd] with w hw
  simpa using hw j
noncomputable def G6_stein {d n : ℕ} (b : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) (s : ℝ)
    (v : Fin d → ℝ) (X : Fin n → Fin d → ℝ) : ℝ :=
  (∑ j, ∑ k, tcov b A j k * Real.sqrt (1 - s) ^ 2 *
      hessF (Real.sqrt (s * b)) u (Real.sqrt (1 - s) • sumW X + Real.sqrt s • A.mulVec v) j k)
    - ∑ j, sumW X j * Real.sqrt (1 - s) *
      gradF (Real.sqrt (s * b)) u (Real.sqrt (1 - s) • sumW X + Real.sqrt s • A.mulVec v) j
noncomputable def G6_J {d : ℕ} (b : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) (s : ℝ)
    (p : (Fin d → ℝ) × (Fin d → ℝ)) : ℝ :=
  (∑ j, ∑ k, tcov b A j k *
      hessF (Real.sqrt (s * b)) u (Real.sqrt (1 - s) • p.1 + Real.sqrt s • A.mulVec p.2) j k)
    - (1 / Real.sqrt (1 - s)) * ∑ j, p.1 j *
      gradF (Real.sqrt (s * b)) u (Real.sqrt (1 - s) • p.1 + Real.sqrt s • A.mulVec p.2) j
theorem G6_continuous_mulVec {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (fun v : Fin d → ℝ => A.mulVec v) :=
  (Matrix.mulVecLin A).continuous_of_finiteDimensional
theorem G6_continuous_J {d : ℕ} (b : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) (s : ℝ)
    (hε : 0 < Real.sqrt (s * b)) : Continuous (G6_J b A u s) := by
  have hc : Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
      Real.sqrt (1 - s) • p.1 + Real.sqrt s • A.mulVec p.2) :=
    (continuous_fst.const_smul (Real.sqrt (1 - s))).add
      (((G6_continuous_mulVec A).comp continuous_snd).const_smul (Real.sqrt s))
  unfold G6_J
  refine Continuous.sub ?_ ?_
  · refine continuous_finset_sum _ fun j _ => continuous_finset_sum _ fun k _ => ?_
    exact continuous_const.mul ((continuous_hessF _ hε u j k).comp hc)
  · refine continuous_const.mul (continuous_finset_sum _ fun j _ => ?_)
    exact ((continuous_apply j).comp continuous_fst).mul ((continuous_gradF _ hε u j).comp hc)
theorem G6_integrable_J {d : ℕ} (μW : Measure (Fin d → ℝ)) [IsProbabilityMeasure μW]
    (hint : ∀ j, Integrable (fun w : Fin d → ℝ => w j) μW)
    (b : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) (s : ℝ)
    (hε : 0 < Real.sqrt (s * b)) (Q2bd : ℝ) (hQ2 : ∀ z : Fin d → ℝ, Q2 z ≤ Q2bd) :
    Integrable (G6_J b A u s) (μW.prod (stdG d)) := by
  set ε := Real.sqrt (s * b)
  set m := ∑ j, ∑ k, |tcov b A j k|
  have hm : ∀ j k, |tcov b A j k| ≤ m := by
    intro j k
    have h1 : |tcov b A j k| ≤ ∑ k', |tcov b A j k'| :=
      Finset.single_le_sum (f := fun k' => |tcov b A j k'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
    have h2 : ∑ k', |tcov b A j k'| ≤ m :=
      Finset.single_le_sum (f := fun j' => ∑ k', |tcov b A j' k'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    linarith
  set g := fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
    m * Q2bd / ε ^ 2 + |1 / Real.sqrt (1 - s)| * ∑ j, |p.1 j| * (1 / ε)
  have hg : Integrable g (μW.prod (stdG d)) := by
    refine (integrable_const _).add (Integrable.const_mul ?_ _)
    refine integrable_finset_sum _ fun j _ => Integrable.mul_const ?_ _
    exact ((hint j).abs).comp_fst (stdG d)
  refine hg.mono' (G6_continuous_J b A u s hε).aestronglyMeasurable (ae_of_all _ fun p => ?_)
  rw [Real.norm_eq_abs]
  unfold G6_J
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · refine (hess_sum_le ε hε u _ (tcov b A) m hm).trans ?_
    have := hQ2 (zv ε u (Real.sqrt (1 - s) • p.1 + Real.sqrt s • A.mulVec p.2))
    have hm0 : 0 ≤ m := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    gcongr
  · rw [abs_mul]
    gcongr
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    gcongr
    exact abs_gradF_le ε hε u _ j
theorem G6_psiDeriv_eq {d n : ℕ} (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] (B : ℝ)
    (hbdd : ∀ᵐ x ∂μ, ∀ j, |x j| ≤ B)
    (b : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
    (hb : 0 < b) (Q2bd : ℝ) (hQ2 : ∀ z : Fin d → ℝ, Q2 z ≤ Q2bd) :
    psiDeriv ((iidLaw n μ).map sumW) b A u s =
      (1 / (2 * (1 - s))) * ∫ v, (∫ X, G6_stein b A u s v X ∂(iidLaw n μ)) ∂(stdG d) := by
  have : IsProbabilityMeasure ((iidLaw n μ).map sumW) :=
    Measure.isProbabilityMeasure_map G6_measurable_sumW.aemeasurable
  have hε : 0 < Real.sqrt (s * b) := Real.sqrt_pos.mpr (by positivity)
  have hJ := G6_integrable_J ((iidLaw n μ).map sumW) (G6_muW_int μ B hbdd) b A u s hε Q2bd hQ2
  have e0 : psiDeriv ((iidLaw n μ).map sumW) b A u s =
      (1 / 2) * ∫ p, G6_J b A u s p ∂(((iidLaw n μ).map sumW).prod (stdG d)) := rfl
  rw [e0, integral_prod_symm _ hJ, ← integral_const_mul, ← integral_const_mul]
  congr 1
  funext v
  rw [integral_map (f := fun x => G6_J b A u s (x, v)) G6_measurable_sumW.aemeasurable
    ((G6_continuous_J b A u s hε).comp (Continuous.prodMk_left v)).aestronglyMeasurable]
  have hα : 0 < Real.sqrt (1 - s) := Real.sqrt_pos.mpr (by linarith)
  have hα2 : Real.sqrt (1 - s) ^ 2 = 1 - s := Real.sq_sqrt (by linarith)
  have hpt : ∀ X : Fin n → Fin d → ℝ, G6_stein b A u s v X = (1 - s) * G6_J b A u s (sumW X, v) := by
    intro X
    unfold G6_J G6_stein
    simp only
    have e1 : ∑ j, ∑ k, tcov b A j k * Real.sqrt (1 - s) ^ 2 *
        hessF (Real.sqrt (s * b)) u (Real.sqrt (1 - s) • sumW X + Real.sqrt s • A.mulVec v) j k =
        Real.sqrt (1 - s) ^ 2 * ∑ j, ∑ k, tcov b A j k *
        hessF (Real.sqrt (s * b)) u (Real.sqrt (1 - s) • sumW X + Real.sqrt s • A.mulVec v) j k := by
      rw [Finset.mul_sum]; congr 1; funext j; rw [Finset.mul_sum]; congr 1; funext k; ring
    have e2 : ∑ j, sumW X j * Real.sqrt (1 - s) *
        gradF (Real.sqrt (s * b)) u (Real.sqrt (1 - s) • sumW X + Real.sqrt s • A.mulVec v) j =
        Real.sqrt (1 - s) * ∑ j, sumW X j *
        gradF (Real.sqrt (s * b)) u (Real.sqrt (1 - s) • sumW X + Real.sqrt s • A.mulVec v) j := by
      rw [Finset.mul_sum]; congr 1; funext j; ring
    rw [e1, e2, hα2]
    have : (1 - s) * (1 / Real.sqrt (1 - s)) = Real.sqrt (1 - s) := by
      field_simp; nlinarith [hα2]
    rw [mul_sub, ← mul_assoc, this]
  simp_rw [hpt, integral_const_mul]
  have : (1 - s) ≠ 0 := by linarith
  field_simp
end OPI
open MeasureTheory ProbabilityTheory
namespace OPI
theorem G6_Q4_pt {d : ℕ} (η κ ε Q4bd Eloc : ℝ) (hη : 0 ≤ η) (hε : 0 < ε) (hE0 : 0 ≤ Eloc)
    (hQ4 : ∀ z : Fin d → ℝ, Q4 η z ≤ Q4bd)
    (hloc : ∀ z : Fin d → ℝ, ((∀ j, κ ≤ z j) ∨ (∃ j, z j ≤ -κ)) → Q4 η z ≤ Eloc)
    (y y0 u : Fin d → ℝ) (hyy : ∀ j, |y j - y0 j| ≤ η * ε) :
    Q4 η (zv ε u y0) ≤
      Q4bd * ({y' : Fin d → ℝ | ∀ j, y' j ≤ u j + (κ + η) * ε} \
        {y' | ∀ j, y' j ≤ u j - (κ + η) * ε}).indicator 1 y + Eloc := by
  have hQ0 : 0 ≤ Q4bd := (Q4_nonneg η hη (zv ε u y0)).trans (hQ4 _)
  by_cases hc : (∀ j, κ ≤ zv ε u y0 j) ∨ (∃ j, zv ε u y0 j ≤ -κ)
  · have h1 := hloc _ hc
    have : 0 ≤ Q4bd * ({y' : Fin d → ℝ | ∀ j, y' j ≤ u j + (κ + η) * ε} \
        {y' | ∀ j, y' j ≤ u j - (κ + η) * ε}).indicator 1 y :=
      mul_nonneg hQ0 (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    linarith
  · push Not at hc
    obtain ⟨⟨j0, hj0⟩, hall⟩ := hc
    have hmem : y ∈ ({y' : Fin d → ℝ | ∀ j, y' j ≤ u j + (κ + η) * ε} \
        {y' | ∀ j, y' j ≤ u j - (κ + η) * ε}) := by
      constructor
      · intro j
        have h1 := hall j
        have h2 := hyy j
        unfold zv at h1
        rw [lt_div_iff₀ hε] at h1
        have := (abs_le.mp h2).2
        nlinarith
      · intro hle
        have h1 := hle j0
        unfold zv at hj0
        rw [div_lt_iff₀ hε] at hj0
        have := (abs_le.mp (hyy j0)).1
        nlinarith
    rw [Set.indicator_of_mem hmem]
    have := hQ4 (zv ε u y0)
    simp only [Pi.one_apply, mul_one]
    linarith
theorem G6_Q4_int {d n : ℕ} (hn : 1 ≤ n) (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] (B : ℝ)
    (hbdd : ∀ᵐ x ∂μ, ∀ j, |x j| ≤ B) (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (b : ℝ) (hb : 0 < b)
    (A : Matrix (Fin d) (Fin d) ℝ) (v u : Fin d → ℝ) (η κ Q4bd Eloc : ℝ) (hη : 0 ≤ η) (hκ : 0 ≤ κ)
    (hE0 : 0 ≤ Eloc) (hQ4 : ∀ z : Fin d → ℝ, Q4 η z ≤ Q4bd)
    (hloc : ∀ z : Fin d → ℝ, ((∀ j, κ ≤ z j) ∨ (∃ j, z j ≤ -κ)) → Q4 η z ≤ Eloc)
    (hηε : Real.sqrt (1 - s) * B / Real.sqrt n ≤ η * Real.sqrt (s * b)) (ρ : ℝ)
    (hρ : ∀ r, |((iidLaw n μ).map sumW).real (Set.Iic r) - gaussOrth b A r| ≤ ρ) :
    ∫ X, Q4 η (zv (Real.sqrt (s * b)) u (Real.sqrt (1 - s) • (sumW X - (1 / Real.sqrt n) • X ⟨0, hn⟩)
        + Real.sqrt s • A.mulVec v)) ∂(iidLaw n μ) ≤
      Q4bd * (gaussOrth b A (fun j => (u j + (κ + η) * Real.sqrt (s * b) - (Real.sqrt s • A.mulVec v) j)
          / Real.sqrt (1 - s))
        - gaussOrth b A (fun j => (u j - (κ + η) * Real.sqrt (s * b) - (Real.sqrt s • A.mulVec v) j)
          / Real.sqrt (1 - s)) + 2 * ρ) + Eloc := by
  set α := Real.sqrt (1 - s)
  set ε := Real.sqrt (s * b)
  set c0 := Real.sqrt s • A.mulVec v
  set W := (κ + η) * ε
  have hα : 0 < α := Real.sqrt_pos.mpr (by linarith)
  have hε : 0 < ε := Real.sqrt_pos.mpr (by positivity)
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hW : 0 ≤ W := by positivity
  set St := ({y' : Fin d → ℝ | ∀ j, y' j ≤ u j + W} \ {y' | ∀ j, y' j ≤ u j - W})
  have hSt : MeasurableSet St := by
    refine MeasurableSet.diff ?_ ?_ <;>
    · simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun j => measurableSet_le (by fun_prop) measurable_const
  set yf := fun X : Fin n → Fin d → ℝ => α • sumW X + c0
  have hyf : Measurable yf := (G6_measurable_sumW.const_smul α).add_const c0
  have hQ0 : 0 ≤ Q4bd := (Q4_nonneg η hη 0).trans (hQ4 _)
  have hpt : ∀ᵐ X ∂(iidLaw n μ), Q4 η (zv ε u (α • (sumW X - (1 / Real.sqrt n) • X ⟨0, hn⟩) + c0)) ≤
      Q4bd * St.indicator 1 (yf X) + Eloc := by
    filter_upwards [G6_pi_bdd μ B hbdd] with X hX
    refine G6_Q4_pt η κ ε Q4bd Eloc hη hε hE0 hQ4 hloc _ _ u (fun j => ?_)
    simp only [yf, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    have e : α * sumW X j + c0 j - (α * (sumW X j - 1 / Real.sqrt n * X ⟨0, hn⟩ j) + c0 j) =
        α * X ⟨0, hn⟩ j / Real.sqrt n := by ring
    rw [e, abs_div, abs_mul, abs_of_pos hα, abs_of_pos hsn]
    refine le_trans ?_ hηε
    gcongr
    exact hX _ j
  have hint1 : Integrable (fun X : Fin n → Fin d → ℝ =>
      Q4 η (zv ε u (α • (sumW X - (1 / Real.sqrt n) • X ⟨0, hn⟩) + c0))) (iidLaw n μ) := by
    refine Integrable.of_bound ?_ Q4bd (ae_of_all _ fun X => ?_)
    · refine (measurable_Q4 η).comp ?_ |>.aestronglyMeasurable
      unfold zv
      refine measurable_pi_lambda _ fun j => ?_
      refine Measurable.div_const (measurable_const.sub ?_) _
      refine (measurable_pi_apply j).comp ?_
      exact ((G6_measurable_sumW.sub ((measurable_pi_apply (⟨0, hn⟩ : Fin n)).const_smul
        (1 / Real.sqrt n))).const_smul α).add_const c0
    · rw [Real.norm_eq_abs, abs_of_nonneg (Q4_nonneg η hη _)]; exact hQ4 _
  have hind : (fun X : Fin n → Fin d → ℝ => St.indicator (1 : (Fin d → ℝ) → ℝ) (yf X)) =
      (yf ⁻¹' St).indicator 1 := by
    funext X
    by_cases h : yf X ∈ St
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show X ∈ yf ⁻¹' St from h)]; rfl
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show X ∉ yf ⁻¹' St from h)]
  have hiI : Integrable (fun X : Fin n → Fin d → ℝ => St.indicator (1 : (Fin d → ℝ) → ℝ) (yf X))
      (iidLaw n μ) := by
    rw [hind]; exact (integrable_const (1 : ℝ)).indicator (hyf hSt)
  have hint2 : Integrable (fun X : Fin n → Fin d → ℝ => Q4bd * St.indicator 1 (yf X) + Eloc)
      (iidLaw n μ) := (hiI.const_mul _).add (integrable_const _)
  refine (integral_mono_ae hint1 hint2 hpt).trans ?_
  rw [integral_add (hiI.const_mul _) (integrable_const _), integral_const_mul, hind,
    integral_indicator_one (hyf hSt)]
  simp only [integral_const, probReal_univ, one_smul, smul_eq_mul, one_mul]
  set rp : Fin d → ℝ := fun j => (u j + W - c0 j) / α
  set rm : Fin d → ℝ := fun j => (u j - W - c0 j) / α
  have hpre : yf ⁻¹' St = (sumW : (Fin n → Fin d → ℝ) → Fin d → ℝ) ⁻¹' (Set.Iic rp) \ (sumW : (Fin n → Fin d → ℝ) → Fin d → ℝ) ⁻¹' (Set.Iic rm) := by
    ext X
    simp only [St, yf, Set.mem_preimage, Set.mem_diff, Set.mem_ofPred_eq, Set.mem_Iic, Pi.le_def,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, rp, rm]
    have key : ∀ (c : ℝ) j, (α * sumW X j + c0 j ≤ u j + c) ↔ (sumW X j ≤ (u j + c - c0 j) / α) := by
      intro c j; rw [le_div_iff₀ hα]; constructor <;> intro h <;> linarith
    have key' : ∀ j, (α * sumW X j + c0 j ≤ u j - W) ↔ (sumW X j ≤ (u j - W - c0 j) / α) := by
      intro j; rw [le_div_iff₀ hα]; constructor <;> intro h <;> linarith
    simp only [key, key']
  have hsub : (sumW : (Fin n → Fin d → ℝ) → Fin d → ℝ) ⁻¹' (Set.Iic rm) ⊆ (sumW : (Fin n → Fin d → ℝ) → Fin d → ℝ) ⁻¹' (Set.Iic rp) := by
    intro X hX
    simp only [Set.mem_preimage, Set.mem_Iic, Pi.le_def] at hX ⊢
    intro j
    refine (hX j).trans ?_
    simp only [rm, rp]
    gcongr
    linarith
  rw [hpre, measureReal_sdiff hsub (G6_measurable_sumW measurableSet_Iic)]
  have e1 : (iidLaw n μ).real ((sumW : (Fin n → Fin d → ℝ) → Fin d → ℝ) ⁻¹' Set.Iic rp) = ((iidLaw n μ).map sumW).real (Set.Iic rp) := by
    rw [measureReal_def, measureReal_def, Measure.map_apply G6_measurable_sumW measurableSet_Iic]
  have e2 : (iidLaw n μ).real ((sumW : (Fin n → Fin d → ℝ) → Fin d → ℝ) ⁻¹' Set.Iic rm) = ((iidLaw n μ).map sumW).real (Set.Iic rm) := by
    rw [measureReal_def, measureReal_def, Measure.map_apply G6_measurable_sumW measurableSet_Iic]
  rw [e1, e2]
  have h1 := abs_le.mp (hρ rp)
  have h2 := abs_le.mp (hρ rm)
  have : ((iidLaw n μ).map sumW).real (Set.Iic rp) - ((iidLaw n μ).map sumW).real (Set.Iic rm) ≤
      gaussOrth b A rp - gaussOrth b A rm + 2 * ρ := by linarith
  have := mul_le_mul_of_nonneg_left this hQ0
  linarith
theorem G6_gauss_section {d : ℕ} (b : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) (α : ℝ) (hα : 0 < α)
    (cs : ℝ) (u' v : Fin d → ℝ) :
    gaussOrth b A (fun j => (u' j - (cs • A.mulVec v) j) / α) =
      ((stdG d).prod (stdG d)).real ((fun x => (x, v)) ⁻¹'
        {q : ((Fin d → ℝ) × (Fin d → ℝ)) × (Fin d → ℝ) |
          ∀ j, α * (Real.sqrt b * q.1.1 j + A.mulVec q.1.2 j) + cs * A.mulVec q.2 j ≤ u' j}) := by
  unfold gaussOrth
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Pi.smul_apply, smul_eq_mul]
  refine forall_congr' fun j => ?_
  rw [le_div_iff₀ hα]
  constructor <;> intro h <;> linarith
theorem G6_gauss_meas_set {d : ℕ} (b : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) (α cs : ℝ)
    (u' : Fin d → ℝ) : MeasurableSet {q : ((Fin d → ℝ) × (Fin d → ℝ)) × (Fin d → ℝ) |
      ∀ j, α * (Real.sqrt b * q.1.1 j + A.mulVec q.1.2 j) + cs * A.mulVec q.2 j ≤ u' j} := by
  simp only [Set.ofPred_forall]
  refine MeasurableSet.iInter fun j => measurableSet_le ?_ measurable_const
  have h1 : Measurable fun q : ((Fin d → ℝ) × (Fin d → ℝ)) × (Fin d → ℝ) => A.mulVec q.1.2 j :=
    (measurable_pi_apply j).comp ((G6_continuous_mulVec A).measurable.comp
      (measurable_snd.comp measurable_fst))
  have h2 : Measurable fun q : ((Fin d → ℝ) × (Fin d → ℝ)) × (Fin d → ℝ) => A.mulVec q.2 j :=
    (measurable_pi_apply j).comp ((G6_continuous_mulVec A).measurable.comp measurable_snd)
  have h3 : Measurable fun q : ((Fin d → ℝ) × (Fin d → ℝ)) × (Fin d → ℝ) => q.1.1 j :=
    (measurable_pi_apply j).comp (measurable_fst.comp measurable_fst)
  exact (measurable_const.mul ((measurable_const.mul h3).add h1)).add (measurable_const.mul h2)
theorem G6_gauss_integrable {d : ℕ} (b : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) (α : ℝ) (hα : 0 < α)
    (cs : ℝ) (u' : Fin d → ℝ) :
    Integrable (fun v => gaussOrth b A (fun j => (u' j - (cs • A.mulVec v) j) / α)) (stdG d) := by
  simp_rw [G6_gauss_section b A α hα cs u']
  refine Integrable.of_bound ?_ 1 (ae_of_all _ fun v => ?_)
  · exact (ENNReal.measurable_toReal.comp
      (measurable_measure_prodMk_right (G6_gauss_meas_set b A α cs u'))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one
theorem G6_gauss_int_eq {d : ℕ} (b : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) (α : ℝ) (hα : 0 < α)
    (cs : ℝ) (u' : Fin d → ℝ) :
    ∫ v, gaussOrth b A (fun j => (u' j - (cs • A.mulVec v) j) / α) ∂(stdG d) =
      ((stdG d).prod (((stdG d).prod (stdG d)).map
        (fun q => α • A.mulVec q.1 + cs • A.mulVec q.2))).real
        {p | ∀ j, (α * Real.sqrt b) * p.1 j + p.2 j ≤ u' j} := by
  simp_rw [G6_gauss_section b A α hα cs u']
  rw [G6_section_integral _ _ (G6_gauss_meas_set b A α cs u')]
  have hh : Measurable (fun q : (Fin d → ℝ) × (Fin d → ℝ) => α • A.mulVec q.1 + cs • A.mulVec q.2) :=
    (((G6_continuous_mulVec A).comp continuous_fst).const_smul α |>.add
      (((G6_continuous_mulVec A).comp continuous_snd).const_smul cs)).measurable
  have hm : (stdG d).prod (((stdG d).prod (stdG d)).map
      (fun q => α • A.mulVec q.1 + cs • A.mulVec q.2)) =
      ((stdG d).prod ((stdG d).prod (stdG d))).map (Prod.map id
        (fun q : (Fin d → ℝ) × (Fin d → ℝ) => α • A.mulVec q.1 + cs • A.mulVec q.2)) := by
    rw [← Measure.map_prod_map _ _ measurable_id hh, Measure.map_id]
  have hT : MeasurableSet {p : (Fin d → ℝ) × (Fin d → ℝ) | ∀ j, (α * Real.sqrt b) * p.1 j + p.2 j ≤ u' j} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le (by fun_prop) measurable_const
  rw [hm]
  simp only [measureReal_def]
  rw [Measure.map_apply (measurable_id.prodMap hh) hT]
  have hmp := measurePreserving_prodAssoc (stdG d) (stdG d) (stdG d)
  rw [← hmp.measure_preimage ((measurable_id.prodMap hh) hT).nullMeasurableSet]
  congr 2
  ext q
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, MeasurableEquiv.prodAssoc, Prod.map, id,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine forall_congr' fun j => ?_
  simp [MeasurableEquiv.coe_mk, Equiv.prodAssoc]
  constructor <;> intro h <;> linarith
theorem G6_gauss_avg : ∃ Cn : ℝ, 0 < Cn ∧ ∀ (d : ℕ), 2 ≤ d → ∀ (b : ℝ), 0 < b →
    ∀ (A : Matrix (Fin d) (Fin d) ℝ) (α : ℝ), 0 < α → ∀ (cs : ℝ) (u : Fin d → ℝ) (W : ℝ), 0 ≤ W →
    ∫ v, gaussOrth b A (fun j => (u j + W - (cs • A.mulVec v) j) / α) ∂(stdG d) -
      ∫ v, gaussOrth b A (fun j => (u j - W - (cs • A.mulVec v) j) / α) ∂(stdG d) ≤
      Cn * (W / (α * Real.sqrt b)) * Real.sqrt (Real.log d) := by
  obtain ⟨Cn, hCn, hst⟩ := strip_le
  refine ⟨Cn, hCn, fun d hd b hb A α hα cs u W hW => ?_⟩
  have e1 := G6_gauss_int_eq b A α hα cs (fun j => u j + W)
  have e2 := G6_gauss_int_eq b A α hα cs (fun j => u j - W)
  rw [e1, e2]
  have hh : Measurable (fun q : (Fin d → ℝ) × (Fin d → ℝ) => α • A.mulVec q.1 + cs • A.mulVec q.2) :=
    (((G6_continuous_mulVec A).comp continuous_fst).const_smul α |>.add
      (((G6_continuous_mulVec A).comp continuous_snd).const_smul cs)).measurable
  exact hst d hd _ (Measure.isProbabilityMeasure_map hh.aemeasurable) (α * Real.sqrt b)
    (by positivity) u W hW
end OPI
open MeasureTheory ProbabilityTheory
namespace OPI
theorem G6_deriv_bound {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n) (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (B : ℝ) (hB : 0 ≤ B) (hbdd : ∀ᵐ x ∂μ, ∀ j, |x j| ≤ B) (hmean : ∀ j, ∫ x, x j ∂μ = 0)
    (Mbar : ℝ) (hM0 : 0 ≤ Mbar) (hM4 : ∀ j, ∫ x, (x j) ^ 4 ∂μ ≤ Mbar) (b : ℝ) (hb : 0 < b)
    (A : Matrix (Fin d) (Fin d) ℝ) (Δ0 : ℝ) (hΔ0 : ∀ j k, |tcov b A j k - ∫ x, x j * x k ∂μ| ≤ Δ0)
    (u : Fin d → ℝ) (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
    (η κ Q2bd Q4bd Eloc : ℝ) (hη : 0 ≤ η) (hκ : 0 ≤ κ) (hE0 : 0 ≤ Eloc)
    (hQ2 : ∀ z : Fin d → ℝ, Q2 z ≤ Q2bd) (hQ4 : ∀ z : Fin d → ℝ, Q4 η z ≤ Q4bd)
    (hloc : ∀ z : Fin d → ℝ, ((∀ j, κ ≤ z j) ∨ (∃ j, z j ≤ -κ)) → Q4 η z ≤ Eloc)
    (hηε : Real.sqrt (1 - s) * B / Real.sqrt n ≤ η * Real.sqrt (s * b)) (ρ : ℝ)
    (hρ : ∀ r, |((iidLaw n μ).map sumW).real (Set.Iic r) - gaussOrth b A r| ≤ ρ)
    (Cn : ℝ) (hCn : ∀ (W : ℝ), 0 ≤ W →
      ∫ v, gaussOrth b A (fun j => (u j + W - (Real.sqrt s • A.mulVec v) j) / Real.sqrt (1 - s))
          ∂(stdG d) -
        ∫ v, gaussOrth b A (fun j => (u j - W - (Real.sqrt s • A.mulVec v) j) / Real.sqrt (1 - s))
          ∂(stdG d) ≤ Cn * (W / (Real.sqrt (1 - s) * Real.sqrt b)) * Real.sqrt (Real.log d)) :
    |psiDeriv ((iidLaw n μ).map sumW) b A u s| ≤
      Q2bd / (2 * (s * b)) * (Δ0 + (1 / 2) * ∫ X, (⨆ jk : Fin d × Fin d,
          |(∑ i, X i jk.1 * X i jk.2) / n - ∫ x, x jk.1 * x jk.2 ∂μ|) ∂(iidLaw n μ))
      + (1 - s) / (2 * (s * b) ^ 2) * (16 * Mbar / n / 12) *
        (Q4bd * (Cn * ((κ + η) * Real.sqrt (s * b) / (Real.sqrt (1 - s) * Real.sqrt b))
          * Real.sqrt (Real.log d) + 2 * ρ) + Eloc) := by
  set α := Real.sqrt (1 - s) with hαdef
  set ε := Real.sqrt (s * b) with hεdef
  have hα : 0 < α := Real.sqrt_pos.mpr (by linarith)
  have hα1 : α ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hε : 0 < ε := Real.sqrt_pos.mpr (by positivity)
  have hα2 : α ^ 2 = 1 - s := Real.sq_sqrt (by linarith)
  have hε2 : ε ^ 2 = s * b := Real.sq_sqrt (by positivity)
  set Dev := ∫ X, (⨆ jk : Fin d × Fin d,
          |(∑ i, X i jk.1 * X i jk.2) / n - ∫ x, x jk.1 * x jk.2 ∂μ|) ∂(iidLaw n μ)
  set W := (κ + η) * ε
  have hW : 0 ≤ W := by positivity
  set Gp := fun v : Fin d → ℝ =>
    gaussOrth b A (fun j => (u j + W - (Real.sqrt s • A.mulVec v) j) / α)
  set Gm := fun v : Fin d → ℝ =>
    gaussOrth b A (fun j => (u j - W - (Real.sqrt s • A.mulVec v) j) / α)
  set K1 := α ^ 2 / ε ^ 2 * Q2bd * (Δ0 + (1 / 2) * Dev)
  set K2 := α ^ 4 / ε ^ 4 * (16 * Mbar / n) / 12
  have hQ0 : 0 ≤ Q4bd := (Q4_nonneg η hη 0).trans (hQ4 _)
  have hK2 : 0 ≤ K2 := by positivity
  set H := fun v : Fin d → ℝ => K1 + K2 * (Q4bd * (Gp v - Gm v + 2 * ρ) + Eloc)
  have hpt : ∀ v, |∫ X, G6_stein b A u s v X ∂(iidLaw n μ)| ≤ H v := by
    intro v
    have hst := stein_bound hn μ B hB hbdd hmean (tcov b A) Δ0 hΔ0 Mbar hM4 α ε η hα hα1 hε hη
      hηε u (Real.sqrt s • A.mulVec v) Q2bd hQ2 (by omega)
    have hq := G6_Q4_int hn μ B hbdd s hs0 hs1 b hb A v u η κ Q4bd Eloc hη hκ hE0 hQ4 hloc hηε ρ hρ
    refine hst.trans ?_
    simp only [H]
    gcongr
  have hHint : Integrable H (stdG d) := by
    refine (integrable_const _).add (Integrable.const_mul ?_ _)
    refine (Integrable.const_mul ?_ _).add (integrable_const _)
    exact ((G6_gauss_integrable b A α hα (Real.sqrt s) (fun j => u j + W)).sub
      (G6_gauss_integrable b A α hα (Real.sqrt s) (fun j => u j - W))).add (integrable_const _)
  have hint : ∫ v, |∫ X, G6_stein b A u s v X ∂(iidLaw n μ)| ∂(stdG d) ≤ ∫ v, H v ∂(stdG d) :=
    integral_mono_of_nonneg (ae_of_all _ fun v => abs_nonneg _) hHint (ae_of_all _ hpt)
  have hHval : ∫ v, H v ∂(stdG d) =
      K1 + K2 * (Q4bd * ((∫ v, Gp v ∂(stdG d)) - (∫ v, Gm v ∂(stdG d)) + 2 * ρ) + Eloc) := by
    have i1 : Integrable Gp (stdG d) := G6_gauss_integrable b A α hα (Real.sqrt s) (fun j => u j + W)
    have i2 : Integrable Gm (stdG d) := G6_gauss_integrable b A α hα (Real.sqrt s) (fun j => u j - W)
    have i3 : Integrable (fun v => K2 * Q4bd * (Gp v - Gm v)) (stdG d) := (i1.sub i2).const_mul _
    have hHe : H = fun v => (K1 + K2 * (Q4bd * (2 * ρ) + Eloc)) + (K2 * Q4bd) * (Gp v - Gm v) := by
      funext v; simp only [H]; ring
    rw [hHe, integral_add (integrable_const _) i3, integral_const,
      integral_const_mul, integral_sub i1 i2]
    simp only [probReal_univ, one_smul, smul_eq_mul, one_mul]
    ring
  have hG := hCn W hW
  rw [G6_psiDeriv_eq μ B hbdd b A u s hs0 hs1 hb Q2bd hQ2, abs_mul]
  have habs := abs_integral_le_integral_abs (μ := stdG d)
    (f := fun v => ∫ X, G6_stein b A u s v X ∂(iidLaw n μ))
  have hc : |1 / (2 * (1 - s))| = 1 / (2 * α ^ 2) := by
    rw [hα2, abs_of_pos (one_div_pos.mpr (by linarith))]
  rw [hc]
  calc 1 / (2 * α ^ 2) * |∫ v, ∫ X, G6_stein b A u s v X ∂(iidLaw n μ) ∂(stdG d)|
      ≤ 1 / (2 * α ^ 2) * (K1 + K2 * (Q4bd * (Cn * (W / (α * Real.sqrt b)) * Real.sqrt (Real.log d)
          + 2 * ρ) + Eloc)) := by
        gcongr
        refine habs.trans (hint.trans ?_)
        rw [hHval]
        gcongr
    _ = _ := by
        simp only [K1, K2, W]
        rw [← hε2, ← hα2]
        field_simp
end OPI
open MeasureTheory ProbabilityTheory
namespace OPI
theorem G6_int_bdd {d : ℕ} (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] (f : (Fin d → ℝ) → ℝ)
    (hf : Continuous f) (C : ℝ) (h : ∀ᵐ x ∂μ, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (h.mono fun x hx => by rwa [Real.norm_eq_abs])
theorem G6_dev_bound : ∃ Cb : ℝ, 0 < Cb ∧ ∀ (d n : ℕ), 1 ≤ d → 1 ≤ n →
    ∀ (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] (B : ℝ), 0 ≤ B →
    (∀ᵐ x ∂μ, ∀ j, |x j| ≤ B) → ∀ (Mbar : ℝ), (∀ j, ∫ x, (x j) ^ 4 ∂μ ≤ Mbar) →
    ∫ X, (⨆ jk : Fin d × Fin d,
        |(∑ i, X i jk.1 * X i jk.2) / n - ∫ x, x jk.1 * x jk.2 ∂μ|) ∂(iidLaw n μ) ≤
      Cb * (Real.sqrt (n * Mbar * Real.log (2 * (d * d))) + 2 * B ^ 2 * Real.log (2 * (d * d))) / n := by
  obtain ⟨Cb, hCb, hbern⟩ := bernstein_max
  refine ⟨Cb, hCb, fun d n hd hn μ _ B hB hbdd Mbar hM4 => ?_⟩
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  haveI : Nonempty (Fin d × Fin d) := ⟨(⟨0, hd⟩, ⟨0, hd⟩)⟩
  set e : Fin d × Fin d → ℝ := fun jk => ∫ x, x jk.1 * x jk.2 ∂μ
  set Y : (Fin d → ℝ) → (Fin d × Fin d → ℝ) := fun x jk => x jk.1 * x jk.2 - e jk
  have hY : Measurable Y := by
    refine measurable_pi_lambda _ fun jk => ?_
    exact ((measurable_pi_apply jk.1).mul (measurable_pi_apply jk.2)).sub_const _
  set μ' := μ.map Y
  have : IsProbabilityMeasure μ' := Measure.isProbabilityMeasure_map hY.aemeasurable
  have hprod_int : ∀ j k, Integrable (fun x : Fin d → ℝ => x j * x k) μ := by
    intro j k
    refine G6_int_bdd μ _ (by fun_prop) (B ^ 2) (hbdd.mono fun x hx => ?_)
    rw [abs_mul, sq]
    exact mul_le_mul (hx j) (hx k) (abs_nonneg _) hB
  have he : ∀ jk, |e jk| ≤ B ^ 2 := by
    intro jk
    have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun x : Fin d → ℝ => x jk.1 * x jk.2)
      (C := B ^ 2) (hbdd.mono fun x hx => by
        rw [Real.norm_eq_abs, abs_mul, sq]; exact mul_le_mul (hx _) (hx _) (abs_nonneg _) hB)
    simpa [e] using this
  have hbd : ∀ᵐ y ∂μ', ∀ k, |y k| ≤ 2 * B ^ 2 := by
    rw [ae_map_iff hY.aemeasurable]
    · filter_upwards [hbdd] with x hx k
      simp only [Y]
      have h1 : |x k.1 * x k.2| ≤ B ^ 2 := by
        rw [abs_mul, sq]; exact mul_le_mul (hx _) (hx _) (abs_nonneg _) hB
      have := he k
      calc |x k.1 * x k.2 - e k| ≤ |x k.1 * x k.2| + |e k| := abs_sub _ _
        _ ≤ 2 * B ^ 2 := by linarith
    · simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun k => measurableSet_le (by fun_prop) measurable_const
  have hmean : ∀ k, ∫ y, y k ∂μ' = 0 := by
    intro k
    rw [integral_map hY.aemeasurable (measurable_pi_apply k).aestronglyMeasurable]
    simp only [Y]
    rw [integral_sub (hprod_int _ _) (integrable_const _)]
    simp [e]
  have hvar : ∀ k, (n : ℝ) * ∫ y, (y k) ^ 2 ∂μ' ≤ n * Mbar := by
    intro k
    apply mul_le_mul_of_nonneg_left _ hnpos.le
    rw [integral_map hY.aemeasurable ((measurable_pi_apply k).pow_const 2).aestronglyMeasurable]
    simp only [Y]
    have h4 : ∀ j, Integrable (fun x : Fin d → ℝ => (x j) ^ 4) μ := by
      intro j
      refine G6_int_bdd μ _ (by fun_prop) (B ^ 4) (hbdd.mono fun x hx => ?_)
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hx j) 4
    have hsq : Integrable (fun x : Fin d → ℝ => (x k.1 * x k.2) ^ 2) μ := by
      refine G6_int_bdd μ _ (by fun_prop) (B ^ 4) (hbdd.mono fun x hx => ?_)
      rw [abs_pow, abs_mul]
      have := mul_le_mul (hx k.1) (hx k.2) (abs_nonneg _) hB
      calc (|x k.1| * |x k.2|) ^ 2 ≤ (B * B) ^ 2 := pow_le_pow_left₀ (by positivity) this 2
        _ = B ^ 4 := by ring
    have hexp : ∀ x : Fin d → ℝ, (x k.1 * x k.2 - e k) ^ 2 =
        (x k.1 * x k.2) ^ 2 - 2 * e k * (x k.1 * x k.2) + e k ^ 2 := fun x => by ring
    simp_rw [hexp]
    have i1 : Integrable (fun x : Fin d → ℝ => (x k.1 * x k.2) ^ 2 - 2 * e k * (x k.1 * x k.2)) μ :=
      hsq.sub ((hprod_int k.1 k.2).const_mul (2 * e k))
    rw [integral_add i1 (integrable_const _),
      integral_sub hsq ((hprod_int k.1 k.2).const_mul (2 * e k)), integral_const_mul, integral_const]
    simp only [probReal_univ, one_smul, smul_eq_mul]
    have hle : ∫ x, (x k.1 * x k.2) ^ 2 ∂μ ≤ Mbar := by
      have : ∫ x, (x k.1 * x k.2) ^ 2 ∂μ ≤ ∫ x, ((x k.1) ^ 4 + (x k.2) ^ 4) / 2 ∂μ := by
        apply integral_mono hsq (((h4 _).add (h4 _)).div_const 2)
        intro x
        show (x k.1 * x k.2) ^ 2 ≤ (x k.1 ^ 4 + x k.2 ^ 4) / 2
        nlinarith [sq_nonneg (x k.1 ^ 2 - x k.2 ^ 2)]
      rw [integral_div, integral_add (h4 _) (h4 _)] at this
      have := hM4 k.1; have := hM4 k.2
      linarith
    have : (∫ x, x k.1 * x k.2 ∂μ) = e k := rfl
    rw [this]
    nlinarith [sq_nonneg (e k)]
  have hb := hbern n μ' (2 * B ^ 2) (n * Mbar) (by positivity) (by
      rcases isEmpty_or_nonempty (Fin d × Fin d) with h | ⟨⟨k⟩⟩
      · exact (h.false (Classical.arbitrary _)).elim
      · exact (mul_nonneg hnpos.le (integral_nonneg fun y => sq_nonneg _)).trans (hvar k))
    hbd hmean hvar
  simp only [Fintype.card_prod, Fintype.card_fin] at hb
  have hpt : ∀ X : Fin n → Fin d → ℝ, (⨆ jk : Fin d × Fin d,
      |(∑ i, X i jk.1 * X i jk.2) / n - ∫ x, x jk.1 * x jk.2 ∂μ|) =
      (n : ℝ)⁻¹ * ⨆ jk : Fin d × Fin d, |∑ i, (fun i => Y (X i)) i jk| := by
    intro X
    rw [Real.mul_iSup_of_nonneg (inv_nonneg.mpr hnpos.le)]
    congr 1; funext jk
    simp only [Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [show (∫ x, x jk.1 * x jk.2 ∂μ) = e jk from rfl]
    congr 1
    field_simp
    rw [abs_div, abs_of_pos hnpos]
    field_simp
  simp_rw [hpt]
  rw [integral_const_mul]
  have hmap : (iidLaw n μ).map (fun X i => Y (X i)) = Measure.pi (fun _ : Fin n => μ') := by
    unfold iidLaw
    exact Measure.pi_map_pi (fun _ => hY.aemeasurable)
  have hmeasS : Measurable (fun Z : Fin n → Fin d × Fin d → ℝ =>
      ⨆ k : Fin d × Fin d, |∑ i, Z i k|) := by
    refine Measurable.iSup fun k => ?_
    exact (Finset.measurable_sum _ fun i _ => (measurable_pi_apply k).comp (measurable_pi_apply i)).abs
  have hmeasYY : Measurable (fun X : Fin n → Fin d → ℝ => fun i => Y (X i)) :=
    measurable_pi_lambda _ fun i => hY.comp (measurable_pi_apply i)
  have := integral_map (μ := iidLaw n μ) hmeasYY.aemeasurable hmeasS.aestronglyMeasurable
  rw [hmap] at this
  rw [← this]
  rw [div_eq_inv_mul, mul_comm Cb, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hnpos.le)
  push_cast at hb
  rw [mul_assoc (n : ℝ)] at hb
  linarith
end OPI
namespace OPI
theorem G6_arA0 (C2 b Cb Mbar β q m l Ln Δ0 Dev Λ R : ℝ) (hb : 0 < b) (hC2 : 0 < C2) (hCb : 0 < Cb)
    (hM : 0 ≤ Mbar) (hβ : 0 ≤ β) (hq : 1 ≤ q) (hm : 1 ≤ m) (hLn : 1 ≤ Ln) (hl : l ^ 2 = q ^ 2 + Ln)
    (hΔ : 0 ≤ Δ0) (hΛ0 : 0 ≤ Λ) (hΛ : Λ ≤ Ln) (hDev0 : 0 ≤ Dev)
    (hDev : Dev ≤ Cb * (m * Real.sqrt (3 * Mbar) * q + 6 * β * l ^ 2 * q ^ 2) / m ^ 2)
    (hLn2 : Ln ^ 2 ≤ 16 * m) (hR : R * m = q ^ 3 * Ln + q ^ 4) (hR1 : R ≤ 1) :
    2 * (C2 * q ^ 2 * (Δ0 + Dev / 2) / (2 * b)) * Λ ≤
      C2 / b * (q ^ 2 * Ln * Δ0) + C2 / (2 * b) * Cb * (Real.sqrt (3 * Mbar) + 102 * β) * R := by
  have hm0 : 0 < m := by linarith
  have hq0 : 0 < q := by linarith
  have hs : 0 ≤ Real.sqrt (3 * Mbar) := Real.sqrt_nonneg _
  have hR0 : 0 ≤ R := by
    have : 0 ≤ R * m := by rw [hR]; positivity
    exact nonneg_of_mul_nonneg_left this hm0
  have h1 : q ^ 2 * Ln * Dev ≤ Cb * (Real.sqrt (3 * Mbar) * (q ^ 3 * Ln / m) +
      6 * β * (q ^ 4 * l ^ 2 * Ln / m ^ 2)) := by
    have := mul_le_mul_of_nonneg_left hDev (by positivity : (0:ℝ) ≤ q ^ 2 * Ln)
    refine this.trans (le_of_eq ?_)
    field_simp
  have h2 : q ^ 3 * Ln / m ≤ R := by
    rw [div_le_iff₀ hm0, hR]; nlinarith [pow_pos hq0 4]
  have h3 : q ^ 4 * l ^ 2 * Ln / m ^ 2 ≤ 17 * R := by
    rw [hl, div_le_iff₀ (by positivity)]
    have hq3 : q ^ 3 ≤ R * m := by rw [hR]; nlinarith [pow_pos hq0 3, pow_pos hq0 4]
    have hq4 : q ^ 4 ≤ R * m := by rw [hR]; nlinarith [pow_pos hq0 3]
    have e1 : q ^ 4 * (q ^ 2 + Ln) * Ln = (q ^ 3 * Ln) * q ^ 3 + q ^ 4 * Ln ^ 2 := by ring
    rw [e1]
    have a1 : (q ^ 3 * Ln) * q ^ 3 ≤ (R * m) * (R * m) := by
      apply mul_le_mul _ hq3 (by positivity) (by positivity)
      rw [hR]; nlinarith [pow_pos hq0 4]
    have a2 : q ^ 4 * Ln ^ 2 ≤ (R * m) * (16 * m) :=
      mul_le_mul hq4 hLn2 (by positivity) (by positivity)
    have a3 : (R * m) * (R * m) ≤ R * m ^ 2 := by
      have : R * R ≤ R := by nlinarith
      nlinarith [sq_nonneg m]
    have a4 : (R * m) * (16 * m) = 16 * R * m ^ 2 := by ring
    nlinarith
  have h4 : q ^ 2 * Ln * Dev ≤ Cb * (Real.sqrt (3 * Mbar) + 102 * β) * R := by
    refine h1.trans ?_
    have := mul_le_mul_of_nonneg_left h2 hs
    have := mul_le_mul_of_nonneg_left h3 (by positivity : (0:ℝ) ≤ 6 * β)
    nlinarith
  have hLHS : 2 * (C2 * q ^ 2 * (Δ0 + Dev / 2) / (2 * b)) * Λ =
      C2 / b * (q ^ 2 * Λ * Δ0) + C2 / (2 * b) * (q ^ 2 * Λ * Dev) := by
    field_simp
  rw [hLHS]
  have b1 : q ^ 2 * Λ * Δ0 ≤ q ^ 2 * Ln * Δ0 := by gcongr
  have b2 : q ^ 2 * Λ * Dev ≤ q ^ 2 * Ln * Dev := by gcongr
  have c1 := mul_le_mul_of_nonneg_left b1 (by positivity : (0:ℝ) ≤ C2 / b)
  have c2 := mul_le_mul_of_nonneg_left (b2.trans h4) (by positivity : (0:ℝ) ≤ C2 / (2 * b))
  linarith
theorem G6_arA (C2 b Cb Mbar β Ld n L q m l Ln Δ0 Dev Λ R : ℝ) (hb : 0 < b) (hC2 : 0 < C2)
    (hCb : 0 < Cb) (hM : 0 ≤ Mbar) (hβ : 0 ≤ β) (hq : 1 ≤ q) (hm : 1 ≤ m) (hLn : 1 ≤ Ln)
    (hqL : Ld = q ^ 2) (hmn : n = m ^ 2) (hlL : L = l ^ 2) (hL : L = Ld + Ln)
    (hΔ : 0 ≤ Δ0) (hΛ0 : 0 ≤ Λ) (hΛ : Λ ≤ Ln) (hDev0 : 0 ≤ Dev)
    (hDev : Dev ≤ Cb * (Real.sqrt (n * Mbar * (3 * Ld)) + 2 * (β * L) * (3 * Ld)) / n)
    (hLn2 : Ln ^ 2 ≤ 16 * m) (hR : R * m = q ^ 3 * Ln + q ^ 4) (hR1 : R ≤ 1) :
    2 * (C2 * Ld * (Δ0 + Dev / 2) / (2 * b)) * Λ ≤
      C2 / b * (Ld * Ln * Δ0) + C2 / (2 * b) * Cb * (Real.sqrt (3 * Mbar) + 102 * β) * R := by
  subst hqL hmn
  have hl : l ^ 2 = q ^ 2 + Ln := by rw [← hlL, hL]
  have hm0 : 0 < m := by linarith
  have hsq : Real.sqrt (m ^ 2 * Mbar * (3 * q ^ 2)) = m * Real.sqrt (3 * Mbar) * q := by
    have : m ^ 2 * Mbar * (3 * q ^ 2) = (m * q) ^ 2 * (3 * Mbar) := by ring
    rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]; ring
  rw [hsq] at hDev
  refine G6_arA0 C2 b Cb Mbar β q m l Ln Δ0 Dev Λ R hb hC2 hCb hM hβ hq hm hLn hl hΔ hΛ0 hΛ hDev0
    (hDev.trans (le_of_eq ?_)) hLn2 hR hR1
  rw [hlL]; ring
theorem G6_alg1 (s b Q2bd Δ0 Dev M Q4bd Cn κ η Ld ρ Eloc : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
    (hb : 0 < b) (hM : 0 ≤ M) (hQ4 : 0 ≤ Q4bd) (hCn : 0 ≤ Cn) (hκη : 0 ≤ κ + η) (hLd : 0 ≤ Ld)
    (hρ : 0 ≤ ρ) (hE : 0 ≤ Eloc) :
    Q2bd / (2 * (s * b)) * (Δ0 + (1 / 2) * Dev) + (1 - s) / (2 * (s * b) ^ 2) * M *
      (Q4bd * (Cn * ((κ + η) * Real.sqrt (s * b) / (Real.sqrt (1 - s) * Real.sqrt b))
        * Real.sqrt Ld + 2 * ρ) + Eloc) ≤
      (Q2bd * (Δ0 + (1 / 2) * Dev) / (2 * b)) / s
      + (M * Q4bd * Cn * (κ + η) * Real.sqrt Ld / (2 * b ^ 2)) / (s * Real.sqrt s)
      + (M * (Q4bd * (2 * ρ) + Eloc) / (2 * b ^ 2)) / s ^ 2 := by
  rw [Real.sqrt_mul hs0.le b]
  set σ := Real.sqrt s with hσdef
  set τ := Real.sqrt (1 - s) with hτdef
  set c := Real.sqrt b with hcdef
  set P := M * Q4bd * Cn * (κ + η) * Real.sqrt Ld
  have hσ : 0 < σ := Real.sqrt_pos.mpr hs0
  have hτ : 0 < τ := Real.sqrt_pos.mpr (by linarith)
  have hc : 0 < c := Real.sqrt_pos.mpr hb
  have hσ2 : σ ^ 2 = s := Real.sq_sqrt hs0.le
  have hτ2 : τ ^ 2 = 1 - s := Real.sq_sqrt (by linarith)
  have hτ1 : τ ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hP : 0 ≤ P := by positivity
  have e : (1 - s) / (2 * (s * b) ^ 2) * M *
      (Q4bd * (Cn * ((κ + η) * (σ * c) / (τ * c)) * Real.sqrt Ld + 2 * ρ) + Eloc) =
      (P / (2 * b ^ 2)) * τ / (s * σ) + (1 - s) * ((M * (Q4bd * (2 * ρ) + Eloc) / (2 * b ^ 2)) / s ^ 2) := by
    rw [← hτ2, ← hσ2]
    field_simp
    ring
  rw [e]
  have h1 : (P / (2 * b ^ 2)) * τ / (s * σ) ≤ (P / (2 * b ^ 2)) / (s * σ) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_of_le_one_right (by positivity) hτ1
  have h2 : (1 - s) * ((M * (Q4bd * (2 * ρ) + Eloc) / (2 * b ^ 2)) / s ^ 2) ≤
      (M * (Q4bd * (2 * ρ) + Eloc) / (2 * b ^ 2)) / s ^ 2 := by
    apply mul_le_of_le_one_left (by positivity) (by linarith)
  have h3 : Q2bd / (2 * (s * b)) * (Δ0 + (1 / 2) * Dev) = (Q2bd * (Δ0 + (1 / 2) * Dev) / (2 * b)) / s := by
    field_simp
  linarith
theorem G6_sqrt_t (K Ld L n q m l k : ℝ) (hq : 0 ≤ q) (hm : 0 < m) (hl : 0 ≤ l) (hk : 0 ≤ k)
    (hqL : Ld = q ^ 2) (hmn : n = m ^ 2) (hlL : L = l ^ 2) (hkK : K = k ^ 2) :
    Real.sqrt (K * Ld * L / n) = k * q * l / m := by
  rw [hqL, hmn, hlL, hkK]
  have : k ^ 2 * q ^ 2 * l ^ 2 / m ^ 2 = (k * q * l / m) ^ 2 := by field_simp
  rw [this, Real.sqrt_sq (by positivity)]
theorem G6_arB (Mbar C4 Cn b K' K Ld n L t κ0 η q m l k R : ℝ) (hM : 0 ≤ Mbar) (hC4 : 0 ≤ C4)
    (hCn : 0 ≤ Cn) (hb : 0 < b) (hK' : 0 ≤ K') (hq : 1 ≤ q) (hm : 1 ≤ m) (hl : 1 ≤ l) (hk : 1 ≤ k)
    (hqL : Ld = q ^ 2) (hmn : n = m ^ 2) (hlL : L = l ^ 2) (hkK : K = k ^ 2) (ht : t = K * Ld * L / n)
    (hκ0 : 0 ≤ κ0) (hκ0l : κ0 ≤ 4 * l) (hη0 : 0 ≤ η) (hη : η ≤ K') (hR4 : q ^ 4 ≤ R * m) :
    2 * (2 * ((16 * Mbar / n / 12) * (C4 * Ld ^ 2) * Cn * (κ0 + η + η) * Real.sqrt Ld / (2 * b ^ 2))
      / Real.sqrt t) ≤ 8 / 3 * (Mbar * C4 * Cn / b ^ 2) * (4 + 2 * K') * R := by
  have hm0 : 0 < m := by linarith
  have hst : Real.sqrt t = k * q * l / m := by
    rw [ht]; exact G6_sqrt_t K Ld L n q m l k (by linarith) hm0 (by linarith) (by linarith) hqL hmn hlL hkK
  have hsq : Real.sqrt Ld = q := by rw [hqL, Real.sqrt_sq (by linarith)]
  rw [hst, hsq, hqL, hmn]
  have hR0 : 0 ≤ R := by
    have : 0 ≤ R * m := le_trans (by positivity) hR4
    exact nonneg_of_mul_nonneg_left this hm0
  have key : (κ0 + η + η) / (k * l) ≤ 4 + 2 * K' := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul hk hl zero_le_one (by linarith)]
  have e : 2 * (2 * ((16 * Mbar / m ^ 2 / 12) * (C4 * (q ^ 2) ^ 2) * Cn * (κ0 + η + η) * q /
      (2 * b ^ 2)) / (k * q * l / m)) =
      8 / 3 * (Mbar * C4 * Cn / b ^ 2) * ((κ0 + η + η) / (k * l)) * (q ^ 4 / m) := by
    have : 0 < q := by linarith
    have : 0 < k := by linarith
    have : 0 < l := by linarith
    field_simp
    ring
  rw [e]
  have h4m : q ^ 4 / m ≤ R := by rw [div_le_iff₀ hm0]; exact hR4
  have hA : 0 ≤ 8 / 3 * (Mbar * C4 * Cn / b ^ 2) := by positivity
  have hB : 0 ≤ (κ0 + η + η) / (k * l) := by positivity
  calc 8 / 3 * (Mbar * C4 * Cn / b ^ 2) * ((κ0 + η + η) / (k * l)) * (q ^ 4 / m)
      ≤ 8 / 3 * (Mbar * C4 * Cn / b ^ 2) * (4 + 2 * K') * (q ^ 4 / m) := by gcongr
    _ ≤ 8 / 3 * (Mbar * C4 * Cn / b ^ 2) * (4 + 2 * K') * R := by gcongr
theorem G6_arCE (Mbar C4 Cl b K Ld n L t ρ R : ℝ) (hM : 0 ≤ Mbar) (hC4 : 0 ≤ C4) (hCl : 0 ≤ Cl)
    (hb : 0 < b) (hK : 0 < K) (hKbig : 16 * Mbar * C4 / (3 * b ^ 2) ≤ K) (hLd : 1 ≤ Ld)
    (hLdL : Ld ≤ L) (hn : 0 < n) (ht : t = K * Ld * L / n) (hρ : 0 ≤ ρ) (hRn : 1 / n ≤ R) :
    2 * ((16 * Mbar / n / 12) * (C4 * Ld ^ 2 * (2 * ρ) + Cl * t) / (2 * b ^ 2) / t) ≤
      ρ / 2 + 4 * Mbar * Cl / (3 * b ^ 2) * R := by
  have hL : 0 < L := by linarith
  have ht0 : 0 < t := by rw [ht]; positivity
  have e : 2 * ((16 * Mbar / n / 12) * (C4 * Ld ^ 2 * (2 * ρ) + Cl * t) / (2 * b ^ 2) / t) =
      (8 * Mbar * C4 / (3 * b ^ 2)) * (Ld / (K * L)) * ρ + 4 * Mbar * Cl / (3 * b ^ 2) * (1 / n) := by
    rw [ht]; field_simp; ring
  rw [e]
  have h1 : (8 * Mbar * C4 / (3 * b ^ 2)) * (Ld / (K * L)) ≤ 1 / 2 := by
    have : Ld / (K * L) ≤ 1 / K := by
      rw [div_le_div_iff₀ (by positivity) hK]; nlinarith
    calc (8 * Mbar * C4 / (3 * b ^ 2)) * (Ld / (K * L)) ≤ (8 * Mbar * C4 / (3 * b ^ 2)) * (1 / K) := by
          gcongr
      _ ≤ 1 / 2 := by
          rw [mul_one_div, div_le_iff₀ hK]
          have : 8 * Mbar * C4 / (3 * b ^ 2) = (16 * Mbar * C4 / (3 * b ^ 2)) / 2 := by ring
          rw [this]; linarith
  have h2 := mul_le_mul_of_nonneg_right h1 hρ
  have h3 : 4 * Mbar * Cl / (3 * b ^ 2) * (1 / n) ≤ 4 * Mbar * Cl / (3 * b ^ 2) * R := by gcongr
  linarith
theorem G6_arD (K Ld n L Ln t q m l k R : ℝ) (hq : 1 ≤ q) (hm : 1 ≤ m) (hl : 0 ≤ l) (hk : 0 ≤ k)
    (hLn : 1 ≤ Ln) (hqL : Ld = q ^ 2) (hmn : n = m ^ 2) (hlL : L = l ^ 2) (hkK : K = k ^ 2)
    (hL : L = Ld + Ln) (ht : t = K * Ld * L / n) (hR : R * m = q ^ 3 * Ln + q ^ 4) :
    Real.sqrt t * Ld ≤ k * R := by
  have hm0 : 0 < m := by linarith
  have hst : Real.sqrt t = k * q * l / m := by
    rw [ht]; exact G6_sqrt_t K Ld L n q m l k (by linarith) hm0 hl hk hqL hmn hlL hkK
  rw [hst, hqL]
  have hlq : l ≤ q + Ln := by
    have h2 : l ^ 2 ≤ (q + Ln) ^ 2 := by rw [← hlL, hL, hqL]; nlinarith
    exact (pow_le_pow_iff_left₀ hl (by linarith) two_ne_zero).mp h2
  have : k * q * l / m * q ^ 2 = k * (q ^ 3 * l) / m := by ring
  rw [this, div_le_iff₀ hm0, mul_assoc k R m, hR]
  apply mul_le_mul_of_nonneg_left _ hk
  have : q ^ 3 * l ≤ q ^ 3 * (q + Ln) := mul_le_mul_of_nonneg_left hlq (by positivity)
  nlinarith
theorem G6_ar_eta (B b n t s : ℝ) (hB : 0 ≤ B) (hb : 0 < b) (hn : 0 < n) (ht : 0 < t)
    (hts : t ≤ s) (hs1 : s < 1) :
    Real.sqrt (1 - s) * B / Real.sqrt n ≤ B / Real.sqrt (n * t * b) * Real.sqrt (s * b) := by
  have hs0 : 0 < s := lt_of_lt_of_le ht hts
  rw [Real.sqrt_mul (by positivity) b, Real.sqrt_mul hn.le t, Real.sqrt_mul hs0.le b]
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hss : Real.sqrt t ≤ Real.sqrt s := Real.sqrt_le_sqrt hts
  have h1 : Real.sqrt (1 - s) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have e : B / (Real.sqrt n * Real.sqrt t * Real.sqrt b) * (Real.sqrt s * Real.sqrt b) =
      B / Real.sqrt n * (Real.sqrt s / Real.sqrt t) := by field_simp
  rw [e]
  have h2 : 1 ≤ Real.sqrt s / Real.sqrt t := by rw [le_div_iff₀ hst]; linarith
  have h3 : 0 ≤ B / Real.sqrt n := by positivity
  calc Real.sqrt (1 - s) * B / Real.sqrt n = Real.sqrt (1 - s) * (B / Real.sqrt n) := by ring
    _ ≤ 1 * (B / Real.sqrt n) := by gcongr
    _ ≤ B / Real.sqrt n * (Real.sqrt s / Real.sqrt t) := by nlinarith
end OPI
namespace OPI
theorem G6_one_le_log (x : ℝ) (hx : 3 ≤ x) : 1 ≤ Real.log x := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith
theorem G6_eta_le (B b β K Ld L n t : ℝ) (hB : 0 ≤ B) (hb : 0 < b) (hβ : 0 < β) (hK : 1 ≤ K)
    (hLd : 1 ≤ Ld) (hL : 1 ≤ L) (hn : 0 < n) (ht : t = K * Ld * L / n) (hBL : B ^ 2 ≤ β * L) :
    B / Real.sqrt (n * t * b) ≤ Real.sqrt (β / b) / Real.sqrt Ld := by
  have hnt : n * t = K * Ld * L := by rw [ht]; field_simp
  rw [hnt, div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by linarith))]
  rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_sq hB, ← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  have e : β / b * (K * Ld * L * b) = β * L * (K * Ld) := by field_simp
  rw [e]
  have h1 : B ^ 2 * Ld ≤ β * L * Ld := mul_le_mul_of_nonneg_right hBL (by linarith)
  have h2 : β * L * Ld ≤ β * L * (K * Ld) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  linarith
theorem G6_kappa_le (Ld Ln Λ : ℝ) (hLd : 0 ≤ Ld) (hΛ0 : 0 ≤ Λ) (hΛ : Λ ≤ Ln) :
    Real.sqrt (16 * Ld + 4 * Λ) ≤ 4 * Real.sqrt (Ld + Ln) := by
  have h : Real.sqrt (16 * (Ld + Ln)) = 4 * Real.sqrt (Ld + Ln) := by
    rw [Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [← h]
  apply Real.sqrt_le_sqrt; linarith
theorem G6_Eloc (d t Ld : ℝ) (hd : 0 < d) (ht : 0 < t) (hLd : Ld = Real.log d) (hLd0 : 0 ≤ Ld)
    (hΛ0 : 0 ≤ Real.log (1 / t)) :
    d ^ 4 * Real.exp (-(Real.sqrt (16 * Ld + 4 * Real.log (1 / t))) ^ 2 / 4) = t := by
  rw [Real.sq_sqrt (by positivity)]
  have e : -(16 * Ld + 4 * Real.log (1 / t)) / 4 = -(4 * Ld) + Real.log t := by
    rw [one_div, Real.log_inv]; ring
  have h4 : Real.exp (4 * Real.log d) = d ^ 4 := by
    rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hd]
  rw [e, Real.exp_add, Real.exp_log ht, Real.exp_neg, hLd, h4]
  field_simp
theorem G6_log_sq_le (n : ℝ) (hn : 1 ≤ n) : Real.log n ^ 2 ≤ 16 * Real.sqrt n := by
  have h0 : 0 ≤ Real.log n := Real.log_nonneg hn
  have h1 := Real.log_le_rpow_div (by linarith : (0:ℝ) ≤ n) (by norm_num : (0:ℝ) < 1 / 4)
  have h2 : Real.log n ≤ 4 * n ^ (1 / 4 : ℝ) := by
    have : n ^ (1 / 4 : ℝ) / (1 / 4) = 4 * n ^ (1 / 4 : ℝ) := by ring
    linarith
  have h3 : (n ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt n := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have h4 : Real.log n ^ 2 ≤ (4 * n ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ h0 h2 2
  rw [mul_pow, h3] at h4
  linarith
theorem G6_t_facts (K Ld L Ln n q m R t : ℝ) (hK1 : 1 ≤ K) (hLd1 : 1 ≤ Ld) (hLn1 : 1 ≤ Ln)
    (hL : L = Ld + Ln) (hqL : Ld = q ^ 2) (hmn : n = m ^ 2) (hq1 : 1 ≤ q) (hm1 : 1 ≤ m)
    (hRm : R * m = q ^ 3 * Ln + q ^ 4) (hRK : 4 * K * R ≤ 1) (ht : t = K * Ld * L / n) :
    0 < t ∧ t ≤ 1 / 2 ∧ 1 ≤ n * t := by
  have hm0 : 0 < m := by linarith
  have hn0 : 0 < n := by rw [hmn]; positivity
  have hL0 : 0 < L := by linarith
  have ht0 : 0 < t := by rw [ht]; exact div_pos (by positivity) hn0
  refine ⟨ht0, ?_, ?_⟩
  · have e1 : t * m = K * (q ^ 2 * (q ^ 2 + Ln)) / m := by
      rw [ht, hL, hqL, hmn]; field_simp
    have e2 : q ^ 2 * (q ^ 2 + Ln) ≤ R * m := by
      rw [hRm]
      have : q ^ 2 * Ln ≤ q ^ 3 * Ln := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        nlinarith
      nlinarith
    have hR0 : 0 ≤ R := by
      have : 0 ≤ R * m := le_trans (by positivity) e2
      exact nonneg_of_mul_nonneg_left this hm0
    have e3 : t * m ≤ K * R := by
      rw [e1, div_le_iff₀ hm0]
      have := mul_le_mul_of_nonneg_left e2 (by linarith : (0:ℝ) ≤ K)
      linarith
    have e4 : t ≤ t * m := le_mul_of_one_le_right ht0.le hm1
    have e5 : K * R ≤ 4 * K * R := by nlinarith
    linarith
  · have : n * t = K * Ld * L := by rw [ht]; field_simp
    rw [this]
    have h1 : 1 ≤ Ld * L := by nlinarith
    nlinarith
theorem G6_log2dd (d : ℝ) (hd : 3 ≤ d) : Real.log (2 * (d * d)) ≤ 3 * Real.log d := by
  rw [← Real.log_rpow (by linarith)]
  apply Real.log_le_log (by positivity)
  have : d ^ (3 : ℝ) = d ^ 3 := by norm_cast
  rw [this]; nlinarith
theorem G6_Rn (R n m q : ℝ) (hmn : n = m ^ 2) (hm1 : 1 ≤ m) (hq1 : 1 ≤ q) (hR4 : q ^ 4 ≤ R * m) :
    1 / n ≤ R := by
  subst hmn
  have hm0 : 0 < m := by linarith
  rw [div_le_iff₀ (by positivity)]
  have h1 : 1 ≤ q ^ 4 := one_le_pow₀ hq1
  have h2 : 1 ≤ q ^ 4 * m := by nlinarith
  have h3 : q ^ 4 * m ≤ R * m * m := mul_le_mul_of_nonneg_right hR4 (by linarith)
  nlinarith
theorem G6_combine (ρ Γ S a1 b1 c1 P X1 X2 X3 X4 R : ℝ) (h0 : ρ ≤ 2 * Γ + S)
    (hΓ : 2 * Γ = a1 + b1 + c1) (hA : a1 ≤ P + X1 * R) (hB : b1 ≤ X2 * R)
    (hC : c1 ≤ ρ / 2 + X3 * R) (hD : S ≤ X4 * R) :
    ρ ≤ 2 * P + 2 * (X1 + X2 + X3 + X4) * R := by
  linarith
end OPI
open MeasureTheory ProbabilityTheory
namespace OPI
theorem G6_gaussOrth_mem {d : ℕ} (b : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) :
    0 ≤ gaussOrth b A u ∧ gaussOrth b A u ≤ 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩
set_option maxHeartbeats 1000000 in
theorem G6_bounded_clt (b β Mbar : ℝ) (hb : 0 < b) (hβ : 0 < β) (hM : 0 < Mbar) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d n : ℕ), 3 ≤ d → 3 ≤ n →
      ∀ (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] (B : ℝ), 0 < B →
      B ^ 2 ≤ β * Real.log (d * n) →
      (∀ᵐ x ∂μ, ∀ j, |x j| ≤ B) → (∀ j, ∫ x, x j ∂μ = 0) → (∀ j, ∫ x, (x j) ^ 4 ∂μ ≤ Mbar) →
      ∀ (A : Matrix (Fin d) (Fin d) ℝ), (∀ j, b + (A * A.transpose) j j ≤ 1) →
      ∀ (Δ0 : ℝ), (∀ j k, |tcov b A j k - ∫ x, x j * x k ∂μ| ≤ Δ0) →
      ∀ u : Fin d → ℝ,
        |(iidLaw n μ).real {X | ∀ j, sumW X j ≤ u j} - gaussOrth b A u| ≤
          C * (((Real.log d) ^ (3 / 2 : ℝ) * Real.log n + (Real.log d) ^ 2) / Real.sqrt n
            + Real.log n * Real.log d * Δ0) := by
  obtain ⟨Cs, hCs, hsmooth⟩ := G6_smooth
  obtain ⟨C2, hC2, hQ2le⟩ := Q2_le
  obtain ⟨Cb, hCb, hdev⟩ := G6_dev_bound
  obtain ⟨Cn, hCn, havg⟩ := G6_gauss_avg
  set K' := Real.sqrt (β / b) with hK'def
  have hK'0 : 0 ≤ K' := Real.sqrt_nonneg _
  obtain ⟨C4, hC4, hQ4le⟩ := Q4_le K' hK'0
  obtain ⟨Cl, hCl, hQ4loc⟩ := Q4_loc K' hK'0
  set K := max 1 (16 * Mbar * C4 / (3 * b ^ 2)) with hKdef
  have hK1 : 1 ≤ K := le_max_left _ _
  have hKbig : 16 * Mbar * C4 / (3 * b ^ 2) ≤ K := le_max_right _ _
  set k := Real.sqrt K with hkdef
  have hk1 : 1 ≤ k := Real.one_le_sqrt.mpr hK1
  have hkK : K = k ^ 2 := (Real.sq_sqrt (by linarith)).symm
  set Kc := C2 / (2 * b) * Cb * (Real.sqrt (3 * Mbar) + 102 * β)
    + 8 / 3 * (Mbar * C4 * Cn / b ^ 2) * (4 + 2 * K') + 4 * Mbar * Cl / (3 * b ^ 2)
    + Cs / Real.sqrt b * k with hKcdef
  have hKc : 0 ≤ Kc := by positivity
  refine ⟨4 * K + 2 * (C2 / b) + 2 * Kc, by positivity, ?_⟩
  intro d n hd hn μ _ B hB0 hBL hbdd hmean hM4 A hA Δ0 hΔ0 u
  set C := 4 * K + 2 * (C2 / b) + 2 * Kc with hCdef
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set Ld := Real.log d with hLddef
  set Ln := Real.log n with hLndef
  set L := Real.log (d * n) with hLdef
  have hLd1 : 1 ≤ Ld := G6_one_le_log _ hd'
  have hLn1 : 1 ≤ Ln := G6_one_le_log _ hn'
  have hLsum : L = Ld + Ln := Real.log_mul (by positivity) (by positivity)
  have hΔ00 : 0 ≤ Δ0 := (abs_nonneg _).trans (hΔ0 ⟨0, by omega⟩ ⟨0, by omega⟩)
  set R := (Ld ^ (3 / 2 : ℝ) * Ln + Ld ^ 2) / Real.sqrt n with hRdef
  set q := Real.sqrt Ld with hqdef
  set m := Real.sqrt n with hmdef
  set l := Real.sqrt L with hldef
  have hq1 : 1 ≤ q := Real.one_le_sqrt.mpr hLd1
  have hm1 : 1 ≤ m := Real.one_le_sqrt.mpr (by linarith)
  have hl1 : 1 ≤ l := Real.one_le_sqrt.mpr (by linarith)
  have hqL : Ld = q ^ 2 := (Real.sq_sqrt (by linarith)).symm
  have hmn : (n : ℝ) = m ^ 2 := (Real.sq_sqrt (by linarith)).symm
  have hlL : L = l ^ 2 := (Real.sq_sqrt (by linarith)).symm
  have hq3 : Ld ^ (3 / 2 : ℝ) = q ^ 3 := by
    rw [hqdef, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hRm : R * m = q ^ 3 * Ln + q ^ 4 := by
    rw [hRdef, hq3, hqL]
    have : 0 < m := by linarith
    field_simp
  have hR0 : 0 ≤ R := by positivity
  have hS : {X : Fin n → Fin d → ℝ | ∀ j, sumW X j ≤ u j} = sumW ⁻¹' Set.Iic u := by
    ext X; simp [Pi.le_def]
  have hD1 : |(iidLaw n μ).real {X | ∀ j, sumW X j ≤ u j} - gaussOrth b A u| ≤ 1 := by
    have h1 : 0 ≤ (iidLaw n μ).real {X : Fin n → Fin d → ℝ | ∀ j, sumW X j ≤ u j} := measureReal_nonneg
    have h2 : (iidLaw n μ).real {X : Fin n → Fin d → ℝ | ∀ j, sumW X j ≤ u j} ≤ 1 := measureReal_le_one
    have := G6_gaussOrth_mem b A u
    rw [abs_le]; constructor <;> linarith
  by_cases htriv : 1 ≤ C * R
  · refine hD1.trans (htriv.trans ?_)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have : 0 ≤ Ln * Ld * Δ0 := by positivity
    linarith
  push Not at htriv
  have hRK : 4 * K * R ≤ 1 := by
    have : 4 * K * R ≤ C * R := by
      apply mul_le_mul_of_nonneg_right _ hR0
      have : 0 ≤ 2 * (C2 / b) + 2 * Kc := by positivity
      linarith
    linarith
  have hR1 : R ≤ 1 := by
    have := mul_le_mul_of_nonneg_right (by linarith : (1:ℝ) ≤ 4 * K) hR0
    linarith
  set t := K * Ld * L / n with htdef
  obtain ⟨ht0, ht12, hnt1⟩ := G6_t_facts K Ld L Ln n q m R t hK1 hLd1 hLn1 hLsum hqL hmn hq1 hm1
    hRm hRK htdef
  set Λ := Real.log (1 / t) with hΛdef
  have hΛ0 : 0 ≤ Λ := Real.log_nonneg (by rw [le_div_iff₀ ht0]; linarith)
  have hΛn : Λ ≤ Ln := by
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ ht0]; linarith
  set η := B / Real.sqrt (n * t * b) with hηdef
  have hη0 : 0 ≤ η := by positivity
  have hηK : η ≤ K' / Real.sqrt Ld :=
    G6_eta_le B b β K Ld L n t hB0.le hb hβ hK1 hLd1 (by linarith) hn0 htdef hBL
  have hηK' : η ≤ K' := by
    refine hηK.trans ?_
    rw [div_le_iff₀ (by linarith)]
    exact le_mul_of_one_le_right hK'0 hq1
  set κ0 := Real.sqrt (16 * Ld + 4 * Λ) with hκ0def
  have hκ00 : 0 ≤ κ0 := Real.sqrt_nonneg _
  set κ := κ0 + η with hκdef
  have hκl : κ0 ≤ 4 * l := by
    rw [hldef, hLsum]; exact G6_kappa_le Ld Ln Λ (by linarith) hΛ0 hΛn
  set Eloc := Cl * (d : ℝ) ^ 4 * Real.exp (-(κ - η) ^ 2 / 4) with hElocdef
  have hEloc : Eloc = Cl * t := by
    rw [hElocdef, show κ - η = κ0 by rw [hκdef]; ring, mul_assoc]
    rw [G6_Eloc d t Ld (by positivity) ht0 hLddef (by linarith) hΛ0]
  have hE0 : 0 ≤ Eloc := by rw [hEloc]; positivity
  set μW := (iidLaw n μ).map sumW with hμWdef
  have hμWp : IsProbabilityMeasure μW := Measure.isProbabilityMeasure_map G6_measurable_sumW.aemeasurable
  have hbdd1 : ∀ r : Fin d → ℝ, |μW.real (Set.Iic r) - gaussOrth b A r| ≤ 1 := by
    intro r
    have h1 : 0 ≤ μW.real (Set.Iic r) := measureReal_nonneg
    have h2 : μW.real (Set.Iic r) ≤ 1 := measureReal_le_one
    have := G6_gaussOrth_mem b A r
    rw [abs_le]; constructor <;> linarith
  set ρ := ⨆ r : Fin d → ℝ, |μW.real (Set.Iic r) - gaussOrth b A r| with hρdef
  have hρ : ∀ r, |μW.real (Set.Iic r) - gaussOrth b A r| ≤ ρ := fun r =>
    le_ciSup (f := fun r : Fin d → ℝ => |μW.real (Set.Iic r) - gaussOrth b A r|)
      ⟨1, by rintro _ ⟨r, rfl⟩; exact hbdd1 r⟩ r
  have hρ0 : 0 ≤ ρ := (abs_nonneg _).trans (hρ 0)
  have hgoal : |(iidLaw n μ).real {X | ∀ j, sumW X j ≤ u j} - gaussOrth b A u| ≤ ρ := by
    rw [hS, measureReal_def, ← Measure.map_apply G6_measurable_sumW measurableSet_Iic,
      ← measureReal_def]
    exact hρ u
  set Dev := ∫ X, (⨆ jk : Fin d × Fin d,
      |(∑ i, X i jk.1 * X i jk.2) / n - ∫ x, x jk.1 * x jk.2 ∂μ|) ∂(iidLaw n μ) with hDevdef
  have hDev0 : 0 ≤ Dev :=
    integral_nonneg fun X => Real.iSup_nonneg fun _ => abs_nonneg _
  have hDevb : Dev ≤ Cb * (Real.sqrt (n * Mbar * (3 * Ld)) + 2 * (β * L) * (3 * Ld)) / n := by
    refine (hdev d n (by omega) (by omega) μ B hB0.le hbdd Mbar hM4).trans ?_
    have hl2 := G6_log2dd d hd'
    have hl0 : 0 ≤ Real.log (2 * ((d : ℝ) * d)) := Real.log_nonneg (by
      have := mul_le_mul hd' hd' (by norm_num) (by linarith); linarith)
    apply div_le_div_of_nonneg_right _ hn0.le
    apply mul_le_mul_of_nonneg_left _ hCb.le
    apply add_le_add
    · apply Real.sqrt_le_sqrt
      exact mul_le_mul_of_nonneg_left hl2 (by positivity)
    · have := mul_le_mul hBL hl2 hl0 (mul_nonneg hβ.le (by linarith))
      linarith
  set M := 16 * Mbar / n / 12 with hMdef
  set a := C2 * Ld * (Δ0 + (1 / 2) * Dev) / (2 * b) with hadef
  set c1 := M * (C4 * Ld ^ 2) * Cn * (κ + η) * Real.sqrt Ld / (2 * b ^ 2) with hc1def
  set c2 := M * (C4 * Ld ^ 2 * (2 * ρ) + Eloc) / (2 * b ^ 2) with hc2def
  have ha0 : 0 ≤ a := by positivity
  have hc10 : 0 ≤ c1 := by positivity
  have hc20 : 0 ≤ c2 := by positivity
  set Γ := a * Λ + 2 * c1 / Real.sqrt t + c2 / t with hΓdef
  have hQ2 : ∀ z : Fin d → ℝ, Q2 z ≤ C2 * Ld := hQ2le d (by omega)
  have hQ4 : ∀ z : Fin d → ℝ, Q4 η z ≤ C4 * Ld ^ 2 := hQ4le d (by omega) η hη0 hηK
  have hloc : ∀ z : Fin d → ℝ, ((∀ j, κ ≤ z j) ∨ (∃ j, z j ≤ -κ)) → Q4 η z ≤ Eloc :=
    fun z hz => hQ4loc d (by omega) η hη0 hηK κ (by linarith) z hz
  have hΓ : ∀ r : Fin d → ℝ, |psiInterp μW b A r t - gaussOrth b A r| ≤ Γ := by
    intro r
    have hftc := G6_ftc_bound (psiInterp μW b A r) (psiDeriv μW b A r) t ht0 (by linarith)
      (psiInterp_continuousOn μW b hb A r t ht0)
      (fun s hs => psiInterp_hasDerivAt μW (G6_muW_int μ B hbdd) b hb A r s (ht0.trans hs.1) hs.2)
      a c1 c2 ha0 hc10 hc20 (fun s hs => by
        have hs0 : 0 < s := ht0.trans hs.1
        have hdb := G6_deriv_bound (by omega) (by omega) μ B hB0.le hbdd hmean Mbar hM.le hM4 b hb A
          Δ0 hΔ0 r s hs0 hs.2 η κ (C2 * Ld) (C4 * Ld ^ 2) Eloc hη0 (by positivity) hE0 hQ2 hQ4 hloc
          (G6_ar_eta B b n t s hB0.le hb hn0 ht0 hs.1.le hs.2) ρ hρ Cn
          (fun W hW => havg d (by omega) b hb A (Real.sqrt (1 - s))
            (Real.sqrt_pos.mpr (by linarith [hs.2])) (Real.sqrt s) r W hW)
        refine hdb.trans ?_
        have hal := G6_alg1 s b (C2 * Ld) Δ0 Dev M (C4 * Ld ^ 2) Cn κ η Ld ρ Eloc hs0 hs.2 hb
          (by positivity) (by positivity) hCn.le (by positivity) (by linarith) hρ0 hE0
        refine hal.trans (le_of_eq ?_)
        simp only [hadef, hc1def, hc2def])
    rw [psiInterp_one μW b hb A r] at hftc
    exact hftc
  have hρb : ρ ≤ 2 * Γ + Cs * Real.sqrt t * Ld / Real.sqrt b := by
    apply ciSup_le
    intro u'
    exact hsmooth d hd μW hμWp b hb A hA t ht0 ht12 Γ hΓ u'
  have hR4 : q ^ 4 ≤ R * m := by
    rw [hRm]; have : 0 ≤ q ^ 3 * Ln := by positivity
    linarith
  have hRn : 1 / (n : ℝ) ≤ R := G6_Rn R n m q hmn hm1 hq1 hR4
  have tA := G6_arA C2 b Cb Mbar β Ld n L q m l Ln Δ0 Dev Λ R hb hC2 hCb hM.le hβ.le hq1 hm1 hLn1
    hqL hmn hlL hLsum hΔ00 hΛ0 hΛn hDev0 hDevb (G6_log_sq_le n (by linarith)) hRm hR1
  have eA : 2 * a * Λ = 2 * (C2 * Ld * (Δ0 + Dev / 2) / (2 * b)) * Λ := by rw [hadef]; ring
  have tB := G6_arB Mbar C4 Cn b K' K Ld n L t κ0 η q m l k R hM.le hC4.le hCn.le hb hK'0 hq1 hm1
    hl1 hk1 hqL hmn hlL hkK htdef hκ00 hκl hη0 hηK' hR4
  have eB : 2 * (2 * c1 / Real.sqrt t) = 2 * (2 * ((16 * Mbar / n / 12) * (C4 * Ld ^ 2) * Cn *
      (κ0 + η + η) * Real.sqrt Ld / (2 * b ^ 2)) / Real.sqrt t) := by
    rw [hc1def, hκdef, hMdef]
  have tC := G6_arCE Mbar C4 Cl b K Ld n L t ρ R hM.le hC4.le hCl.le hb (by linarith) hKbig hLd1
    (by linarith) hn0 htdef hρ0 hRn
  have eC : 2 * (c2 / t) = 2 * ((16 * Mbar / n / 12) * (C4 * Ld ^ 2 * (2 * ρ) + Cl * t) /
      (2 * b ^ 2) / t) := by
    rw [hc2def, hEloc, hMdef]
  have tD := G6_arD K Ld n L Ln t q m l k R hq1 hm1 (by linarith) (by linarith) hLn1 hqL hmn hlL hkK
    hLsum htdef hRm
  have eD : Cs * Real.sqrt t * Ld / Real.sqrt b ≤ Cs / Real.sqrt b * k * R := by
    have : Cs * Real.sqrt t * Ld / Real.sqrt b = Cs / Real.sqrt b * (Real.sqrt t * Ld) := by ring
    rw [this, mul_assoc]
    exact mul_le_mul_of_nonneg_left tD (by positivity)
  have e2Γ : 2 * Γ = 2 * a * Λ + 2 * (2 * c1 / Real.sqrt t) + 2 * (c2 / t) := by rw [hΓdef]; ring
  have hρfin : ρ ≤ 2 * (C2 / b) * (Ld * Ln * Δ0) + 2 * Kc * R := by
    have hc := G6_combine ρ Γ (Cs * Real.sqrt t * Ld / Real.sqrt b) (2 * a * Λ)
      (2 * (2 * c1 / Real.sqrt t)) (2 * (c2 / t)) (C2 / b * (Ld * Ln * Δ0))
      (C2 / (2 * b) * Cb * (Real.sqrt (3 * Mbar) + 102 * β))
      (8 / 3 * (Mbar * C4 * Cn / b ^ 2) * (4 + 2 * K')) (4 * Mbar * Cl / (3 * b ^ 2))
      (Cs / Real.sqrt b * k) R hρb e2Γ (by rw [eA]; exact tA) (by rw [eB]; exact tB)
      (by rw [eC]; exact tC) eD
    rw [hKcdef]
    refine hc.trans (le_of_eq ?_)
    ring
  refine hgoal.trans (hρfin.trans ?_)
  have hX : 0 ≤ Ln * Ld * Δ0 := mul_nonneg (mul_nonneg (by linarith) (by linarith)) hΔ00
  have hC2b : 0 ≤ C2 / b := div_nonneg hC2.le hb.le
  have h1 : 2 * Kc * R ≤ C * R := by
    apply mul_le_mul_of_nonneg_right _ hR0
    linarith only [hCdef, hK1, hC2b]
  have h2 : 2 * (C2 / b) * (Ld * Ln * Δ0) ≤ C * (Ln * Ld * Δ0) := by
    rw [show Ld * Ln * Δ0 = Ln * Ld * Δ0 by ring]
    apply mul_le_mul_of_nonneg_right _ hX
    linarith only [hCdef, hK1, hKc]
  linarith only [h1, h2]
end OPI
namespace OPI
theorem bounded_clt (b β Mbar : ℝ) (hb : 0 < b) (hβ : 0 < β) (hM : 0 < Mbar) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d n : ℕ), 3 ≤ d → 3 ≤ n →
      ∀ (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] (B : ℝ), 0 < B →
      B ^ 2 ≤ β * Real.log (d * n) →
      (∀ᵐ x ∂μ, ∀ j, |x j| ≤ B) → (∀ j, ∫ x, x j ∂μ = 0) → (∀ j, ∫ x, (x j) ^ 4 ∂μ ≤ Mbar) →
      ∀ (A : Matrix (Fin d) (Fin d) ℝ), (∀ j, b + (A * A.transpose) j j ≤ 1) →
      ∀ (Δ0 : ℝ), (∀ j k, |tcov b A j k - ∫ x, x j * x k ∂μ| ≤ Δ0) →
      ∀ u : Fin d → ℝ,
        |(iidLaw n μ).real {X | ∀ j, sumW X j ≤ u j} - gaussOrth b A u| ≤
          C * (((Real.log d) ^ (3 / 2 : ℝ) * Real.log n + (Real.log d) ^ 2) / Real.sqrt n
            + Real.log n * Real.log d * Δ0) := by
  exact G6_bounded_clt b β Mbar hb hβ hM
end OPI
end
section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
namespace OPI
section G7
lemma G7_sq_le (K y : ℝ) (hK : 0 < K) : y ^ 2 ≤ 2 * K ^ 2 * Real.exp (y ^ 2 / (2 * K ^ 2)) := by
  have h := Real.add_one_le_exp (y ^ 2 / (2 * K ^ 2))
  have e : y ^ 2 = 2 * K ^ 2 * (y ^ 2 / (2 * K ^ 2)) := by field_simp
  calc y ^ 2 = 2 * K ^ 2 * (y ^ 2 / (2 * K ^ 2)) := e
    _ ≤ 2 * K ^ 2 * Real.exp (y ^ 2 / (2 * K ^ 2)) := by gcongr; linarith
lemma G7_abs_le (K y : ℝ) (hK : 0 < K) : |y| ≤ K * Real.exp (y ^ 2 / (2 * K ^ 2)) := by
  have h := Real.add_one_le_exp (y ^ 2 / (2 * K ^ 2))
  have h2 : |y| ≤ K * (y ^ 2 / (2 * K ^ 2) + 1) := by
    have e : K * (y ^ 2 / (2 * K ^ 2) + 1) = (y ^ 2 + 2 * K ^ 2) / (2 * K) := by
      field_simp
    rw [e, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (|y| - K), sq_abs y]
  calc |y| ≤ K * (y ^ 2 / (2 * K ^ 2) + 1) := h2
    _ ≤ _ := by gcongr
lemma G7_four_le (K y : ℝ) (hK : 0 < K) : y ^ 4 ≤ 2 * K ^ 4 * Real.exp (y ^ 2 / K ^ 2) := by
  have h0 : 0 ≤ y ^ 2 / K ^ 2 := by positivity
  have h := Real.quadratic_le_exp_of_nonneg h0
  have e : y ^ 4 = K ^ 4 * (y ^ 2 / K ^ 2) ^ 2 := by field_simp
  rw [e]
  have : (y ^ 2 / K ^ 2) ^ 2 ≤ 2 * Real.exp (y ^ 2 / K ^ 2) := by nlinarith
  calc K ^ 4 * (y ^ 2 / K ^ 2) ^ 2 ≤ K ^ 4 * (2 * Real.exp (y ^ 2 / K ^ 2)) := by gcongr
    _ = _ := by ring
lemma G7_exp_sq (K y : ℝ) (hK : 0 < K) :
    Real.exp (y ^ 2 / (2 * K ^ 2)) ^ 2 = Real.exp (y ^ 2 / K ^ 2) := by
  rw [sq, ← Real.exp_add]; congr 1; field_simp; ring
lemma G7_exp_le (K y : ℝ) (hK : 0 < K) :
    Real.exp (y ^ 2 / (2 * K ^ 2)) ≤ Real.exp (y ^ 2 / K ^ 2) := by
  apply Real.exp_le_exp.mpr
  apply div_le_div_of_nonneg_left (sq_nonneg y) (by positivity) (by nlinarith [sq_pos_of_pos hK])
lemma G7_abs_le' (K y : ℝ) (hK : 0 < K) : |y| ≤ K * Real.exp (y ^ 2 / K ^ 2) :=
  (G7_abs_le K y hK).trans (mul_le_mul_of_nonneg_left (G7_exp_le K y hK) hK.le)
lemma G7_sq_le' (K y : ℝ) (hK : 0 < K) : y ^ 2 ≤ 2 * K ^ 2 * Real.exp (y ^ 2 / K ^ 2) :=
  (G7_sq_le K y hK).trans (mul_le_mul_of_nonneg_left (G7_exp_le K y hK) (by positivity))
noncomputable def G7_S {d : ℕ} (K : ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ l, Real.exp (x l ^ 2 / (2 * K ^ 2))
noncomputable def G7_M {d : ℕ} (K : ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ l, Real.exp (x l ^ 2 / K ^ 2)
lemma G7_S_sq {d : ℕ} (K : ℝ) (hK : 0 < K) (x : Fin d → ℝ) : G7_S K x ^ 2 ≤ d * G7_M K x := by
  unfold G7_S G7_M
  have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d)))
    (f := fun l => Real.exp (x l ^ 2 / (2 * K ^ 2)))
  simpa only [Finset.card_univ, Fintype.card_fin, G7_exp_sq K _ hK] using this
lemma G7_le_S {d : ℕ} (K : ℝ) (x : Fin d → ℝ) (j : Fin d) :
    Real.exp (x j ^ 2 / (2 * K ^ 2)) ≤ G7_S K x :=
  Finset.single_le_sum (f := fun l => Real.exp (x l ^ 2 / (2 * K ^ 2)))
    (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ j)
lemma G7_S_nonneg {d : ℕ} (K : ℝ) (x : Fin d → ℝ) : 0 ≤ G7_S K x :=
  Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
lemma G7_M_nonneg {d : ℕ} (K : ℝ) (x : Fin d → ℝ) : 0 ≤ G7_M K x :=
  Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
def G7_bad {d : ℕ} (B : ℝ) : Set (Fin d → ℝ) := {x | ∃ l, B < |x l|}
lemma G7_bad_meas {d : ℕ} (B : ℝ) : MeasurableSet (G7_bad (d := d) B) := by
  have : G7_bad (d := d) B = ⋃ l, {x : Fin d → ℝ | B < |x l|} := by
    ext x; simp [G7_bad]
  rw [this]
  exact MeasurableSet.iUnion fun l => measurableSet_lt measurable_const (measurable_pi_apply l).abs
lemma G7_bad_S {d : ℕ} (K D : ℝ) (hK : 0 < K) (hD : 1 ≤ D) (x : Fin d → ℝ)
    (hx : x ∈ G7_bad (2 * K * Real.sqrt (Real.log D))) : D ^ 2 < G7_S K x := by
  obtain ⟨l, hl⟩ := hx
  have hL : 0 ≤ Real.log D := Real.log_nonneg hD
  have hB0 : 0 ≤ 2 * K * Real.sqrt (Real.log D) := by positivity
  have h1 : (2 * K * Real.sqrt (Real.log D)) ^ 2 < x l ^ 2 := by
    rw [← sq_abs (x l)]; exact pow_lt_pow_left₀ hl hB0 (by norm_num)
  have h2 : (2 * K * Real.sqrt (Real.log D)) ^ 2 = 4 * K ^ 2 * Real.log D := by
    rw [mul_pow, Real.sq_sqrt hL]; ring
  have h3 : 2 * Real.log D < x l ^ 2 / (2 * K ^ 2) := by
    rw [lt_div_iff₀ (by positivity)]; nlinarith
  have h4 : D ^ 2 = Real.exp (2 * Real.log D) := by
    rw [show 2 * Real.log D = Real.log (D ^ 2) by rw [Real.log_pow]; norm_num,
      Real.exp_log (by positivity)]
  rw [h4]
  exact (Real.exp_lt_exp.mpr h3).trans_le (G7_le_S K x l)
lemma G7_pow4 (a c : ℝ) : (a + c) ^ 4 ≤ 8 * a ^ 4 + 8 * c ^ 4 := by
  have h1 : (a + c) ^ 2 ≤ 2 * (a ^ 2 + c ^ 2) := by nlinarith [sq_nonneg (a - c)]
  have h2 : (a ^ 2 + c ^ 2) ^ 2 ≤ 2 * (a ^ 4 + c ^ 4) := by nlinarith [sq_nonneg (a ^ 2 - c ^ 2)]
  calc (a + c) ^ 4 = ((a + c) ^ 2) ^ 2 := by ring
    _ ≤ (2 * (a ^ 2 + c ^ 2)) ^ 2 := by gcongr
    _ ≤ 8 * a ^ 4 + 8 * c ^ 4 := by nlinarith
section G7int
set_option linter.unusedSectionVars false
variable {d : ℕ} (K : ℝ) (hK : 0 < K) (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (hexp : ∀ j, Integrable (fun x : Fin d → ℝ => Real.exp ((x j) ^ 2 / K ^ 2)) μ ∧
        ∫ x, Real.exp ((x j) ^ 2 / K ^ 2) ∂μ ≤ 2)
include hexp
lemma G7_M_int : Integrable (G7_M K) μ ∧ ∫ x, G7_M K x ∂μ ≤ 2 * d := by
  have hi : Integrable (G7_M K) μ := by
    have : G7_M K = fun x : Fin d → ℝ => ∑ l, Real.exp ((x l) ^ 2 / K ^ 2) := rfl
    rw [this]; exact integrable_finsetSum _ fun l _ => (hexp l).1
  refine ⟨hi, ?_⟩
  unfold G7_M
  rw [integral_finsetSum _ fun l _ => (hexp l).1]
  calc ∑ l, ∫ x, Real.exp ((x l) ^ 2 / K ^ 2) ∂μ ≤ ∑ _l : Fin d, (2:ℝ) :=
        Finset.sum_le_sum fun l _ => (hexp l).2
    _ = 2 * d := by simp; ring
include hK
lemma G7_int_coord (j : Fin d) : Integrable (fun x : Fin d → ℝ => x j) μ :=
  ((hexp j).1.const_mul K).mono' (measurable_pi_apply j).aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact G7_abs_le' K (x j) hK)
lemma G7_int_mul (j k : Fin d) : Integrable (fun x : Fin d → ℝ => x j * x k) μ := by
  have hi : Integrable (fun x : Fin d → ℝ =>
      K ^ 2 * (Real.exp ((x j) ^ 2 / K ^ 2) + Real.exp ((x k) ^ 2 / K ^ 2))) μ :=
    ((hexp j).1.add (hexp k).1).const_mul (K ^ 2)
  refine hi.mono' ((measurable_pi_apply j).mul (measurable_pi_apply k)).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have a := G7_sq_le' K (x j) hK
  have b := G7_sq_le' K (x k) hK
  nlinarith [sq_nonneg (|x j| - |x k|), sq_abs (x j), sq_abs (x k)]
lemma G7_int_four (j : Fin d) : Integrable (fun x : Fin d → ℝ => x j ^ 4) μ :=
  ((hexp j).1.const_mul (2 * K ^ 4)).mono' ((measurable_pi_apply j).pow_const 4).aestronglyMeasurable
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact G7_four_le K (x j) hK)
end G7int
lemma G7_int_le {d : ℕ} (K : ℝ) (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (hMi : Integrable (G7_M K) μ) (hM2 : ∫ x, G7_M K x ∂μ ≤ 2 * d)
    (f : (Fin d → ℝ) → ℝ) (c : ℝ) (hc : 0 ≤ c) (hf : ∀ x, |f x| ≤ c * G7_M K x) :
    ∫ x, |f x| ∂μ ≤ c * (2 * d) := by
  calc ∫ x, |f x| ∂μ ≤ ∫ x, c * G7_M K x ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun x => abs_nonneg _) (hMi.const_mul c)
          (ae_of_all _ hf)
    _ = c * ∫ x, G7_M K x ∂μ := integral_const_mul c _
    _ ≤ c * (2 * d) := by gcongr
lemma G7_trunc (K : ℝ) (hK : 0 < K) {d : ℕ} (n : ℕ) (hd : 3 ≤ d) (hn : 3 ≤ n)
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] (hmean : ∀ j, ∫ x, x j ∂μ = 0)
    (hexp : ∀ j, Integrable (fun x : Fin d → ℝ => Real.exp ((x j) ^ 2 / K ^ 2)) μ ∧
        ∫ x, Real.exp ((x j) ^ 2 / K ^ 2) ∂μ ≤ 2) :
    ∃ (g : (Fin d → ℝ) → (Fin d → ℝ)) (c : Fin d → ℝ) (Bd : Set (Fin d → ℝ)),
      Measurable g ∧ MeasurableSet Bd ∧
      (∀ x j, |g x j| ≤ 4 * K * Real.sqrt (Real.log (d * n))) ∧
      (∀ j, ∫ x, g x j ∂μ = 0) ∧
      (∀ j, ∫ x, (g x j) ^ 4 ∂μ ≤ 40 * K ^ 4) ∧
      (∀ j k, |∫ x, x j * x k ∂μ - ∫ x, g x j * g x k ∂μ| ≤ 8 * K ^ 2 / n ^ 2) ∧
      (∀ j, |c j| ≤ 2 * K / n ^ 2) ∧
      (∀ x, x ∉ Bd → ∀ j, g x j = x j + c j) ∧
      μ.real Bd ≤ 2 / n ^ 4 := by
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = (d : ℝ) * n := ⟨_, rfl⟩
  rw [← hDdef]
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hD9 : 9 ≤ D := by rw [hDdef]; nlinarith
  have hDpos : 0 < D := by linarith
  have hL1 : 1 ≤ Real.log D := by
    rw [Real.le_log_iff_exp_le hDpos]
    have := Real.exp_one_lt_d9; linarith
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = 2 * K * Real.sqrt (Real.log D) := ⟨_, rfl⟩
  have hsq1 : 1 ≤ Real.sqrt (Real.log D) := Real.one_le_sqrt.mpr hL1
  have hKB : K ≤ B := by rw [hBdef]; nlinarith
  have hBdm : MeasurableSet (G7_bad (d := d) B) := G7_bad_meas B
  obtain ⟨hMi, hM2⟩ := G7_M_int K μ hexp
  have key : ∀ x ∈ G7_bad (d := d) B, D ^ 2 < G7_S K x := fun x hx =>
    G7_bad_S K D hK (by linarith) x (hBdef ▸ hx)
  have hS_le : ∀ x ∈ G7_bad (d := d) B, G7_S K x ≤ G7_S K x ^ 2 / D ^ 2 := by
    intro x hx; have := key x hx
    rw [le_div_iff₀ (by positivity)]; nlinarith [G7_S_nonneg K x]
  have hSM : ∀ x : Fin d → ℝ, G7_S K x ^ 2 / D ^ 2 ≤ (d / D ^ 2) * G7_M K x := by
    intro x; rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
    exact G7_S_sq K hK x
  have Ij := G7_int_coord K hK μ hexp
  obtain ⟨r, hr⟩ : ∃ r : Fin d → (Fin d → ℝ) → ℝ,
      r = fun j x => (G7_bad (d := d) B).indicator (fun y => y j) x := ⟨_, rfl⟩
  have hIr : ∀ j, Integrable (r j) μ := fun j => by
    subst hr; exact (Ij j).indicator hBdm
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Fin d → ℝ, ρ = fun j => ∫ x, r j x ∂μ := ⟨_, rfl⟩
  have hρj : ∀ j, ∫ x, r j x ∂μ = ρ j := fun j => by rw [hρ]
  have hr_in : ∀ j x, x ∈ G7_bad (d := d) B → r j x = x j := fun j x hx => by
    rw [hr]; exact Set.indicator_of_mem hx _
  have hr_out : ∀ j x, x ∉ G7_bad (d := d) B → r j x = 0 := fun j x hx => by
    rw [hr]; exact Set.indicator_of_notMem hx _
  have hr_bd : ∀ j x, |r j x| ≤ (K * d / D ^ 2) * G7_M K x := by
    intro j x
    by_cases hx : x ∈ G7_bad (d := d) B
    · rw [hr_in j x hx]
      calc |x j| ≤ K * Real.exp (x j ^ 2 / (2 * K ^ 2)) := G7_abs_le K _ hK
        _ ≤ K * G7_S K x := mul_le_mul_of_nonneg_left (G7_le_S K x j) hK.le
        _ ≤ K * (G7_S K x ^ 2 / D ^ 2) := mul_le_mul_of_nonneg_left (hS_le x hx) hK.le
        _ ≤ K * ((d / D ^ 2) * G7_M K x) := mul_le_mul_of_nonneg_left (hSM x) hK.le
        _ = _ := by ring
    · rw [hr_out j x hx, abs_zero]; exact mul_nonneg (by positivity) (G7_M_nonneg K x)
  have hρ_bd : ∀ j, |ρ j| ≤ 2 * K / n ^ 2 := by
    intro j
    rw [← hρj j]
    calc |∫ x, r j x ∂μ| ≤ ∫ x, |r j x| ∂μ := abs_integral_le_integral_abs
      _ ≤ (K * d / D ^ 2) * (2 * d) := G7_int_le K μ hMi hM2 _ _ (by positivity) (hr_bd j)
      _ = 2 * K / n ^ 2 := by rw [hDdef]; field_simp
  have hn2 : (9:ℝ) ≤ (n:ℝ) ^ 2 := by nlinarith
  have hρK : ∀ j, |ρ j| ≤ K := fun j => (hρ_bd j).trans (by
    rw [div_le_iff₀ (by positivity)]; nlinarith)
  have hBd_bd : μ.real (G7_bad (d := d) B) ≤ 2 / n ^ 4 := by
    have h1 : ∀ x, |(G7_bad (d := d) B).indicator (fun _ => (1:ℝ)) x| ≤ (d / D ^ 4) * G7_M K x := by
      intro x
      by_cases hx : x ∈ G7_bad (d := d) B
      · rw [Set.indicator_of_mem hx, abs_one]
        have := key x hx
        have h2 : 1 ≤ G7_S K x ^ 2 / D ^ 4 := by
          rw [le_div_iff₀ (by positivity)]; nlinarith
        calc (1:ℝ) ≤ G7_S K x ^ 2 / D ^ 4 := h2
          _ ≤ _ := by
            rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
            exact G7_S_sq K hK x
      · rw [Set.indicator_of_notMem hx, abs_zero]; exact mul_nonneg (by positivity) (G7_M_nonneg K x)
    have h3 := G7_int_le K μ hMi hM2 _ _ (by positivity) h1
    have h4 : ∫ x, |(G7_bad (d := d) B).indicator (fun _ => (1:ℝ)) x| ∂μ =
        μ.real (G7_bad (d := d) B) := by
      rw [← integral_indicator_one hBdm]; congr 1; ext x
      by_cases hx : x ∈ G7_bad (d := d) B <;> simp [hx]
    rw [h4] at h3
    have h5 : (d / D ^ 4) * (2 * d) = 2 / ((d:ℝ) ^ 2 * n ^ 4) := by rw [hDdef]; field_simp
    rw [h5] at h3
    refine h3.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_)
    have : (1:ℝ) ≤ (d:ℝ) ^ 2 := by nlinarith
    nlinarith [pow_pos (show (0:ℝ) < n by linarith) 4]
  have hq_bd : ∀ j k x, |(G7_bad (d := d) B).indicator (fun y => y j * y k) x| ≤
      (2 * K ^ 2 * d / D ^ 2) * G7_M K x := by
    intro j k x
    by_cases hx : x ∈ G7_bad (d := d) B
    · rw [Set.indicator_of_mem hx]
      have a := (G7_sq_le K (x j) hK).trans
        (mul_le_mul_of_nonneg_left (G7_le_S K x j) (by positivity))
      have b := (G7_sq_le K (x k) hK).trans
        (mul_le_mul_of_nonneg_left (G7_le_S K x k) (by positivity))
      have c1 : |x j * x k| ≤ 2 * K ^ 2 * G7_S K x := by
        rw [abs_mul]; nlinarith [sq_nonneg (|x j| - |x k|), sq_abs (x j), sq_abs (x k)]
      calc |x j * x k| ≤ 2 * K ^ 2 * G7_S K x := c1
        _ ≤ 2 * K ^ 2 * (G7_S K x ^ 2 / D ^ 2) :=
          mul_le_mul_of_nonneg_left (hS_le x hx) (by positivity)
        _ ≤ 2 * K ^ 2 * ((d / D ^ 2) * G7_M K x) :=
          mul_le_mul_of_nonneg_left (hSM x) (by positivity)
        _ = _ := by ring
    · rw [Set.indicator_of_notMem hx, abs_zero]; exact mul_nonneg (by positivity) (G7_M_nonneg K x)
  refine ⟨fun x j => x j - r j x + ρ j, ρ, G7_bad (d := d) B, ?_, hBdm, ?_, ?_, ?_, ?_, hρ_bd,
    ?_, hBd_bd⟩
  · 
    refine measurable_pi_lambda _ fun j => ?_
    have : Measurable (r j) := by subst hr; exact (measurable_pi_apply j).indicator hBdm
    exact ((measurable_pi_apply j).sub this).add_const _
  · 
    intro x j
    have hB4 : B + K ≤ 4 * K * Real.sqrt (Real.log D) := by rw [hBdef]; nlinarith
    by_cases hx : x ∈ G7_bad (d := d) B
    · simp only [hr_in j x hx, sub_self, zero_add]; linarith [hρK j]
    · have hxj : |x j| ≤ B := by
        by_contra h; exact hx ⟨j, lt_of_not_ge h⟩
      simp only [hr_out j x hx, sub_zero]
      calc |x j + ρ j| ≤ |x j| + |ρ j| := abs_add_le _ _
        _ ≤ B + K := add_le_add hxj (hρK j)
        _ ≤ _ := hB4
  · 
    intro j
    have I1 : Integrable (fun x : Fin d → ℝ => x j - r j x) μ := (Ij j).sub (hIr j)
    rw [integral_add I1 (integrable_const _), integral_sub (Ij j) (hIr j), hmean j, hρj j,
      integral_const]
    simp
  · 
    intro j
    have hpt : ∀ x : Fin d → ℝ, (x j - r j x + ρ j) ^ 4 ≤ 8 * x j ^ 4 + 8 * K ^ 4 := by
      intro x
      have h1 : (x j - r j x) ^ 4 ≤ x j ^ 4 := by
        by_cases hx : x ∈ G7_bad (d := d) B
        · rw [hr_in j x hx, sub_self, zero_pow (by norm_num)]; positivity
        · rw [hr_out j x hx, sub_zero]
      have h2 : ρ j ^ 4 ≤ K ^ 4 := by
        calc ρ j ^ 4 = |ρ j| ^ 4 := by rw [pow_abs, abs_of_nonneg (by positivity)]
          _ ≤ K ^ 4 := pow_le_pow_left₀ (abs_nonneg _) (hρK j) 4
      linarith [G7_pow4 (x j - r j x) (ρ j)]
    have I4 := G7_int_four K hK μ hexp j
    have Irhs : Integrable (fun x : Fin d → ℝ => 8 * x j ^ 4 + 8 * K ^ 4) μ :=
      (I4.const_mul 8).add (integrable_const _)
    calc ∫ x, (x j - r j x + ρ j) ^ 4 ∂μ ≤ ∫ x, (8 * x j ^ 4 + 8 * K ^ 4) ∂μ :=
          integral_mono_of_nonneg (ae_of_all _ fun x => by positivity) Irhs (ae_of_all _ hpt)
      _ = 8 * ∫ x, x j ^ 4 ∂μ + 8 * K ^ 4 := by
          rw [integral_add (I4.const_mul 8) (integrable_const _), integral_const_mul,
            integral_const]; simp
      _ ≤ 8 * (2 * K ^ 4 * 2) + 8 * K ^ 4 := by
          gcongr
          calc ∫ x, x j ^ 4 ∂μ ≤ ∫ x, 2 * K ^ 4 * Real.exp ((x j) ^ 2 / K ^ 2) ∂μ :=
                integral_mono I4 ((hexp j).1.const_mul _) fun x => G7_four_le K (x j) hK
            _ = 2 * K ^ 4 * ∫ x, Real.exp ((x j) ^ 2 / K ^ 2) ∂μ := integral_const_mul _ _
            _ ≤ 2 * K ^ 4 * 2 := by gcongr; exact (hexp j).2
      _ = 40 * K ^ 4 := by ring
  · 
    intro j k
    have Ixx := G7_int_mul K hK μ hexp j k
    have Iq : Integrable (fun x => (G7_bad (d := d) B).indicator (fun y => y j * y k) x) μ :=
      Ixx.indicator hBdm
    have Ijr : Integrable (fun x : Fin d → ℝ => x j - r j x) μ := (Ij j).sub (hIr j)
    have Ikr : Integrable (fun x : Fin d → ℝ => x k - r k x) μ := (Ij k).sub (hIr k)
    have hid : ∀ x : Fin d → ℝ, (x j - r j x + ρ j) * (x k - r k x + ρ k) =
        x j * x k - (G7_bad (d := d) B).indicator (fun y => y j * y k) x
          + ρ k * (x j - r j x) + ρ j * (x k - r k x) + ρ j * ρ k := by
      intro x
      by_cases hx : x ∈ G7_bad (d := d) B
      · rw [hr_in j x hx, hr_in k x hx, Set.indicator_of_mem hx]; ring
      · rw [hr_out j x hx, hr_out k x hx, Set.indicator_of_notMem hx]; ring
    have I1 : Integrable (fun x : Fin d → ℝ =>
        x j * x k - (G7_bad (d := d) B).indicator (fun y => y j * y k) x) μ := Ixx.sub Iq
    have I2 : Integrable (fun x : Fin d → ℝ => ρ k * (x j - r j x)) μ := Ijr.const_mul _
    have I3 : Integrable (fun x : Fin d → ℝ => ρ j * (x k - r k x)) μ := Ikr.const_mul _
    have I12 : Integrable (fun x : Fin d → ℝ =>
        x j * x k - (G7_bad (d := d) B).indicator (fun y => y j * y k) x
          + ρ k * (x j - r j x)) μ := I1.add I2
    have I123 : Integrable (fun x : Fin d → ℝ =>
        x j * x k - (G7_bad (d := d) B).indicator (fun y => y j * y k) x
          + ρ k * (x j - r j x) + ρ j * (x k - r k x)) μ := I12.add I3
    have e1 : ∫ x, (x j - r j x + ρ j) * (x k - r k x + ρ k) ∂μ =
        ∫ x, x j * x k ∂μ - ∫ x, (G7_bad (d := d) B).indicator (fun y => y j * y k) x ∂μ
          - ρ j * ρ k := by
      rw [integral_congr_ae (ae_of_all _ hid), integral_add I123 (integrable_const _),
        integral_add I12 I3, integral_add I1 I2, integral_sub Ixx Iq, integral_const_mul,
        integral_const_mul, integral_sub (Ij j) (hIr j), integral_sub (Ij k) (hIr k), hmean j,
        hmean k, hρj j, hρj k, integral_const]
      simp; ring
    rw [e1]
    have hqi : |∫ x, (G7_bad (d := d) B).indicator (fun y => y j * y k) x ∂μ| ≤ 4 * K ^ 2 / n ^ 2 := by
      calc _ ≤ ∫ x, |(G7_bad (d := d) B).indicator (fun y => y j * y k) x| ∂μ :=
            abs_integral_le_integral_abs
        _ ≤ (2 * K ^ 2 * d / D ^ 2) * (2 * d) :=
            G7_int_le K μ hMi hM2 _ _ (by positivity) (hq_bd j k)
        _ = 4 * K ^ 2 / n ^ 2 := by rw [hDdef]; field_simp; ring
    have hjk : |ρ j * ρ k| ≤ 4 * K ^ 2 / n ^ 2 := by
      rw [abs_mul]
      calc |ρ j| * |ρ k| ≤ (2 * K / n ^ 2) * (2 * K / n ^ 2) :=
            mul_le_mul (hρ_bd j) (hρ_bd k) (abs_nonneg _) (by positivity)
        _ ≤ 4 * K ^ 2 / n ^ 2 := by
            rw [show (2 * K / n ^ 2) * (2 * K / n ^ 2) = (4 * K ^ 2 / n ^ 2) / n ^ 2 by ring]
            exact div_le_self (by positivity) (by linarith)
    have : ∫ x, x j * x k ∂μ - (∫ x, x j * x k ∂μ -
        ∫ x, (G7_bad (d := d) B).indicator (fun y => y j * y k) x ∂μ - ρ j * ρ k) =
        ∫ x, (G7_bad (d := d) B).indicator (fun y => y j * y k) x ∂μ + ρ j * ρ k := by ring
    rw [this]
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ 4 * K ^ 2 / n ^ 2 + 4 * K ^ 2 / n ^ 2 := add_le_add hqi hjk
      _ = 8 * K ^ 2 / n ^ 2 := by ring
  · intro x hx j
    simp only [hr_out j x hx, sub_zero]
lemma G7_sumW_shift {d n : ℕ} (hn : 1 ≤ n) (g : (Fin d → ℝ) → (Fin d → ℝ)) (c : Fin d → ℝ)
    (Bd : Set (Fin d → ℝ)) (hgc : ∀ x, x ∉ Bd → ∀ j, g x j = x j + c j)
    (X : Fin n → Fin d → ℝ) (hX : ∀ i, X i ∉ Bd) (j : Fin d) :
    sumW (fun i => g (X i)) j = sumW X j + Real.sqrt n * c j := by
  unfold sumW
  simp only [hgc _ (hX _)]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    add_div]
  congr 1
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have h := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) n)
  rw [div_eq_iff hs.ne']
  linear_combination (-c j) * h
lemma G7_couple {d n : ℕ} (hn : 1 ≤ n) (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (g : (Fin d → ℝ) → (Fin d → ℝ)) (hg : Measurable g) (c : Fin d → ℝ) (Bd : Set (Fin d → ℝ))
    (hBd : MeasurableSet Bd) (hgc : ∀ x, x ∉ Bd → ∀ j, g x j = x j + c j) (w : ℝ)
    (hw : ∀ j, |Real.sqrt n * c j| ≤ w) (u : Fin d → ℝ) :
    (iidLaw n μ).real {X | ∀ j, sumW X j ≤ u j} ≤
        (iidLaw n (μ.map g)).real {Y | ∀ j, sumW Y j ≤ u j + w} + n * μ.real Bd ∧
    (iidLaw n (μ.map g)).real {Y | ∀ j, sumW Y j ≤ u j - w} ≤
        (iidLaw n μ).real {X | ∀ j, sumW X j ≤ u j} + n * μ.real Bd := by
  have : IsProbabilityMeasure (μ.map g) := Measure.isProbabilityMeasure_map hg.aemeasurable
  have : IsProbabilityMeasure (iidLaw n μ) := by unfold iidLaw; infer_instance
  have hΦ : Measurable (fun (X : Fin n → Fin d → ℝ) (i : Fin n) => g (X i)) :=
    measurable_pi_lambda _ fun i => hg.comp (measurable_pi_apply i)
  have hmap : iidLaw n (μ.map g) = (iidLaw n μ).map (fun X i => g (X i)) := by
    unfold iidLaw; exact (Measure.pi_map_pi (fun _ => hg.aemeasurable)).symm
  have hmeasE : ∀ v : Fin d → ℝ,
      MeasurableSet {Y : Fin n → Fin d → ℝ | ∀ j, sumW Y j ≤ v j} := by
    intro v
    have : {Y : Fin n → Fin d → ℝ | ∀ j, sumW Y j ≤ v j} = ⋂ j, {Y | sumW Y j ≤ v j} := by
      ext; simp
    rw [this]
    refine MeasurableSet.iInter fun j => measurableSet_le ?_ measurable_const
    unfold sumW
    exact (Finset.measurable_sum _ fun i _ =>
      (measurable_pi_apply j).comp (measurable_pi_apply i)).div_const _
  have hN : (iidLaw n μ).real {X : Fin n → Fin d → ℝ | ∃ i, X i ∈ Bd} ≤ n * μ.real Bd := by
    have : {X : Fin n → Fin d → ℝ | ∃ i, X i ∈ Bd} = ⋃ i, Function.eval i ⁻¹' Bd := by
      ext; simp
    rw [this]
    refine (measureReal_iUnion_fintype_le _).trans (le_of_eq ?_)
    have hi : ∀ i : Fin n, (iidLaw n μ).real (Function.eval i ⁻¹' Bd) = μ.real Bd := by
      intro i
      have hp := measurePreserving_eval (μ := fun _ : Fin n => μ) i
      rw [← map_measureReal_apply hp.measurable hBd]
      unfold iidLaw
      rw [hp.map_eq]
    simp [hi]
  constructor
  · rw [hmap, map_measureReal_apply hΦ (hmeasE _)]
    calc (iidLaw n μ).real {X | ∀ j, sumW X j ≤ u j}
        ≤ (iidLaw n μ).real ((fun (X : Fin n → Fin d → ℝ) i => g (X i)) ⁻¹'
            {Y | ∀ j, sumW Y j ≤ u j + w} ∪ {X | ∃ i, X i ∈ Bd}) := by
          refine measureReal_mono ?_ (measure_ne_top _ _)
          intro X hX
          by_cases hb : ∃ i, X i ∈ Bd
          · exact Or.inr hb
          · left
            push Not at hb
            simp only [Set.mem_preimage, Set.mem_ofPred_eq]
            intro j
            rw [G7_sumW_shift hn g c Bd hgc X hb j]
            have h1 := hX j
            have h2 := (le_abs_self _).trans (hw j)
            linarith
      _ ≤ _ := measureReal_union_le _ _
      _ ≤ _ := by gcongr
  · rw [hmap, map_measureReal_apply hΦ (hmeasE _)]
    calc (iidLaw n μ).real ((fun (X : Fin n → Fin d → ℝ) i => g (X i)) ⁻¹'
            {Y | ∀ j, sumW Y j ≤ u j - w})
        ≤ (iidLaw n μ).real ({X | ∀ j, sumW X j ≤ u j} ∪ {X | ∃ i, X i ∈ Bd}) := by
          refine measureReal_mono ?_ (measure_ne_top _ _)
          intro X hX
          by_cases hb : ∃ i, X i ∈ Bd
          · exact Or.inr hb
          · left
            push Not at hb
            simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hX ⊢
            intro j
            have h1 := hX j
            rw [G7_sumW_shift hn g c Bd hgc X hb j] at h1
            have h2 := (neg_le_neg (hw j)).trans (neg_abs_le _)
            linarith
      _ ≤ _ := measureReal_union_le _ _
      _ ≤ _ := by gcongr
lemma G7_num (K b C1 C2 : ℝ) (hK : 0 < K) (hb : 0 < b) (hC1 : 0 < C1) (hC2 : 0 < C2)
    (d n : ℕ) (hd : 3 ≤ d) (hn : 3 ≤ n) (E : ℝ) (hE : E ≤ n * (2 / n ^ 4)) :
    C1 * (((Real.log d) ^ (3 / 2 : ℝ) * Real.log n + (Real.log d) ^ 2) / Real.sqrt n
        + Real.log n * Real.log d * (8 * K ^ 2 / n ^ 2))
      + C2 * ((2 * K / Real.sqrt n) / Real.sqrt b) * Real.sqrt (Real.log d) + E ≤
      (C1 + 8 * K ^ 2 * C1 + 2 * K * C2 / Real.sqrt b + 2) *
        (((Real.log d) ^ (3 / 2 : ℝ) * Real.log n + (Real.log d) ^ 2) / Real.sqrt n) := by
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = Real.log d := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt n := ⟨_, rfl⟩
  rw [← hℓ, ← hs]
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓ, Real.le_log_iff_exp_le (by linarith)]; have := Real.exp_one_lt_d9; linarith
  have hss : s * s = n := by rw [hs]; exact Real.mul_self_sqrt (by linarith)
  have hs1 : 1 ≤ s := by rw [hs, Real.one_le_sqrt]; linarith
  have hsn : s ≤ n := by nlinarith
  have hln0 : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have hlnn : Real.log n ≤ n := Real.log_le_self (by linarith)
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  obtain ⟨rate, hrate⟩ : ∃ rate, rate = (ℓ ^ (3 / 2 : ℝ) * Real.log n + ℓ ^ 2) / s := ⟨_, rfl⟩
  rw [← hrate]
  have hQ : ℓ ^ 2 / s ≤ rate := by
    rw [hrate]; apply div_le_div_of_nonneg_right _ (by linarith)
    have : 0 ≤ ℓ ^ (3 / 2 : ℝ) * Real.log n := mul_nonneg (by positivity) hln0
    linarith
  have hQ0 : 0 ≤ ℓ ^ 2 / s := by positivity
  have i1 : Real.log n * ℓ * (8 * K ^ 2 / n ^ 2) ≤ 8 * K ^ 2 * (ℓ ^ 2 / s) := by
    have : Real.log n * ℓ / n ^ 2 ≤ ℓ ^ 2 / s := by
      rw [div_le_div_iff₀ (by positivity) (by linarith)]
      calc Real.log n * ℓ * s ≤ n * ℓ * s := by gcongr
        _ ≤ n * ℓ ^ 2 * n := by gcongr; nlinarith
        _ = ℓ ^ 2 * n ^ 2 := by ring
    calc Real.log n * ℓ * (8 * K ^ 2 / n ^ 2) = 8 * K ^ 2 * (Real.log n * ℓ / n ^ 2) := by ring
      _ ≤ _ := by gcongr
  have i2 : C2 * ((2 * K / s) / Real.sqrt b) * Real.sqrt ℓ ≤ C2 * (2 * K / Real.sqrt b) * (ℓ ^ 2 / s) := by
    have hsq : Real.sqrt ℓ ≤ ℓ ^ 2 := by
      calc Real.sqrt ℓ ≤ Real.sqrt (ℓ ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = ℓ := Real.sqrt_sq (by linarith)
        _ ≤ ℓ ^ 2 := by nlinarith
    calc C2 * ((2 * K / s) / Real.sqrt b) * Real.sqrt ℓ
        = C2 * (2 * K / Real.sqrt b) * (Real.sqrt ℓ / s) := by ring
      _ ≤ _ := by gcongr
  have i3 : E ≤ 2 * (ℓ ^ 2 / s) := by
    refine hE.trans ?_
    have e : (n:ℝ) * (2 / n ^ 4) = 2 / n ^ 3 := by field_simp
    rw [e, show 2 * (ℓ ^ 2 / s) = 2 * ℓ ^ 2 / s by ring,
      div_le_div_iff₀ (by positivity) (by linarith)]
    have : s ≤ (n:ℝ) ^ 3 := by nlinarith
    have hl2 : 1 ≤ ℓ ^ 2 := by nlinarith
    have hn3 : 0 < (n:ℝ) ^ 3 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hl2 hn3.le]
  calc C1 * (rate + Real.log n * ℓ * (8 * K ^ 2 / n ^ 2))
        + C2 * ((2 * K / s) / Real.sqrt b) * Real.sqrt ℓ + E
      ≤ C1 * (rate + 8 * K ^ 2 * (ℓ ^ 2 / s)) + C2 * (2 * K / Real.sqrt b) * (ℓ ^ 2 / s)
          + 2 * (ℓ ^ 2 / s) := by gcongr
    _ ≤ C1 * (rate + 8 * K ^ 2 * rate) + C2 * (2 * K / Real.sqrt b) * rate + 2 * rate := by
          gcongr
    _ = _ := by ring
end G7
theorem orthant_clt (K b : ℝ) (hK : 0 < K) (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d n : ℕ), 3 ≤ d → 3 ≤ n →
      ∀ (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ], (∀ j, ∫ x, x j ∂μ = 0) →
      (∀ j, Integrable (fun x : Fin d → ℝ => Real.exp ((x j) ^ 2 / K ^ 2)) μ ∧
        ∫ x, Real.exp ((x j) ^ 2 / K ^ 2) ∂μ ≤ 2) →
      ∀ (A : Matrix (Fin d) (Fin d) ℝ), (∀ j, b + (A * A.transpose) j j ≤ 1) →
      (∀ j k, ∫ x, x j * x k ∂μ = tcov b A j k) →
      ∀ u : Fin d → ℝ,
        |(iidLaw n μ).real {X | ∀ j, sumW X j ≤ u j} - gaussOrth b A u| ≤
          C * (((Real.log d) ^ (3 / 2 : ℝ) * Real.log n + (Real.log d) ^ 2) / Real.sqrt n) := by
  obtain ⟨C1, hC1, H1⟩ := bounded_clt b (16 * K ^ 2) (40 * K ^ 4) hb (by positivity) (by positivity)
  obtain ⟨C2, hC2, H2⟩ := gaussOrth_strip
  refine ⟨C1 + 8 * K ^ 2 * C1 + 2 * K * C2 / Real.sqrt b + 2, by positivity, ?_⟩
  intro d n hd hn μ _ hmean hexp A hdiag hcov u
  obtain ⟨g, c, Bd, hg, hBd, hgb, hgm, hg4, hgcov, hc, hgc, hBdμ⟩ :=
    G7_trunc K hK n hd hn μ hmean hexp
  have : IsProbabilityMeasure (μ.map g) := Measure.isProbabilityMeasure_map hg.aemeasurable
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = 2 * K / Real.sqrt n := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := by rw [hw]; positivity
  have hss : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (by linarith)
  have hcw : ∀ j, |Real.sqrt n * c j| ≤ w := by
    intro j; rw [abs_mul, abs_of_pos hsn, hw, le_div_iff₀ hsn]
    have e : Real.sqrt n * (2 * K / n ^ 2) * Real.sqrt n = 2 * K / n := by
      rw [show Real.sqrt n * (2 * K / n ^ 2) * Real.sqrt n
        = (Real.sqrt n * Real.sqrt n) * (2 * K / n ^ 2) by ring, hss]
      field_simp
    calc Real.sqrt n * |c j| * Real.sqrt n ≤ Real.sqrt n * (2 * K / n ^ 2) * Real.sqrt n := by
          gcongr; exact hc j
      _ = 2 * K / n := e
      _ ≤ 2 * K := div_le_self (by positivity) (by linarith)
  have hlog : 0 < Real.log ((d:ℝ) * n) := Real.log_pos (by nlinarith)
  have hB0 : 0 < 4 * K * Real.sqrt (Real.log ((d:ℝ) * n)) := by
    have := Real.sqrt_pos.mpr hlog; positivity
  have hB2 : (4 * K * Real.sqrt (Real.log ((d:ℝ) * n))) ^ 2 ≤ 16 * K ^ 2 * Real.log ((d:ℝ) * n) :=
    le_of_eq (by rw [mul_pow, Real.sq_sqrt hlog.le]; ring)
  have hbdd : ∀ᵐ x ∂(μ.map g), ∀ j, |x j| ≤ 4 * K * Real.sqrt (Real.log ((d:ℝ) * n)) := by
    have hm : MeasurableSet {x : Fin d → ℝ | ∀ j, |x j| ≤ 4 * K * Real.sqrt (Real.log ((d:ℝ) * n))} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun j => measurableSet_le (measurable_pi_apply j).abs measurable_const
    exact (ae_map_iff hg.aemeasurable hm).mpr (ae_of_all _ fun x => hgb x)
  have hmean' : ∀ j, ∫ x, x j ∂(μ.map g) = 0 := fun j => by
    rw [integral_map hg.aemeasurable (measurable_pi_apply j).aestronglyMeasurable]; exact hgm j
  have h4 : ∀ j, ∫ x, (x j) ^ 4 ∂(μ.map g) ≤ 40 * K ^ 4 := fun j => by
    rw [integral_map hg.aemeasurable ((measurable_pi_apply j).pow_const 4).aestronglyMeasurable]
    exact hg4 j
  have hΔ : ∀ j k, |tcov b A j k - ∫ x, x j * x k ∂(μ.map g)| ≤ 8 * K ^ 2 / n ^ 2 := fun j k => by
    have hm : AEStronglyMeasurable (fun x : Fin d → ℝ => x j * x k) (μ.map g) :=
      ((measurable_pi_apply j).mul (measurable_pi_apply k)).aestronglyMeasurable
    rw [integral_map hg.aemeasurable hm, ← hcov j k]
    exact hgcov j k
  have H := H1 d n hd hn (μ.map g) (4 * K * Real.sqrt (Real.log ((d:ℝ) * n))) hB0 hB2 hbdd
    hmean' h4 A hdiag (8 * K ^ 2 / n ^ 2) hΔ
  have Hp := H (fun j => u j + w)
  have Hm := H (fun j => u j - w)
  obtain ⟨c1, c2⟩ := G7_couple (by omega) μ g hg c Bd hBd hgc w hcw u
  have hstrip := H2 d (by omega) b hb A u w hw0
  have mono1 : gaussOrth b A (fun j => u j - w) ≤ gaussOrth b A u :=
    gaussOrth_mono b A _ _ (fun j => by linarith)
  have mono2 : gaussOrth b A u ≤ gaussOrth b A (fun j => u j + w) :=
    gaussOrth_mono b A _ _ (fun j => by linarith)
  have hE : (n:ℝ) * μ.real Bd ≤ n * (2 / n ^ 4) := by gcongr
  have fin := G7_num K b C1 C2 hK hb hC1 hC2 d n hd hn _ hE
  rw [← hw] at fin
  rw [abs_le] at Hp Hm ⊢
  constructor <;> nlinarith [Hp.1, Hp.2, Hm.1, Hm.2]
end OPI
end
section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped Topology
namespace OPI
instance G8_stdG_isProb (k : ℕ) : IsProbabilityMeasure (stdG k) := by
  unfold stdG; infer_instance
def G8_col {m r : ℕ} (Y : Fin m × Fin r → ℝ) : Fin r → Fin m → ℝ := fun i j => Y (j, i)
lemma G8_col_law (m r : ℕ) :
    (ABPOnline.gaussMat m r).map G8_col = Measure.pi (fun _ : Fin r => stdG m) := by
  have h1 := measurePreserving_piCongrLeft (fun _ : Fin r × Fin m => gaussianReal 0 1)
    (Equiv.prodComm (Fin m) (Fin r))
  have h2 := Measure.infinitePi_map_curry (ι := Fin r) (κ := Fin m) (X := ℝ) (fun _ _ => gaussianReal 0 1)
  simp only [Measure.infinitePi_eq_pi] at h2
  have hcomp : (G8_col : (Fin m × Fin r → ℝ) → _) =
      MeasurableEquiv.curry (Fin r) (Fin m) ℝ ∘
        MeasurableEquiv.piCongrLeft (fun _ => ℝ) (Equiv.prodComm (Fin m) (Fin r)) := by
    funext Y; funext i j
    simp only [Function.comp_apply, MeasurableEquiv.coe_curry, Function.curry_apply]
    exact (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) (Equiv.prodComm (Fin m) (Fin r)) Y (j, i)).symm
  rw [hcomp, ← Measure.map_map (MeasurableEquiv.measurable _) (MeasurableEquiv.measurable _)]
  unfold ABPOnline.gaussMat
  rw [h1.map_eq, h2]
  rfl
lemma G8_law {m r : ℕ} (T : (Fin m → ℝ) → (Fin m → ℝ)) (hT : Measurable T) :
    (ABPOnline.gaussMat m r).map (fun Y i => T (G8_col Y i)) = iidLaw r ((stdG m).map T) := by
  have hc : Measurable (G8_col : (Fin m × Fin r → ℝ) → _) := by
    unfold G8_col; fun_prop
  rw [show (fun Y i => T (G8_col Y i)) = (fun x : Fin r → Fin m → ℝ => fun i => T (x i)) ∘ G8_col
    from rfl, ← Measure.map_map (by fun_prop) hc, G8_col_law]
  have : IsProbabilityMeasure ((stdG m).map T) := Measure.isProbabilityMeasure_map hT.aemeasurable
  rw [Measure.pi_map_pi (fun _ => hT.aemeasurable)]
  rfl
lemma G8_pdf (x : ℝ) : gaussianPDFReal 0 1 x = (√(2*π))⁻¹ * exp (-(1/2) * x^2) := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  congr 2; ring
lemma G8_Ioi : ∫ x in Ioi (0:ℝ), x * exp (-(1/2) * x^2) = 1 := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (m := 0)
    (f := fun x : ℝ => -exp (-(1/2) * x^2)) (f' := fun x => x * exp (-(1/2) * x^2))
    (fun x _ => by
      have := ((hasDerivAt_pow 2 x).const_mul (-(1/2:ℝ))).exp.neg
      exact this.congr_deriv (by push_cast; ring))
    (integrable_mul_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)).integrableOn
    (by
      have : Tendsto (fun x : ℝ => -(1/2) * x^2) atTop atBot :=
        (tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (by norm_num)
      simpa using (tendsto_exp_atBot.comp this).neg)
  rw [h]; simp
lemma G8_absG : ∫ x, |x| ∂(gaussianReal 0 1) = √(2/π) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have : (fun x : ℝ => gaussianPDFReal 0 1 x • |x|) =
      fun x => (fun t : ℝ => (√(2*π))⁻¹ * (t * exp (-(1/2) * t^2))) |x| := by
    funext x; simp only [smul_eq_mul, G8_pdf, sq_abs]; ring
  rw [this, integral_comp_abs (f := fun t : ℝ => (√(2*π))⁻¹ * (t * exp (-(1/2) * t^2))),
    integral_const_mul, G8_Ioi]
  rw [mul_one, show (2:ℝ) / π = 2 * 2 / (2 * π) by field_simp, sqrt_div' _ (by positivity),
    show (2:ℝ) * 2 = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  field_simp
lemma G8_expG : Integrable (fun x : ℝ => exp (x^2/8)) (gaussianReal 0 1) ∧
    ∫ x, exp (x^2/8) ∂(gaussianReal 0 1) ≤ 4/3 := by
  have hfun : ∀ x : ℝ, gaussianPDFReal 0 1 x * exp (x^2/8) = (√(2*π))⁻¹ * exp (-(3/8) * x^2) := by
    intro x; rw [G8_pdf, mul_assoc, ← exp_add]; congr 2; ring
  constructor
  · rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
      integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
        (ae_of_all _ fun _ => gaussianPDF_lt_top)]
    have : (fun x : ℝ => (gaussianPDF 0 1 x).toReal • exp (x^2/8)) =
        fun x => (√(2*π))⁻¹ * exp (-(3/8) * x^2) := by
      funext x
      rw [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), smul_eq_mul, hfun]
    rw [this]; exact (integrable_exp_neg_mul_sq (by norm_num)).const_mul _
  · rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp_rw [smul_eq_mul, hfun]
    rw [integral_const_mul, integral_gaussian]
    rw [← sqrt_inv, ← sqrt_mul (by positivity)]
    have : (2 * π)⁻¹ * (π / (3/8)) = 4/3 := by field_simp; ring
    rw [this]
    have h1 : (1:ℝ) ≤ 4/3 := by norm_num
    calc √(4/3:ℝ) ≤ √((4/3) * (4/3)) := sqrt_le_sqrt (by norm_num)
      _ = 4/3 := sqrt_mul_self (by norm_num)
lemma G8_sqG : ∫ x, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable] at h
  simpa [integral_id_gaussianReal] using h
lemma G8_cov {m : ℕ} (j k : Fin m) :
    ∫ y, y j * y k ∂(stdG m) = if j = k then 1 else 0 := by
  unfold stdG
  split_ifs with h
  · subst h
    simp_rw [← sq]
    have := integral_comp_eval (μ := fun _ : Fin m => gaussianReal 0 1) (i := j)
      (f := fun x : ℝ => x ^ 2) (by fun_prop)
    exact this.trans G8_sqG
  · have hind := (iIndepFun_pi (μ := fun _ : Fin m => gaussianReal 0 1)
      (X := fun _ => (id : ℝ → ℝ)) (fun _ => aemeasurable_id)).indepFun h
    have hind' : IndepFun (fun ω : Fin m → ℝ => ω j) (fun ω => ω k)
        (Measure.pi fun _ : Fin m => gaussianReal 0 1) := hind
    have := hind'.integral_mul_eq_mul_integral (measurable_pi_apply j).aestronglyMeasurable
      (measurable_pi_apply k).aestronglyMeasurable
    rw [show (fun y : Fin m → ℝ => y j * y k) = (fun y => y j) * (fun y => y k) from rfl, this]
    rw [integral_eval, integral_id_gaussianReal]; simp
lemma G8_absLin {m : ℕ} (c : Fin m → ℝ) :
    ∫ y, |∑ j, c j * y j| ∂(stdG m) = √(∑ j, c j ^ 2) * √(2/π) := by
  set E := EuclideanSpace ℝ (Fin m)
  let L : StrongDual ℝ E := innerSL ℝ (WithLp.toLp 2 c)
  have hfun : (fun y : Fin m → ℝ => |∑ j, c j * y j|) = (fun x : ℝ => |x|) ∘ L ∘ (WithLp.toLp 2) := by
    funext y; simp only [Function.comp_apply, L, innerSL_apply_apply]
    rw [EuclideanSpace.inner_toLp_toLp]; simp [dotProduct, mul_comm]
  have hmap : (stdG m).map (WithLp.toLp 2) = stdGaussian E := by
    unfold stdG; exact map_pi_eq_stdGaussian
  rw [hfun, show ∫ y, ((fun x : ℝ => |x|) ∘ L ∘ (WithLp.toLp 2)) y ∂(stdG m) =
      ∫ e, |L e| ∂((stdG m).map (WithLp.toLp 2)) from
      (integral_map (μ := stdG m) (φ := WithLp.toLp 2) (f := fun e : E => |L e|)
        (PiLp.continuous_toLp 2 _).measurable.aemeasurable
        (by fun_prop)).symm, hmap]
  rw [show ∫ e, |L e| ∂(stdGaussian E) = ∫ x, |x| ∂((stdGaussian E).map L) from
      (integral_map (μ := stdGaussian E) (φ := L) (f := fun x : ℝ => |x|)
        L.continuous.measurable.aemeasurable (by fun_prop)).symm]
  have hG := IsGaussian.eq_gaussianReal _ (inferInstance : IsGaussian ((stdGaussian E).map L))
  have hmean : ((stdGaussian E).map L)[id] = 0 := by
    rw [integral_map (by fun_prop) (by fun_prop)]
    simpa using integral_strongDual_stdGaussian (E := E) L
  have hvar : Var[id; (stdGaussian E).map L] = ‖WithLp.toLp 2 c‖ ^ 2 := by
    rw [variance_map (by fun_prop) (by fun_prop)]
    rw [show (id ∘ ⇑L) = ⇑L from rfl, variance_dual_stdGaussian, innerSL_apply_norm]
  have hnorm : ‖(WithLp.toLp 2 c : E)‖ = √(∑ j, c j ^ 2) := by
    rw [EuclideanSpace.norm_eq]; simp [sq_abs]
  rw [hG, hmean, hvar, hnorm]
  set s := √(∑ j, c j ^ 2)
  have hs : 0 ≤ s := sqrt_nonneg _
  have hm := gaussianReal_map_const_mul (μ := 0) (v := 1) s
  have hv : gaussianReal 0 (s ^ 2).toNNReal = (gaussianReal 0 1).map (fun x => s * x) := by
    rw [hm, mul_zero]; congr 1; ext; simp [sq_nonneg]
  rw [hv, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [abs_mul, abs_of_nonneg hs]
  rw [integral_const_mul]
  congr 1
  exact G8_absG
section App
variable {m : ℕ}
noncomputable def G8_mu (ϕ : (Fin m → ℝ) → ℝ) (j : Fin m) : ℝ := ∫ y, ϕ y * y j ∂(stdG m)
noncomputable def G8_T (ϕ : (Fin m → ℝ) → ℝ) (y : Fin m → ℝ) : Fin m → ℝ :=
  fun j => G8_mu ϕ j - ϕ y * y j
variable {ϕ : (Fin m → ℝ) → ℝ}
lemma G8_sq_one (hs : ∀ y, ϕ y = 1 ∨ ϕ y = -1) (y : Fin m → ℝ) : ϕ y * ϕ y = 1 := by
  rcases hs y with h | h <;> rw [h] <;> norm_num
lemma G8_abs_one (hs : ∀ y, ϕ y = 1 ∨ ϕ y = -1) (y : Fin m → ℝ) : |ϕ y| = 1 := by
  rcases hs y with h | h <;> rw [h] <;> norm_num
lemma G8_int_coord (j : Fin m) : Integrable (fun y : Fin m → ℝ => y j) (stdG m) := by
  unfold stdG; exact integrable_eval IsGaussian.integrable_id
lemma G8_memLp2 (j : Fin m) : MemLp (fun y : Fin m → ℝ => y j) 2 (stdG m) := by
  unfold stdG
  exact (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).comp_measurePreserving
    (measurePreserving_eval _ j)
lemma G8_int_prod (j k : Fin m) : Integrable (fun y : Fin m → ℝ => y j * y k) (stdG m) :=
  (G8_memLp2 j).integrable_mul (G8_memLp2 k)
lemma G8_int_phi (hϕ : Measurable ϕ) (hs : ∀ y, ϕ y = 1 ∨ ϕ y = -1) (j : Fin m) :
    Integrable (fun y => ϕ y * y j) (stdG m) :=
  Integrable.mono' (G8_int_coord j).norm (hϕ.mul (measurable_pi_apply j)).aestronglyMeasurable
    (ae_of_all _ fun y => by simp [abs_mul, G8_abs_one hs])
lemma G8_musq (hϕ : Measurable ϕ) (hs : ∀ y, ϕ y = 1 ∨ ϕ y = -1) :
    ∑ j, G8_mu ϕ j ^ 2 ≤ 2 / π := by
  set S := ∑ j, G8_mu ϕ j ^ 2 with hSdef
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin m)),
      Integrable (fun y => G8_mu ϕ j * (ϕ y * y j)) (stdG m) :=
    fun j _ => (G8_int_phi hϕ hs j).const_mul _
  have h1 : S = ∫ y, ϕ y * ∑ j, G8_mu ϕ j * y j ∂(stdG m) := by
    have : (fun y => ϕ y * ∑ j, G8_mu ϕ j * y j) = fun y => ∑ j, G8_mu ϕ j * (ϕ y * y j) := by
      funext y; rw [Finset.mul_sum]; congr 1; funext j; ring
    rw [this, integral_finsetSum _ hint]
    simp_rw [integral_const_mul]
    simp [hSdef, G8_mu, sq]
  have h2 : S ≤ √S * √(2/π) := by
    have hfun : (fun y => ϕ y * ∑ j, G8_mu ϕ j * y j) = fun y => ∑ j, G8_mu ϕ j * (ϕ y * y j) := by
      funext y; rw [Finset.mul_sum]; congr 1; funext j; ring
    calc S = ∫ y, ϕ y * ∑ j, G8_mu ϕ j * y j ∂(stdG m) := h1
      _ ≤ ∫ y, |∑ j, G8_mu ϕ j * y j| ∂(stdG m) := by
        refine integral_mono ?_ ?_ ?_
        · rw [hfun]; exact integrable_finset_sum _ hint
        · exact (integrable_finset_sum _ fun j _ => (G8_int_coord j).const_mul (G8_mu ϕ j)).abs
        · intro y
          calc ϕ y * ∑ j, G8_mu ϕ j * y j ≤ |ϕ y * ∑ j, G8_mu ϕ j * y j| := le_abs_self _
            _ = |∑ j, G8_mu ϕ j * y j| := by rw [abs_mul, G8_abs_one hs, one_mul]
      _ = √S * √(2/π) := G8_absLin _
  have h3 : √S ≤ √(2/π) := by
    rcases eq_or_lt_of_le (sqrt_nonneg S) with h | h
    · rw [← h]; positivity
    · have := mul_self_sqrt hS0
      nlinarith
  calc S = √S ^ 2 := (sq_sqrt hS0).symm
    _ ≤ √(2/π) ^ 2 := pow_le_pow_left₀ (sqrt_nonneg _) h3 2
    _ = 2/π := sq_sqrt (by positivity)
lemma G8_mu_sq_le_one (hϕ : Measurable ϕ) (hs : ∀ y, ϕ y = 1 ∨ ϕ y = -1) (j : Fin m) :
    G8_mu ϕ j ^ 2 ≤ 1 := by
  have h1 : G8_mu ϕ j ^ 2 ≤ ∑ k, G8_mu ϕ k ^ 2 :=
    Finset.single_le_sum (f := fun k => G8_mu ϕ k ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have h2 : 2 / π ≤ 1 := by rw [div_le_one pi_pos]; linarith [pi_gt_three]
  linarith [G8_musq hϕ hs]
lemma G8_T_meas (hϕ : Measurable ϕ) : Measurable (G8_T ϕ) :=
  measurable_pi_lambda _ (fun j => measurable_const.sub (hϕ.mul (measurable_pi_apply j)))
lemma G8_mean (hϕ : Measurable ϕ) (hs : ∀ y, ϕ y = 1 ∨ ϕ y = -1) (j : Fin m) :
    ∫ y, G8_T ϕ y j ∂(stdG m) = 0 := by
  simp only [G8_T]
  rw [integral_sub (integrable_const _) (G8_int_phi hϕ hs j), integral_const]
  simp [G8_mu]
lemma G8_covT (hϕ : Measurable ϕ) (hs : ∀ y, ϕ y = 1 ∨ ϕ y = -1) (j k : Fin m) :
    ∫ y, G8_T ϕ y j * G8_T ϕ y k ∂(stdG m) =
      (if j = k then 1 else 0) - G8_mu ϕ j * G8_mu ϕ k := by
  have hpt : (fun y => G8_T ϕ y j * G8_T ϕ y k) = fun y =>
      ((G8_mu ϕ j * G8_mu ϕ k - G8_mu ϕ j * (ϕ y * y k)) - G8_mu ϕ k * (ϕ y * y j))
        + y j * y k := by
    funext y; simp only [G8_T]
    linear_combination (y j * y k) * G8_sq_one hs y
  rw [hpt, integral_add, integral_sub, integral_sub, integral_const, integral_const_mul,
    integral_const_mul, G8_cov]
  · simp [G8_mu]; ring
  · exact integrable_const _
  · exact (G8_int_phi hϕ hs k).const_mul _
  · exact (integrable_const _).sub ((G8_int_phi hϕ hs k).const_mul _)
  · exact (G8_int_phi hϕ hs j).const_mul _
  · exact ((integrable_const _).sub ((G8_int_phi hϕ hs k).const_mul _)).sub
      ((G8_int_phi hϕ hs j).const_mul _)
  · exact G8_int_prod j k
lemma G8_exp18 : exp (1/8 : ℝ) ≤ 3/2 := by
  have := Real.exp_bound' (x := 1/8) (by norm_num) (by norm_num) (n := 1) (by norm_num)
  norm_num at this; linarith
lemma G8_subg (hϕ : Measurable ϕ) (hs : ∀ y, ϕ y = 1 ∨ ϕ y = -1) (j : Fin m) :
    Integrable (fun y => exp ((G8_T ϕ y j) ^ 2 / 4 ^ 2)) (stdG m) ∧
      ∫ y, exp ((G8_T ϕ y j) ^ 2 / 4 ^ 2) ∂(stdG m) ≤ 2 := by
  have hμ1 := G8_mu_sq_le_one hϕ hs j
  have hpt : ∀ y : Fin m → ℝ, exp ((G8_T ϕ y j) ^ 2 / 4 ^ 2) ≤ exp (1/8) * exp ((y j) ^ 2 / 8) := by
    intro y
    rw [← exp_add]; apply exp_le_exp.mpr
    simp only [G8_T]
    have h1 := G8_sq_one hs y
    nlinarith [sq_nonneg (G8_mu ϕ j + ϕ y * y j)]
  have hgi : Integrable (fun x : ℝ => exp (x ^ 2 / 8)) (gaussianReal 0 1) := G8_expG.1
  have hint : Integrable (fun y : Fin m → ℝ => exp (1/8) * exp ((y j) ^ 2 / 8)) (stdG m) := by
    unfold stdG
    exact (integrable_comp_eval (μ := fun _ : Fin m => gaussianReal 0 1) (i := j)
      (f := fun x : ℝ => exp (x ^ 2 / 8)) hgi).const_mul _
  have hmeas : Measurable (fun y => exp ((G8_T ϕ y j) ^ 2 / 4 ^ 2)) :=
    measurable_exp.comp ((((measurable_pi_apply j).comp (G8_T_meas hϕ)).pow_const 2).div_const _)
  have hI : Integrable (fun y => exp ((G8_T ϕ y j) ^ 2 / 4 ^ 2)) (stdG m) :=
    Integrable.mono' hint hmeas.aestronglyMeasurable
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]; exact hpt y)
  refine ⟨hI, ?_⟩
  calc ∫ y, exp ((G8_T ϕ y j) ^ 2 / 4 ^ 2) ∂(stdG m)
      ≤ ∫ y, exp (1/8) * exp ((y j) ^ 2 / 8) ∂(stdG m) := integral_mono hI hint hpt
    _ = exp (1/8) * ∫ x, exp (x ^ 2 / 8) ∂(gaussianReal 0 1) := by
        rw [integral_const_mul]; congr 1; unfold stdG
        exact integral_comp_eval (μ := fun _ : Fin m => gaussianReal 0 1) (i := j)
          (f := fun x : ℝ => exp (x ^ 2 / 8)) (by fun_prop)
    _ ≤ 3/2 * (4/3) := by
        apply mul_le_mul G8_exp18 G8_expG.2 (integral_nonneg fun _ => (exp_pos _).le) (by norm_num)
    _ = 2 := by norm_num
end App
section Matrix
variable {m : ℕ}
noncomputable def G8_A (μ : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun j l => √(2/π) * (if j = l then 1 else 0)
    - (1 / (√(2/π) + √(2/π - ∑ i, μ i ^ 2))) * μ j * μ l
lemma G8_AAt (μ : Fin m → ℝ) (hS : ∑ i, μ i ^ 2 ≤ 2/π) (j k : Fin m) :
    (G8_A μ * (G8_A μ).transpose) j k = 2/π * (if j = k then 1 else 0) - μ j * μ k := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, G8_A]
  set S := ∑ i, μ i ^ 2 with hSdef
  set a := √(2/π) with ha
  set s := √(2/π - S) with hsd
  set β := 1 / (a + s) with hβ
  have ha2 : a ^ 2 = 2/π := sq_sqrt (by positivity)
  have hs2 : s ^ 2 = 2/π - S := sq_sqrt (by linarith)
  have hapos : 0 < a := sqrt_pos.mpr (by positivity)
  have hs0 : 0 ≤ s := sqrt_nonneg _
  have hkey : 2 * a * β - β ^ 2 * S = 1 := by
    rw [hβ]; field_simp; nlinarith
  have hl : ∀ l, (a * (if j = l then 1 else 0) - β * μ j * μ l) *
      (a * (if k = l then 1 else 0) - β * μ k * μ l) =
      a ^ 2 * ((if j = l then (1:ℝ) else 0) * (if k = l then 1 else 0))
        - a * β * μ k * ((if j = l then 1 else 0) * μ l)
        - a * β * μ j * ((if k = l then 1 else 0) * μ l) + β ^ 2 * μ j * μ k * μ l ^ 2 := by
    intro l; ring
  simp_rw [hl, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have e1 : ∑ l, (if j = l then (1:ℝ) else 0) * (if k = l then 1 else 0) =
      if j = k then 1 else 0 := by
    simp [ite_mul, Finset.sum_ite_eq]
  have e2 : ∀ i, ∑ l, (if i = l then (1:ℝ) else 0) * μ l = μ i := by
    intro i; simp [ite_mul, Finset.sum_ite_eq]
  rw [e1, e2, e2, ha2, ← hSdef]
  linear_combination (-(μ j * μ k)) * hkey
lemma G8_tcov (μ : Fin m → ℝ) (hS : ∑ i, μ i ^ 2 ≤ 2/π) (j k : Fin m) :
    tcov (1 - 2/π) (G8_A μ) j k = (if j = k then 1 else 0) - μ j * μ k := by
  simp only [tcov, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    G8_AAt μ hS]
  split_ifs <;> ring
end Matrix
section Main
lemma G8_sumW {m r : ℕ} (hr : 0 < r) (ϕ : (Fin m → ℝ) → ℝ) (Y : Fin m × Fin r → ℝ) (j : Fin m) :
    sumW (fun i => G8_T ϕ (G8_col Y i)) j =
      √r * G8_mu ϕ j - OnlinePerceptronIsolation.Binary.signingScore Y
        (fun i => ϕ (fun j => Y (j, i))) j := by
  simp only [sumW, G8_T, G8_col, OnlinePerceptronIsolation.Binary.signingScore,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [sub_div, mul_div_right_comm, div_sqrt]
  rfl
open OnlinePerceptronIsolation.Binary in
theorem G8_shell_bound : ∃ C : ℝ, 0 < C ∧ ∀ (m r : ℕ), 3 ≤ m → 3 ≤ r →
    ∀ (ϕ : (Fin m → ℝ) → ℝ), Measurable ϕ → (∀ y, ϕ y = 1 ∨ ϕ y = -1) →
    ∀ (θ : Fin m → ℝ) (δ : ℝ), 0 ≤ δ →
    (ABPOnline.gaussMat m r).real
        {Y | signingScore Y (fun i => ϕ (fun j => Y (j, i))) ∈
          Set.Ici θ \ Set.Ici (fun j => θ j + δ)} ≤
      C * (δ * Real.sqrt (Real.log m) +
        ((Real.log m) ^ (3 / 2 : ℝ) * Real.log r + (Real.log m) ^ 2) / Real.sqrt r) := by
  have hb : (0:ℝ) < 1 - 2/π := by
    have : 2/π < 1 := by rw [div_lt_one pi_pos]; linarith [pi_gt_three]
    linarith
  set b : ℝ := 1 - 2/π with hbdef
  obtain ⟨CT, hCT, hT⟩ := orthant_clt 4 b (by norm_num) hb
  obtain ⟨CN, hCN, hN⟩ := gaussOrth_strip
  refine ⟨2 * CT + CN / √b, by positivity, ?_⟩
  intro m r hm hr ϕ hϕ hs θ δ hδ
  set R : ℝ := ((Real.log m) ^ (3 / 2 : ℝ) * Real.log r + (Real.log m) ^ 2) / Real.sqrt r with hR
  have hlm : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
  have hlr : 0 ≤ Real.log r := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ r))
  have hR0 : 0 ≤ R := div_nonneg (add_nonneg (mul_nonneg (rpow_nonneg hlm _) hlr) (sq_nonneg _))
    (sqrt_nonneg _)
  set T := G8_T ϕ with hTdef
  have hTm : Measurable T := G8_T_meas hϕ
  set μX : Measure (Fin m → ℝ) := (stdG m).map T with hμX
  haveI : IsProbabilityMeasure μX := Measure.isProbabilityMeasure_map hTm.aemeasurable
  have hmean : ∀ j, ∫ x, x j ∂μX = 0 := by
    intro j
    rw [hμX, integral_map hTm.aemeasurable (measurable_pi_apply j).aestronglyMeasurable]
    exact G8_mean hϕ hs j
  have hsub : ∀ j, Integrable (fun x : Fin m → ℝ => Real.exp ((x j) ^ 2 / 4 ^ 2)) μX ∧
      ∫ x, Real.exp ((x j) ^ 2 / 4 ^ 2) ∂μX ≤ 2 := by
    intro j
    have hg : Measurable (fun x : Fin m → ℝ => Real.exp ((x j) ^ 2 / 4 ^ 2)) := by fun_prop
    obtain ⟨h1, h2⟩ := G8_subg hϕ hs j
    refine ⟨(integrable_map_measure hg.aestronglyMeasurable hTm.aemeasurable).mpr h1, ?_⟩
    rw [hμX, integral_map hTm.aemeasurable hg.aestronglyMeasurable]
    exact h2
  have hS := G8_musq hϕ hs
  set A := G8_A (G8_mu ϕ) with hA
  have hcov : ∀ j k, ∫ x, x j * x k ∂μX = tcov b A j k := by
    intro j k
    rw [hμX, integral_map hTm.aemeasurable (by fun_prop), hbdef, hA, G8_tcov _ hS]
    exact G8_covT hϕ hs j k
  have hdiag : ∀ j, b + (A * A.transpose) j j ≤ 1 := by
    intro j
    have := G8_tcov (G8_mu ϕ) hS j j
    rw [if_pos rfl] at this
    simp only [tcov, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul] at this
    rw [hbdef, hA]; nlinarith [sq_nonneg (G8_mu ϕ j)]
  set v : Fin m → ℝ := fun j => √r * G8_mu ϕ j - θ j with hv
  set E1 : Set (Fin r → Fin m → ℝ) := {X | ∀ j, sumW X j ≤ v j} with hE1
  set E2 : Set (Fin r → Fin m → ℝ) := {X | ∀ j, sumW X j ≤ v j - δ} with hE2
  have hsW : ∀ j, Measurable (fun X : Fin r → Fin m → ℝ => sumW X j) := by
    intro j; unfold sumW; fun_prop
  have hE1m : MeasurableSet E1 := by
    rw [hE1, Set.setOf_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le (hsW j) measurable_const
  have hE2m : MeasurableSet E2 := by
    rw [hE2, Set.setOf_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le (hsW j) measurable_const
  have hE21 : E2 ⊆ E1 := fun X hX j => le_trans (hX j) (by linarith)
  set Ψ : (Fin m × Fin r → ℝ) → (Fin r → Fin m → ℝ) := fun Y i => T (G8_col Y i) with hΨ
  have hΨm : Measurable Ψ := by
    refine measurable_pi_lambda _ fun i => hTm.comp ?_
    unfold G8_col; fun_prop
  have hr0 : 0 < r := by omega
  have hsub_set : {Y : Fin m × Fin r → ℝ | signingScore Y (fun i => ϕ (fun j => Y (j, i))) ∈
      Set.Ici θ \ Set.Ici (fun j => θ j + δ)} ⊆ Ψ ⁻¹' (E1 \ E2) := by
    intro Y hY
    obtain ⟨h1, h2⟩ := hY
    simp only [Set.mem_Ici] at h1 h2
    refine ⟨fun j => ?_, fun hE => h2 (fun j => ?_)⟩
    · have := G8_sumW hr0 ϕ Y j
      simp only [hΨ, hv] at this ⊢
      rw [this]; have := h1 j; linarith
    · have := G8_sumW hr0 ϕ Y j
      have h3 := hE j
      simp only [hΨ, hv] at this h3
      rw [this] at h3; linarith
  have hlaw : (ABPOnline.gaussMat m r).map Ψ = iidLaw r μX := G8_law T hTm
  have : IsProbabilityMeasure (ABPOnline.gaussMat m r) := by
    unfold ABPOnline.gaussMat; infer_instance
  have : IsProbabilityMeasure (iidLaw r μX) := by unfold iidLaw; infer_instance
  have hP : (ABPOnline.gaussMat m r).real
      {Y | signingScore Y (fun i => ϕ (fun j => Y (j, i))) ∈
        Set.Ici θ \ Set.Ici (fun j => θ j + δ)} ≤
      (iidLaw r μX).real E1 - (iidLaw r μX).real E2 := by
    calc _ ≤ (ABPOnline.gaussMat m r).real (Ψ ⁻¹' (E1 \ E2)) := measureReal_mono hsub_set (measure_ne_top _ _)
      _ = (iidLaw r μX).real (E1 \ E2) := by
          rw [← hlaw, map_measureReal_apply hΨm (hE1m.diff hE2m)]
      _ = _ := measureReal_sdiff hE21 hE2m
  have h1 : |(iidLaw r μX).real E1 - gaussOrth b A v| ≤ CT * R :=
    hT m r hm hr μX hmean hsub A hdiag hcov v
  have h2 : |(iidLaw r μX).real E2 - gaussOrth b A (fun j => v j - δ)| ≤ CT * R :=
    hT m r hm hr μX hmean hsub A hdiag hcov (fun j => v j - δ)
  have h3 := hN m (by omega) b hb A (fun j => v j - δ / 2) (δ / 2) (by linarith)
  have e1 : (fun j => (fun j => v j - δ / 2) j + δ / 2) = v := by funext j; simp
  have e2 : (fun j => (fun j => v j - δ / 2) j - δ / 2) = fun j => v j - δ := by
    funext j; simp only; ring
  rw [e1, e2] at h3
  have hsb : 0 < √b := sqrt_pos.mpr hb
  have h4 : CN * (δ / 2 / √b) * √(Real.log m) ≤ (CN / √b) * (δ * √(Real.log m)) := by
    have : CN * (δ / 2 / √b) * √(Real.log m) = (CN / √b) * (δ * √(Real.log m)) / 2 := by
      field_simp
    rw [this]
    have : 0 ≤ (CN / √b) * (δ * √(Real.log m)) := by positivity
    linarith
  have h5 : 0 ≤ (CN / √b) * (δ * √(Real.log m)) := by positivity
  rw [abs_le] at h1 h2
  have h6 : 0 ≤ CT * (δ * √(Real.log m)) := by positivity
  have h7 : 0 ≤ CN / √b * R := mul_nonneg (by positivity) hR0
  have hexp : (2 * CT + CN / √b) * (δ * √(Real.log m) + R) =
      2 * (CT * (δ * √(Real.log m))) + 2 * (CT * R) + CN / √b * (δ * √(Real.log m))
        + CN / √b * R := by ring
  rw [hexp]
  linarith [h1.1, h1.2, h2.1, h2.2]
end Main
open OnlinePerceptronIsolation.Binary in
theorem shell_bound : ∃ C : ℝ, 0 < C ∧ ∀ (m r : ℕ), 3 ≤ m → 3 ≤ r →
    ∀ (ϕ : (Fin m → ℝ) → ℝ), Measurable ϕ → (∀ y, ϕ y = 1 ∨ ϕ y = -1) →
    ∀ (θ : Fin m → ℝ) (δ : ℝ), 0 ≤ δ →
    (ABPOnline.gaussMat m r).real
        {Y | signingScore Y (fun i => ϕ (fun j => Y (j, i))) ∈
          Set.Ici θ \ Set.Ici (fun j => θ j + δ)} ≤
      C * (δ * Real.sqrt (Real.log m) +
        ((Real.log m) ^ (3 / 2 : ℝ) * Real.log r + (Real.log m) ^ 2) / Real.sqrt r) :=
  G8_shell_bound
end OPI
end
open OnlinePerceptronIsolation.Binary in
theorem solution : ∃ C : ℝ, 0 < C ∧ ∀ (m r : ℕ), 3 ≤ m → 3 ≤ r →
    ∀ (ϕ : (Fin m → ℝ) → ℝ), Measurable ϕ → (∀ y, ϕ y = 1 ∨ ϕ y = -1) →
    ∀ (θ : Fin m → ℝ) (δ : ℝ), 0 ≤ δ →
    (ABPOnline.gaussMat m r).real
        {Y | signingScore Y (fun i => ϕ (fun j => Y (j, i))) ∈
          Set.Ici θ \ Set.Ici (fun j => θ j + δ)} ≤
      C * (δ * Real.sqrt (Real.log m) +
        ((Real.log m) ^ (3 / 2 : ℝ) * Real.log r + (Real.log m) ^ 2) / Real.sqrt r) :=
  OPI.shell_bound

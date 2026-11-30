-- Prove2me | Definitions.hex_61.hex_35.Def_OnlinePerceptronIsolation_CLT_U3
-- name    : OnlinePerceptronIsolation_CLT_U3
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T11:23:35.911574+00:00
-- url     : https://prove2.me/theorems/61356f4b-e12a-5c85-bd86-292c47de34ea
-- title:
--   Orthant CLT library, unit 3 (bounded-case orthant CLT)
-- statement:
--   Library unit 3 of a formal proof of a high-dimensional central limit theorem for lower orthants (a variant of the Chernozhukov–Chetverikov–Koike nearly optimal CLT), used for the shell bound in Lemma 4.2 of Li–Schoenbach. It imports unit 2.
--
--   It proves the bounded-case orthant CLT: for i.i.d. centred summands $X_i\in\mathbb R^d$ with $|X_{ij}|\le B$, $B^2\le\beta\log(dn)$, fourth moments at most $\bar M$, and a Gaussian target $N(0,bI+AA^\top)$ with $b>0$ and unit-bounded diagonal whose covariance differs entrywise from $\mathbb E XX^\top$ by at most $\Delta_0$,
--   $$
--   \sup_u\Big|\mathbb P\big(n^{-1/2}\textstyle\sum_i X_i\le u\big)-\mathbb P(\sqrt b\,G+AV\le u)\Big|\le C\Big(\frac{(\log d)^{3/2}\log n+(\log d)^2}{\sqrt n}+\log n\,\log d\,\Delta_0\Big),
--   $$
--   with $C$ depending only on $b,\beta,\bar M$.
--
--   **Formalization Note** All declarations live in namespace `OPI`; the unit is sorry-free.
-- source:
--   Li–Schoenbach, Online Algorithms Cannot Find Isolated Perceptron Solutions (STOC'27 #485), proof of Lemma 4.2 (CLT step, Appendix A); Chernozhukov–Chetverikov–Koike 2023, Nearly optimal central limit theorem and bootstrap approximations in high dimensions, Ann. Appl. Probab., arXiv:2012.09513, Theorem 2.1 and Lemmas 6.2, 11.2

import Definitions.hex_48.hex_1c.Def_OnlinePerceptronIsolation_CLT_U2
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



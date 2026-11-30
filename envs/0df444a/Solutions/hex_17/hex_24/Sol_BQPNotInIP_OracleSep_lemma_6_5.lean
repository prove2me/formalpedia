-- Prove2me | solution 1 for BQPNotInIP.OracleSep.lemma_6_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:01:00.780851+00:00
-- url     : https://prove2.me/submissions/4bef810f-87f0-4a76-85a2-13c480bd4334

import Definitions.hex_1f.hex_fd.Def_BQPNotInIP_OracleSep_Analysis
import Theorems.hex_10.hex_12.Thm_HighDimProb_RandomProcesses_gaussian_pi_integration_by_parts
open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped MatrixOrder
set_option autoImplicit false
namespace BQPNotInIP.OracleSep.SP
noncomputable abbrev stdG (m : ℕ) : Measure (RVec m) :=
  Measure.pi (fun _ : Fin m => gaussianReal 0 1)
lemma gaussian_eq_map {m : ℕ} (S : Matrix (Fin m) (Fin m) ℝ) :
    gaussian m S = (stdG m).map (fun g => CFC.sqrt S *ᵥ g) := by
  unfold gaussian multivariateGaussian
  rw [← map_pi_eq_stdGaussian, Measure.map_map, Measure.map_map]
  · congr 1
    funext g
    ext i
    simp
  all_goals fun_prop
instance {m : ℕ} (S : Matrix (Fin m) (Fin m) ℝ) : IsProbabilityMeasure (gaussian m S) := by
  rw [gaussian_eq_map]
  exact Measure.isProbabilityMeasure_map (by fun_prop)
lemma integrable_coord {m : ℕ} (k : Fin m) : Integrable (fun g : RVec m => g k) (stdG m) := by
  have h := (measurePreserving_eval (fun _ : Fin m => gaussianReal 0 1) k)
  have hi : Integrable (fun x : ℝ => x) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  exact h.integrable_comp_of_integrable hi
lemma integrable_coord_sq {m : ℕ} (k : Fin m) :
    Integrable (fun g : RVec m => g k ^ 2) (stdG m) := by
  have h := (measurePreserving_eval (fun _ : Fin m => gaussianReal 0 1) k)
  have hi : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  exact h.integrable_comp_of_integrable hi
lemma integrable_coord_mul {m : ℕ} (k l : Fin m) :
    Integrable (fun g : RVec m => |g k| * |g l|) (stdG m) := by
  refine Integrable.mono' (((integrable_coord_sq k).add (integrable_coord_sq l)).div_const 2)
    (by fun_prop) (Filter.Eventually.of_forall fun g => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have := sq_nonneg (|g k| - |g l|)
  have h1 : |g k| ^ 2 = g k ^ 2 := sq_abs _
  have h2 : |g l| ^ 2 = g l ^ 2 := sq_abs _
  simp only [Pi.add_apply]
  nlinarith
lemma clm_apply_sum {m : ℕ} (L : RVec m →L[ℝ] ℝ) (v : RVec m) :
    L v = ∑ j, v j * L (Pi.single j 1) := by
  conv_lhs => rw [show v = ∑ j, v j • (Pi.single j (1:ℝ) : RVec m) from by
    ext i; simp [Finset.sum_apply, Pi.single_apply]]
  simp [map_sum, map_smul]
lemma opNorm_le_sum {m : ℕ} (L : RVec m →L[ℝ] ℝ) : ‖L‖ ≤ ∑ j, |L (Pi.single j 1)| := by
  refine L.opNorm_le_bound (Finset.sum_nonneg fun _ _ => abs_nonneg _) fun v => ?_
  rw [clm_apply_sum L v, Real.norm_eq_abs, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (by simpa using norm_le_pi_norm v j) (abs_nonneg _)
lemma norm_le_sum_abs {m : ℕ} (y : RVec m) : ‖y‖ ≤ ∑ j, |y j| :=
  (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).2 fun j => by
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun j => |y j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
lemma linear_growth {m : ℕ} (f : RVec m → ℝ) (hf : Differentiable ℝ f) (C : ℝ)
    (hb : ∀ j x, |coordDeriv f j x| ≤ C) (y : RVec m) :
    |f y| ≤ |f 0| + (m * C) * ∑ j, |y j| := by
  have hC : ∀ x, ‖fderiv ℝ f x‖ ≤ m * C := fun x =>
    (opNorm_le_sum _).trans (by
      have := Finset.sum_le_sum (s := Finset.univ) fun j (_ : j ∈ Finset.univ) => hb j x
      simpa [coordDeriv] using this)
  have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hf x) (fun x _ => hC x)
    (Set.mem_univ 0) (Set.mem_univ y)
  rw [sub_zero, Real.norm_eq_abs] at h
  have h0 : 0 ≤ (m : ℝ) * C := (norm_nonneg _).trans (hC 0)
  have := mul_le_mul_of_nonneg_left (norm_le_sum_abs y) h0
  have h2 := abs_sub_abs_le_abs_sub (f y) (f 0)
  linarith
lemma sqrt_mul_entry {m : ℕ} (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosSemidef) (i j : Fin m) :
    ∑ k, CFC.sqrt S i k * CFC.sqrt S j k = S i j := by
  have hsa : IsSelfAdjoint (CFC.sqrt S) := (CFC.sqrt_nonneg S).isSelfAdjoint
  have hsym : ∀ a b, CFC.sqrt S a b = CFC.sqrt S b a := by
    intro a b
    have := congrFun (congrFun hsa b) a
    simpa [Matrix.star_apply] using this
  have hmul : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self _ hS.nonneg
  have h := congrFun (congrFun hmul i) j
  rw [Matrix.mul_apply] at h
  rw [← h]
  exact Finset.sum_congr rfl fun k _ => by rw [hsym j k]
lemma hasDerivAt_mulVec_update {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (g : RVec m) (k : Fin m)
    (t : ℝ) : HasDerivAt (fun y => A *ᵥ Function.update g k y) (fun j => A j k) t := by
  rw [hasDerivAt_pi]
  intro j
  have : (fun y => (A *ᵥ Function.update g k y) j) =
      fun y => A j k * y + ∑ l ∈ Finset.univ.erase k, A j l * g l := by
    funext y
    simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    congr 1
    · simp
    · exact Finset.sum_congr rfl fun l hl => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  rw [this]
  have h := ((hasDerivAt_id t).const_mul (A j k)).add_const
    (∑ l ∈ Finset.univ.erase k, A j l * g l)
  simpa using h
lemma mulVec_abs_le {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (g : RVec m) (j : Fin m) :
    |(A *ᵥ g) j| ≤ ∑ l, |A j l| * |g l| := by
  simp only [Matrix.mulVec, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  simp [abs_mul]
theorem stein {m : ℕ} (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosSemidef)
    (f : RVec m → ℝ) (hf : ContDiff ℝ 1 f) (C : ℝ) (hb : ∀ j x, |coordDeriv f j x| ≤ C)
    (i : Fin m) :
    ∫ x, x i * f x ∂(gaussian m S) = ∑ j, S i j * ∫ x, coordDeriv f j x ∂(gaussian m S) := by
  obtain _ | n := m
  · exact i.elim0
  rw [gaussian_eq_map]
  set A := CFC.sqrt S with hA
  have hfd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hcd : ∀ j, Continuous (coordDeriv f j) := fun j =>
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hAm : Measurable (fun g : RVec (n+1) => A *ᵥ g) :=
    (Continuous.measurable (by fun_prop))
  rw [integral_map (f := fun x : RVec (n+1) => x i * f x) hAm.aemeasurable
    ((continuous_apply i).mul hfd.continuous).aestronglyMeasurable]
  simp_rw [integral_map (μ := stdG (n+1)) hAm.aemeasurable (hcd _).aestronglyMeasurable]
  have hgrow := linear_growth f hfd C hb
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hb ⟨0, Nat.succ_pos n⟩ 0)
  have hint_f : ∀ k : Fin (n+1), Integrable (fun g : RVec (n+1) => g k * f (A *ᵥ g)) (stdG (n+1)) := by
    intro k
    refine Integrable.mono' (g := fun g => |g k| * |f 0| + ((n+1 : ℕ) * C) *
        ∑ j, ∑ l, |A j l| * (|g k| * |g l|)) ?_ ?_ ?_
    · refine ((integrable_coord k).abs.mul_const _).add (Integrable.const_mul ?_ _)
      exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ =>
        (integrable_coord_mul k l).const_mul _
    · exact ((continuous_apply k).mul (hfd.continuous.comp (by fun_prop))).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun g => ?_
      rw [Real.norm_eq_abs, abs_mul]
      have h1 := hgrow (A *ᵥ g)
      have h2 : ∑ j, |(A *ᵥ g) j| ≤ ∑ j, ∑ l, |A j l| * |g l| :=
        Finset.sum_le_sum fun j _ => mulVec_abs_le A g j
      have h3 : |g k| * ∑ j, ∑ l, |A j l| * |g l| = ∑ j, ∑ l, |A j l| * (|g k| * |g l|) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
      have hgk := abs_nonneg (g k)
      have hmc : 0 ≤ ((n+1 : ℕ) : ℝ) * C := by positivity
      calc |g k| * |f (A *ᵥ g)| ≤ |g k| * (|f 0| + ((n+1:ℕ) * C) * ∑ j, ∑ l, |A j l| * |g l|) :=
            mul_le_mul_of_nonneg_left (h1.trans (by
              have := mul_le_mul_of_nonneg_left h2 hmc; push_cast at this ⊢; linarith)) hgk
        _ = _ := by rw [mul_add, ← h3]; ring
  have hint_fA : Integrable (fun g : RVec (n+1) => f (A *ᵥ g)) (stdG (n+1)) := by
    refine Integrable.mono' (g := fun g => |f 0| + ((n+1 : ℕ) * C) *
        ∑ j, ∑ l, |A j l| * |g l|) ?_ ?_ ?_
    · refine (integrable_const _).add (Integrable.const_mul ?_ _)
      exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ =>
        (integrable_coord l).abs.const_mul _
    · exact (hfd.continuous.comp (by fun_prop)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun g => ?_
      rw [Real.norm_eq_abs]
      have h1 := hgrow (A *ᵥ g)
      have h2 : ∑ j, |(A *ᵥ g) j| ≤ ∑ j, ∑ l, |A j l| * |g l| :=
        Finset.sum_le_sum fun j _ => mulVec_abs_le A g j
      have hmc : 0 ≤ ((n+1 : ℕ) : ℝ) * C := by positivity
      have := mul_le_mul_of_nonneg_left h2 hmc
      push_cast at this h1 ⊢; linarith
  have hint_d : ∀ j, Integrable (fun g : RVec (n+1) => coordDeriv f j (A *ᵥ g)) (stdG (n+1)) :=
    fun j => Integrable.mono' (integrable_const C)
      ((hcd j).comp (by fun_prop)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun g => by rw [Real.norm_eq_abs]; exact hb j _)
  have hibp : ∀ k : Fin (n+1), ∫ g, g k * f (A *ᵥ g) ∂(stdG (n+1)) =
      ∑ j, A j k * ∫ g, coordDeriv f j (A *ᵥ g) ∂(stdG (n+1)) := by
    intro k
    have hcol : ∀ g, fderiv ℝ f (A *ᵥ g) (fun j => A j k) =
        ∑ j, A j k * coordDeriv f j (A *ᵥ g) := fun g => by
      rw [clm_apply_sum]; rfl
    have h := HighDimProb.RandomProcesses.gaussian_pi_integration_by_parts k
      (f := fun g => f (A *ᵥ g)) (df := fun g => fderiv ℝ f (A *ᵥ g) (fun j => A j k))
      (fun g t => (hfd _).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_mulVec_update A g k t))
      hint_fA (by
        simp_rw [hcol]
        exact integrable_finsetSum _ fun j _ => (hint_d j).const_mul _)
      (hint_f k)
    rw [← h]
    simp_rw [hcol]
    rw [integral_finsetSum _ fun j _ => (hint_d j).const_mul _]
    simp_rw [integral_const_mul]
  have hexp : ∀ g : RVec (n+1), (A *ᵥ g) i * f (A *ᵥ g) = ∑ k, A i k * (g k * f (A *ᵥ g)) := by
    intro g
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp_rw [hexp]
  rw [integral_finsetSum _ fun k _ => (hint_f k).const_mul _]
  simp_rw [integral_const_mul, hibp, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← sqrt_mul_entry S hS i j, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring
lemma integrable_gcoord {m : ℕ} (S : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) :
    Integrable (fun x : RVec m => x i) (gaussian m S) := by
  rw [gaussian_eq_map, integrable_map_measure (continuous_apply i).aestronglyMeasurable
    (by fun_prop : Measurable fun g : RVec m => CFC.sqrt S *ᵥ g).aemeasurable]
  have : ((fun x : RVec m => x i) ∘ fun g => CFC.sqrt S *ᵥ g) =
      fun g => ∑ k, CFC.sqrt S i k * g k := by
    funext g; simp [Matrix.mulVec, dotProduct]
  rw [this]
  exact integrable_finsetSum _ fun k _ => (integrable_coord k).const_mul _
lemma integrable_fst_coord {m : ℕ} (S T : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) :
    Integrable (fun z : RVec m × RVec m => z.1 i) (gaussianPair S T) :=
  (measurePreserving_fst (μ := gaussian m S) (ν := gaussian m T)).integrable_comp_of_integrable
    (integrable_gcoord S i)
lemma integrable_snd_coord {m : ℕ} (S T : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) :
    Integrable (fun z : RVec m × RVec m => z.2 i) (gaussianPair S T) :=
  (measurePreserving_snd (μ := gaussian m S) (ν := gaussian m T)).integrable_comp_of_integrable
    (integrable_gcoord T i)
lemma coordDeriv_comp_affine {m : ℕ} (g : RVec m → ℝ) (hg : Differentiable ℝ g) (s : ℝ)
    (c : RVec m) (j : Fin m) (x : RVec m) :
    coordDeriv (fun x => g (s • x + c)) j x = s * coordDeriv g j (s • x + c) := by
  unfold coordDeriv
  have hin : HasFDerivAt (fun x : RVec m => s • x + c) (s • ContinuousLinearMap.id ℝ (RVec m)) x :=
    ((hasFDerivAt_id x).const_smul s).add_const c
  have h := ((hg _).hasFDerivAt.comp x hin).fderiv
  simp only [Function.comp_def] at h
  rw [h]
  simp
lemma hasDerivAt_interp {m : ℕ} (z : RVec m × RVec m) {u : ℝ} (hu : 0 < u ∧ u < 1) :
    HasDerivAt (fun u => interpolate u z)
      ((1 / (2 * Real.sqrt u)) • z.1 - (1 / (2 * Real.sqrt (1 - u))) • z.2) u := by
  unfold interpolate
  have h1 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt u)) u := Real.hasDerivAt_sqrt hu.1.ne'
  have h2 : HasDerivAt (fun u => Real.sqrt (1 - u)) (1 / (2 * Real.sqrt (1 - u)) * (-1)) u := by
    have := (Real.hasDerivAt_sqrt (sub_pos.2 hu.2).ne').comp u ((hasDerivAt_id u).const_sub 1)
    simp only [Function.comp_def] at this
    convert this using 1
  refine ((h1.smul_const z.1).add (h2.smul_const z.2)).congr_deriv ?_
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring
instance {m : ℕ} (S T : Matrix (Fin m) (Fin m) ℝ) : IsProbabilityMeasure (gaussianPair S T) := by
  unfold gaussianPair; infer_instance
lemma contDiff_coordDeriv {m : ℕ} {Q : RVec m → ℝ} {n : WithTop ℕ∞} (hQ : ContDiff ℝ (n + 1) Q)
    (j : Fin m) : ContDiff ℝ n (coordDeriv Q j) := by
  unfold coordDeriv
  exact (hQ.fderiv_right le_rfl).clm_apply contDiff_const
lemma c1_of_c2 {m : ℕ} {Q : RVec m → ℝ} (hQ : ContDiff ℝ 2 Q) (j : Fin m) :
    ContDiff ℝ 1 (coordDeriv Q j) :=
  contDiff_coordDeriv (n := 1) (hQ.of_le (by norm_num)) j
lemma continuous_partial₂ {m : ℕ} {Q : RVec m → ℝ} (hQ : ContDiff ℝ 2 Q) (k j : Fin m) :
    Continuous (partial₂ Q k j) :=
  (contDiff_coordDeriv (n := 0) ((c1_of_c2 hQ j).of_le (by norm_num)) k).continuous
lemma continuous_interp {m : ℕ} (s r : ℝ) :
    Continuous (fun z : RVec m × RVec m => s • z.1 + r • z.2) := by fun_prop
lemma integrable_bdd {m : ℕ} (S T : Matrix (Fin m) (Fin m) ℝ) (f : RVec m × RVec m → ℝ)
    (hf : Continuous f) (C : ℝ) (hC : ∀ z, |f z| ≤ C) : Integrable f (gaussianPair S T) :=
  (integrable_const C).mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs]; exact hC z)
lemma abs_sub_le' (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  have := abs_add_le a (-b); rwa [abs_neg, ← sub_eq_add_neg] at this
lemma stein_fst {m : ℕ} (covZ covD : Matrix (Fin m) (Fin m) ℝ) (hZ : covZ.PosSemidef)
    (Q : RVec m → ℝ) (hQ : ContDiff ℝ 2 Q) (C1 C2 : ℝ)
    (h1 : ∀ i x, |coordDeriv Q i x| ≤ C1) (h2 : ∀ i j x, |partial₂ Q i j x| ≤ C2)
    (s r : ℝ) (j : Fin m) :
    ∫ z, z.1 j * coordDeriv Q j (s • z.1 + r • z.2) ∂(gaussianPair covZ covD) =
      s * ∑ k, covZ j k * ∫ z, partial₂ Q k j (s • z.1 + r • z.2) ∂(gaussianPair covZ covD) := by
  have hc1 := c1_of_c2 hQ j
  have hint : Integrable (fun z : RVec m × RVec m => z.1 j * coordDeriv Q j (s • z.1 + r • z.2))
      (gaussianPair covZ covD) := by
    refine ((integrable_fst_coord covZ covD j).abs.mul_const C1).mono'
      (((continuous_apply j).comp continuous_fst).mul
        (hc1.continuous.comp (continuous_interp s r))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (h1 _ _) (abs_nonneg _)
  have hintP : ∀ k, Integrable (fun z : RVec m × RVec m => partial₂ Q k j (s • z.1 + r • z.2))
      (gaussianPair covZ covD) := fun k =>
    integrable_bdd covZ covD _ ((continuous_partial₂ hQ k j).comp (continuous_interp s r)) C2
      fun z => h2 _ _ _
  have hinner : ∀ y : RVec m, ∫ x, x j * coordDeriv Q j (s • x + r • y) ∂(gaussian m covZ) =
      s * ∑ k, covZ j k * ∫ x, partial₂ Q k j (s • x + r • y) ∂(gaussian m covZ) := by
    intro y
    have hfC : ContDiff ℝ 1 (fun x : RVec m => coordDeriv Q j (s • x + r • y)) :=
      hc1.comp (by fun_prop)
    have hder : ∀ k x, coordDeriv (fun x : RVec m => coordDeriv Q j (s • x + r • y)) k x =
        s * partial₂ Q k j (s • x + r • y) :=
      fun k x => coordDeriv_comp_affine _ (hc1.differentiable (by norm_num)) s _ k x
    rw [stein covZ hZ _ hfC (|s| * C2) (fun k x => by
      rw [hder, abs_mul]; exact mul_le_mul_of_nonneg_left (h2 _ _ _) (abs_nonneg _)) j]
    simp_rw [hder, integral_const_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  unfold gaussianPair at hint hintP ⊢
  rw [integral_prod_symm _ hint]
  simp_rw [hinner]
  rw [integral_const_mul, integral_finsetSum _ (fun k _ =>
    ((hintP k).integral_prod_right).const_mul _)]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, integral_prod_symm _ (hintP k)]
lemma stein_snd {m : ℕ} (covZ covD : Matrix (Fin m) (Fin m) ℝ) (hD : covD.PosSemidef)
    (Q : RVec m → ℝ) (hQ : ContDiff ℝ 2 Q) (C1 C2 : ℝ)
    (h1 : ∀ i x, |coordDeriv Q i x| ≤ C1) (h2 : ∀ i j x, |partial₂ Q i j x| ≤ C2)
    (s r : ℝ) (j : Fin m) :
    ∫ z, z.2 j * coordDeriv Q j (s • z.1 + r • z.2) ∂(gaussianPair covZ covD) =
      r * ∑ k, covD j k * ∫ z, partial₂ Q k j (s • z.1 + r • z.2) ∂(gaussianPair covZ covD) := by
  have hc1 := c1_of_c2 hQ j
  have hint : Integrable (fun z : RVec m × RVec m => z.2 j * coordDeriv Q j (s • z.1 + r • z.2))
      (gaussianPair covZ covD) := by
    refine ((integrable_snd_coord covZ covD j).abs.mul_const C1).mono'
      (((continuous_apply j).comp continuous_snd).mul
        (hc1.continuous.comp (continuous_interp s r))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (h1 _ _) (abs_nonneg _)
  have hintP : ∀ k, Integrable (fun z : RVec m × RVec m => partial₂ Q k j (s • z.1 + r • z.2))
      (gaussianPair covZ covD) := fun k =>
    integrable_bdd covZ covD _ ((continuous_partial₂ hQ k j).comp (continuous_interp s r)) C2
      fun z => h2 _ _ _
  have hinner : ∀ x : RVec m, ∫ y, y j * coordDeriv Q j (s • x + r • y) ∂(gaussian m covD) =
      r * ∑ k, covD j k * ∫ y, partial₂ Q k j (s • x + r • y) ∂(gaussian m covD) := by
    intro x
    have hfC : ContDiff ℝ 1 (fun y : RVec m => coordDeriv Q j (s • x + r • y)) :=
      hc1.comp (by fun_prop)
    have hder : ∀ k y, coordDeriv (fun y : RVec m => coordDeriv Q j (s • x + r • y)) k y =
        r * partial₂ Q k j (s • x + r • y) := by
      intro k y
      have := coordDeriv_comp_affine _ (hc1.differentiable (by norm_num)) r (s • x) k y
      rw [show (fun y : RVec m => coordDeriv Q j (s • x + r • y)) =
        fun y => coordDeriv Q j (r • y + s • x) from funext fun y => by rw [add_comm], this,
        add_comm]
      rfl
    rw [stein covD hD _ hfC (|r| * C2) (fun k y => by
      rw [hder, abs_mul]; exact mul_le_mul_of_nonneg_left (h2 _ _ _) (abs_nonneg _)) j]
    simp_rw [hder, integral_const_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  unfold gaussianPair at hint hintP ⊢
  rw [integral_prod _ hint]
  simp_rw [hinner]
  rw [integral_const_mul, integral_finsetSum _ (fun k _ =>
    ((hintP k).integral_prod_left).const_mul _)]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, integral_prod _ (hintP k)]
lemma deriv_under {m : ℕ} (covZ covD : Matrix (Fin m) (Fin m) ℝ)
    (Q : RVec m → ℝ) (hQ : ContDiff ℝ 2 Q) (C1 : ℝ)
    (h1 : ∀ i x, |coordDeriv Q i x| ≤ C1) (t : ℝ) (ht : 0 < t ∧ t < 1) :
    HasDerivAt (fun u => ∫ z, Q (interpolate u z) ∂(gaussianPair covZ covD))
      (∫ z, ∑ j, ((1 / (2 * Real.sqrt t)) * z.1 j - (1 / (2 * Real.sqrt (1 - t))) * z.2 j) *
        coordDeriv Q j (interpolate t z) ∂(gaussianPair covZ covD)) t := by
  have hC1 : ∀ j : Fin m, 0 ≤ C1 := fun j => (abs_nonneg _).trans (h1 j 0)
  have hmC : 0 ≤ (m : ℝ) * C1 := by
    rcases Nat.eq_zero_or_pos m with h | h
    · simp [h]
    · exact mul_nonneg (Nat.cast_nonneg _) (hC1 ⟨0, h⟩)
  have hcd : ∀ j, Continuous (coordDeriv Q j) := fun j => (c1_of_c2 hQ j).continuous
  have hci : ∀ u, Continuous (fun z : RVec m × RVec m => interpolate u z) := fun u => by
    unfold interpolate; fun_prop
  have hs : Set.Ioo (t/2) ((1+t)/2) ∈ nhds t := Ioo_mem_nhds (by linarith) (by linarith)
  have hpos1 : 0 < Real.sqrt (t/2) := Real.sqrt_pos.2 (by linarith)
  have hpos2 : 0 < Real.sqrt ((1-t)/2) := Real.sqrt_pos.2 (by linarith)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gaussianPair covZ covD)
    (F := fun u z => Q (interpolate u z))
    (F' := fun u z => ∑ j, ((1 / (2 * Real.sqrt u)) * z.1 j -
        (1 / (2 * Real.sqrt (1 - u))) * z.2 j) * coordDeriv Q j (interpolate u z))
    (bound := fun z => ∑ j, ((1 / (2 * Real.sqrt (t/2))) * |z.1 j| +
        (1 / (2 * Real.sqrt ((1-t)/2))) * |z.2 j|) * C1) hs
    (Filter.Eventually.of_forall fun u => (hQ.continuous.comp (hci u)).aestronglyMeasurable)
    ?_ ?_ ?_ ?_ ?_).2
  · have hlg := linear_growth Q (hQ.differentiable (by norm_num)) C1 h1
    refine ((integrable_const (|Q 0|)).add ((integrable_finsetSum Finset.univ fun j _ =>
      ((integrable_fst_coord covZ covD j).abs.add
        (integrable_snd_coord covZ covD j).abs)).const_mul ((m:ℝ) * C1))).mono'
      (hQ.continuous.comp (hci t)).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]
    refine (hlg _).trans ?_
    simp only [Pi.add_apply]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hmC)
    have hst : Real.sqrt t ≤ 1 := by simpa using Real.sqrt_le_sqrt (show t ≤ 1 by linarith)
    have hst' : Real.sqrt (1-t) ≤ 1 := by
      simpa using Real.sqrt_le_sqrt (show 1 - t ≤ 1 by linarith)
    simp only [interpolate, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
    have := mul_le_mul_of_nonneg_right hst (abs_nonneg (z.1 j))
    have := mul_le_mul_of_nonneg_right hst' (abs_nonneg (z.2 j))
    linarith
  · exact (continuous_finsetSum _ fun j _ =>
      ((continuous_const.mul ((continuous_apply j).comp continuous_fst)).sub
        (continuous_const.mul ((continuous_apply j).comp continuous_snd))).mul
        ((hcd j).comp (hci t))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun z u hu => ?_
    have hu1 : t/2 ≤ u := hu.1.le
    have hu2 : (1-t)/2 ≤ 1 - u := by linarith [hu.2]
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    refine mul_le_mul ?_ (h1 _ _) (abs_nonneg _) (by positivity)
    have ha : 1 / (2 * Real.sqrt u) ≤ 1 / (2 * Real.sqrt (t/2)) :=
      one_div_le_one_div_of_le (by positivity) (by gcongr)
    have hb : 1 / (2 * Real.sqrt (1-u)) ≤ 1 / (2 * Real.sqrt ((1-t)/2)) :=
      one_div_le_one_div_of_le (by positivity) (by gcongr)
    refine (abs_sub_le' _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 1 / (2 * Real.sqrt u)),
      abs_of_nonneg (by positivity : (0:ℝ) ≤ 1 / (2 * Real.sqrt (1-u)))]
    exact add_le_add (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hb (abs_nonneg _))
  · exact integrable_finsetSum Finset.univ fun j _ =>
      (((integrable_fst_coord covZ covD j).abs.const_mul _).add
        ((integrable_snd_coord covZ covD j).abs.const_mul _)).mul_const _
  · refine Filter.Eventually.of_forall fun z u hu => ?_
    have hu' : 0 < u ∧ u < 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have h := ((hQ.differentiable (by norm_num)) (interpolate u z)).hasFDerivAt.comp_hasDerivAt u
      (hasDerivAt_interp z hu')
    refine h.congr_deriv ?_
    rw [clm_apply_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [coordDeriv, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
theorem smart_path {m : ℕ} (covZ covD : Matrix (Fin m) (Fin m) ℝ) (hZ : covZ.PosSemidef)
    (hD : covD.PosSemidef) (Q : RVec m → ℝ) (hQ : ContDiff ℝ 2 Q) (C1 C2 : ℝ)
    (h1 : ∀ i x, |coordDeriv Q i x| ≤ C1) (h2 : ∀ i j x, |partial₂ Q i j x| ≤ C2)
    (t : ℝ) (ht : 0 < t ∧ t < 1) :
    HasDerivAt (fun u => ∫ z, Q (interpolate u z) ∂(gaussianPair covZ covD))
      ((1:ℝ)/2 * ∑ i, ∑ j, (covZ i j - covD i j) *
        (∫ z, partial₂ Q i j (interpolate t z) ∂(gaussianPair covZ covD))) t := by
  refine (deriv_under covZ covD Q hQ C1 h1 t ht).congr_deriv ?_
  have hsq : 0 < Real.sqrt t := Real.sqrt_pos.2 ht.1
  have hsq' : 0 < Real.sqrt (1 - t) := Real.sqrt_pos.2 (by linarith)
  have hcd : ∀ j, Continuous (coordDeriv Q j) := fun j => (c1_of_c2 hQ j).continuous
  have hci : Continuous (fun z : RVec m × RVec m => interpolate t z) := by
    unfold interpolate; fun_prop
  have hint1 : ∀ j, Integrable (fun z : RVec m × RVec m =>
      z.1 j * coordDeriv Q j (interpolate t z)) (gaussianPair covZ covD) := fun j =>
    ((integrable_fst_coord covZ covD j).abs.mul_const C1).mono'
      (((continuous_apply j).comp continuous_fst).mul ((hcd j).comp hci)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (h1 _ _) (abs_nonneg _))
  have hint2 : ∀ j, Integrable (fun z : RVec m × RVec m =>
      z.2 j * coordDeriv Q j (interpolate t z)) (gaussianPair covZ covD) := fun j =>
    ((integrable_snd_coord covZ covD j).abs.mul_const C1).mono'
      (((continuous_apply j).comp continuous_snd).mul ((hcd j).comp hci)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (h1 _ _) (abs_nonneg _))
  have hsplit : ∀ z : RVec m × RVec m,
      (∑ j, ((1 / (2 * Real.sqrt t)) * z.1 j - (1 / (2 * Real.sqrt (1 - t))) * z.2 j) *
        coordDeriv Q j (interpolate t z)) =
      ∑ j, ((1 / (2 * Real.sqrt t)) * (z.1 j * coordDeriv Q j (interpolate t z)) -
        (1 / (2 * Real.sqrt (1 - t))) * (z.2 j * coordDeriv Q j (interpolate t z))) :=
    fun z => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hsplit]
  have e1 : ∀ j, ∫ z, z.1 j * coordDeriv Q j (interpolate t z) ∂(gaussianPair covZ covD) =
      Real.sqrt t * ∑ k, covZ j k *
        ∫ z, partial₂ Q k j (interpolate t z) ∂(gaussianPair covZ covD) := fun j =>
    stein_fst covZ covD hZ Q hQ C1 C2 h1 h2 (Real.sqrt t) (Real.sqrt (1 - t)) j
  have e2 : ∀ j, ∫ z, z.2 j * coordDeriv Q j (interpolate t z) ∂(gaussianPair covZ covD) =
      Real.sqrt (1 - t) * ∑ k, covD j k *
        ∫ z, partial₂ Q k j (interpolate t z) ∂(gaussianPair covZ covD) := fun j =>
    stein_snd covZ covD hD Q hQ C1 C2 h1 h2 (Real.sqrt t) (Real.sqrt (1 - t)) j
  have hint3 : ∀ j ∈ Finset.univ, Integrable (fun z : RVec m × RVec m =>
      (1 / (2 * Real.sqrt t)) * (z.1 j * coordDeriv Q j (interpolate t z)) -
        (1 / (2 * Real.sqrt (1 - t))) * (z.2 j * coordDeriv Q j (interpolate t z)))
      (gaussianPair covZ covD) := fun j _ => ((hint1 j).const_mul _).sub ((hint2 j).const_mul _)
  have e3 : ∀ j, ∫ z, ((1 / (2 * Real.sqrt t)) * (z.1 j * coordDeriv Q j (interpolate t z)) -
        (1 / (2 * Real.sqrt (1 - t))) * (z.2 j * coordDeriv Q j (interpolate t z)))
        ∂(gaussianPair covZ covD) =
      (1 / (2 * Real.sqrt t)) * (Real.sqrt t * ∑ k, covZ j k *
        ∫ z, partial₂ Q k j (interpolate t z) ∂(gaussianPair covZ covD)) -
      (1 / (2 * Real.sqrt (1 - t))) * (Real.sqrt (1 - t) * ∑ k, covD j k *
        ∫ z, partial₂ Q k j (interpolate t z) ∂(gaussianPair covZ covD)) := fun j => by
    rw [integral_sub ((hint1 j).const_mul _) ((hint2 j).const_mul _), integral_const_mul,
      integral_const_mul, e1, e2]
  refine ((integral_finsetSum _ hint3).trans (Finset.sum_congr rfl fun j _ => e3 j)).trans ?_
  have hsym : ∀ i j, covZ i j = covZ j i := fun i j => by simpa using hZ.isHermitian.apply j i
  have hsymD : ∀ i j, covD i j = covD j i := fun i j => by simpa using hD.isHermitian.apply j i
  have c1 : 1 / (2 * Real.sqrt t) * Real.sqrt t = 1 / 2 := by field_simp
  have c2 : 1 / (2 * Real.sqrt (1 - t)) * Real.sqrt (1 - t) = 1 / 2 := by field_simp
  rw [Finset.sum_comm (f := fun i j => (covZ i j - covD i j) *
    ∫ z, partial₂ Q i j (interpolate t z) ∂(gaussianPair covZ covD)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, ← mul_assoc, c1, c2, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hsym j k, hsymD j k]; ring
lemma partial₂_eq {m : ℕ} {Q : RVec m → ℝ} (hQ : ContDiff ℝ 2 Q) (i j : Fin m) (x : RVec m) :
    partial₂ Q i j x = fderiv ℝ (fderiv ℝ Q) x (Pi.single i 1) (Pi.single j 1) := by
  unfold partial₂ coordDeriv
  have hd : Differentiable ℝ (fderiv ℝ Q) :=
    (hQ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  rw [fderiv_clm_apply (hd x) (differentiableAt_const _)]
  simp
theorem lemma_4_1_core {m : ℕ} (covZ covD : Matrix (Fin m) (Fin m) ℝ)
    (hZ : covZ.PosSemidef) (hD : covD.PosSemidef)
    (Q : RVec m → ℝ) (hQ : ContDiff ℝ (⊤ : ℕ∞) Q)
    (hbounded : ∀ k : ℕ, 0 < k → ∀ v : Fin k → Fin m,
      ∃ B : ℝ, ∀ x : RVec m,
        |(iteratedFDeriv ℝ k Q x) (fun j => Pi.single (v j) 1)| ≤ B)
    (t : ℝ) (ht : 0 < t ∧ t < 1) :
    HasDerivAt (fun u : ℝ => ∫ z, Q (interpolate u z) ∂(gaussianPair covZ covD))
      ((1:ℝ)/2 * ∑ i, ∑ j, (covZ i j - covD i j) *
        (∫ z, partial₂ Q i j (interpolate t z) ∂(gaussianPair covZ covD))) t := by
  have hQ2 : ContDiff ℝ 2 Q := hQ.of_le (WithTop.coe_le_coe.2 (le_top : (2:ℕ∞) ≤ ⊤))
  choose B1 hB1 using fun i : Fin m => hbounded 1 one_pos (fun _ => i)
  choose B2 hB2 using fun p : Fin m × Fin m => hbounded 2 two_pos ![p.1, p.2]
  refine smart_path covZ covD hZ hD Q hQ2 (∑ i, |B1 i|) (∑ p, |B2 p|) (fun i x => ?_)
    (fun i j x => ?_) t ht
  · have h := hB1 i x
    rw [iteratedFDeriv_one_apply] at h
    exact h.trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |B1 i|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
  · have h := hB2 (i, j) x
    rw [iteratedFDeriv_two_apply] at h
    rw [partial₂_eq hQ2]
    exact h.trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun p => |B2 p|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ (i, j))))
lemma npdf_eq (x : ℝ) :
    gaussianPDFReal 0 1 x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
  simp [gaussianPDFReal]
lemma Phi_eq (x : ℝ) :
    cdf (gaussianReal 0 1) x = ∫ t in Set.Iic x, gaussianPDFReal 0 1 t := by
  rw [cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic
      (fun t _ => gaussianPDFReal_nonneg _ _ _))]
lemma npdf_cont : Continuous (gaussianPDFReal 0 1) := by
  rw [gaussianPDFReal_def]; fun_prop
lemma Phi_deriv (x : ℝ) :
    HasDerivAt (fun x => cdf (gaussianReal 0 1) x) (gaussianPDFReal 0 1 x) x := by
  have hint : ∀ y : ℝ, IntegrableOn (gaussianPDFReal 0 1) (Set.Iic y) :=
    fun y => (integrable_gaussianPDFReal 0 1).integrableOn
  have heq : (fun x => cdf (gaussianReal 0 1) x) =
      fun y => (∫ t in Set.Iic 0, gaussianPDFReal 0 1 t) +
        ∫ t in (0:ℝ)..y, gaussianPDFReal 0 1 t := by
    funext y
    rw [Phi_eq, ← intervalIntegral.integral_Iic_sub_Iic (hint 0) (hint y)]
    ring
  rw [heq]
  exact ((npdf_cont.integral_hasStrictDerivAt 0 x).hasDerivAt).const_add _
lemma npdf_deriv (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  have hin : HasDerivAt (fun y : ℝ => -y ^ 2 / 2) (-x) x := by
    have := (hasDerivAt_pow 2 x).const_mul (-1/2 : ℝ)
    have e : (fun y : ℝ => -y ^ 2 / 2) = fun y => (-1/2 : ℝ) * y ^ 2 := funext fun y => by ring
    rw [e]; refine this.congr_deriv ?_; norm_num; ring
  have h := hin.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹
  rw [show gaussianPDFReal 0 1 = fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)
    from funext npdf_eq]
  refine h.congr_deriv ?_
  ring
lemma inv_sqrt_two_pi_le : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 / 2 := by
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have : (2:ℝ) ≤ Real.sqrt (2 * Real.pi) := by
    rw [← h4]; exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_three])
  rw [one_div]
  exact inv_anti₀ (by norm_num) this
lemma npdf_le (x : ℝ) : gaussianPDFReal 0 1 x ≤ 1 / 2 := by
  rw [npdf_eq]
  have h1 : Real.exp (-x ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg x])
  have h0 : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) ≤ (Real.sqrt (2 * Real.pi))⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left h1 h0
    _ ≤ 1 / 2 := by rw [mul_one]; exact inv_sqrt_two_pi_le
lemma abs_mul_npdf_le (x : ℝ) : |x * gaussianPDFReal 0 1 x| ≤ 1 / 2 := by
  rw [npdf_eq, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)),
    abs_of_pos (Real.exp_pos _)]
  have hexp : Real.exp (-x ^ 2 / 2) = (Real.exp (x ^ 2 / 2))⁻¹ := by
    rw [← Real.exp_neg]; ring_nf
  have he := Real.add_one_le_exp (x ^ 2 / 2)
  have hpos := Real.exp_pos (x ^ 2 / 2)
  have hx : |x| * Real.exp (-x ^ 2 / 2) ≤ 1 := by
    rw [hexp, ← div_eq_mul_inv, div_le_one hpos]
    nlinarith [sq_abs x, sq_nonneg (|x| - 1)]
  have h0 : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  calc |x| * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2))
      = (Real.sqrt (2 * Real.pi))⁻¹ * (|x| * Real.exp (-x ^ 2 / 2)) := by ring
    _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * 1 := mul_le_mul_of_nonneg_left hx h0
    _ ≤ 1 / 2 := by rw [mul_one]; exact inv_sqrt_two_pi_le
noncomputable def hd1 (a δ t : ℝ) : ℝ :=
  2 * gaussianPDFReal 0 1 ((a + Real.sqrt (1 - δ ^ 2) * t) / δ) * (Real.sqrt (1 - δ ^ 2) / δ)
noncomputable def hd2 (a δ t : ℝ) : ℝ :=
  2 * (-((a + Real.sqrt (1 - δ ^ 2) * t) / δ) *
    gaussianPDFReal 0 1 ((a + Real.sqrt (1 - δ ^ 2) * t) / δ)) *
    (Real.sqrt (1 - δ ^ 2) / δ) * (Real.sqrt (1 - δ ^ 2) / δ)
lemma inner_hasDerivAt (a δ t : ℝ) :
    HasDerivAt (fun t => (a + Real.sqrt (1 - δ ^ 2) * t) / δ) (Real.sqrt (1 - δ ^ 2) / δ) t := by
  have h := (((hasDerivAt_id t).const_mul (Real.sqrt (1 - δ ^ 2))).const_add a).div_const δ
  simpa using h
lemma smoothSign_hasDerivAt (a δ t : ℝ) : HasDerivAt (smoothSign a δ) (hd1 a δ t) t := by
  unfold smoothSign hd1
  have h := (((Phi_deriv _).comp t (inner_hasDerivAt a δ t)).const_mul 2).sub_const 1
  refine h.congr_deriv ?_
  ring
lemma hd1_hasDerivAt (a δ t : ℝ) : HasDerivAt (hd1 a δ) (hd2 a δ t) t := by
  unfold hd1 hd2
  have h := (((npdf_deriv _).comp t (inner_hasDerivAt a δ t)).const_mul 2).mul_const
    (Real.sqrt (1 - δ ^ 2) / δ)
  refine h.congr_deriv ?_
  ring
lemma smoothSign_contDiff (a δ : ℝ) : ContDiff ℝ 2 (smoothSign a δ) := by
  have hderiv : deriv (smoothSign a δ) = hd1 a δ :=
    funext fun t => (smoothSign_hasDerivAt a δ t).deriv
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun t => (smoothSign_hasDerivAt a δ t).differentiableAt, by simp, ?_⟩
  rw [hderiv]
  unfold hd1
  simp only [npdf_eq]
  fun_prop
lemma sqrt_one_sub_le (δ : ℝ) : Real.sqrt (1 - δ ^ 2) ≤ 1 := by
  simpa using Real.sqrt_le_sqrt (show 1 - δ ^ 2 ≤ 1 by nlinarith [sq_nonneg δ])
lemma abs_hd1_le (a δ t : ℝ) (hδ : 0 < δ) : |hd1 a δ t| ≤ 1 / δ := by
  unfold hd1
  have hs0 := Real.sqrt_nonneg (1 - δ ^ 2)
  have hs1 := sqrt_one_sub_le δ
  have hp0 := gaussianPDFReal_nonneg 0 1 ((a + Real.sqrt (1 - δ ^ 2) * t) / δ)
  have hp1 := npdf_le ((a + Real.sqrt (1 - δ ^ 2) * t) / δ)
  rw [abs_of_nonneg (by positivity)]
  rw [mul_div_assoc', div_le_div_iff_of_pos_right hδ]
  nlinarith [mul_le_mul hp1 hs1 hs0 (by norm_num : (0:ℝ) ≤ 1 / 2)]
lemma abs_hd2_le (a δ t : ℝ) (hδ : 0 < δ) : |hd2 a δ t| ≤ 1 / δ ^ 2 := by
  unfold hd2
  have hs0 := Real.sqrt_nonneg (1 - δ ^ 2)
  have hs1 := sqrt_one_sub_le δ
  have hb := abs_mul_npdf_le ((a + Real.sqrt (1 - δ ^ 2) * t) / δ)
  rw [abs_mul, abs_mul, abs_mul, neg_mul, abs_neg, abs_div, abs_of_nonneg hs0, abs_of_pos hδ]
  set u := (a + Real.sqrt (1 - δ ^ 2) * t) / δ
  have hsd : Real.sqrt (1 - δ ^ 2) / δ ≤ 1 / δ := div_le_div_of_nonneg_right hs1 hδ.le
  have hsd0 : 0 ≤ Real.sqrt (1 - δ ^ 2) / δ := by positivity
  calc |2| * |u * gaussianPDFReal 0 1 u| * (Real.sqrt (1 - δ ^ 2) / δ) *
        (Real.sqrt (1 - δ ^ 2) / δ)
      ≤ 2 * (1 / 2) * (1 / δ) * (1 / δ) := by
        rw [abs_two]
        gcongr
    _ = 1 / δ ^ 2 := by field_simp
lemma abs_smoothSign_le (a δ t : ℝ) : |smoothSign a δ t| ≤ 1 := by
  unfold smoothSign
  have h0 := cdf_nonneg (gaussianReal 0 1) ((a + Real.sqrt (1 - δ ^ 2) * t) / δ)
  have h1 := cdf_le_one (gaussianReal 0 1) ((a + Real.sqrt (1 - δ ^ 2) * t) / δ)
  rw [abs_le]; constructor <;> linarith
lemma hasDerivAt_update_comp {m : ℕ} (G : RVec m → ℝ) (hG : Differentiable ℝ G) (x : RVec m)
    (i : Fin m) (y : ℝ) :
    HasDerivAt (fun y => G (Function.update x i y)) (coordDeriv G i (Function.update x i y)) y :=
  (hG _).hasFDerivAt.comp_hasDerivAt y (hasDerivAt_update x i y)
lemma coordDeriv_eq_of_hasDerivAt {m : ℕ} (G : RVec m → ℝ) (hG : Differentiable ℝ G)
    (x : RVec m) (i : Fin m) {d : ℝ}
    (h : HasDerivAt (fun y => G (Function.update x i y)) d (x i)) : coordDeriv G i x = d := by
  have := (hasDerivAt_update_comp G hG x i (x i)).unique h
  simpa using this
lemma smoothSigns_update {m : ℕ} (a : RVec m) (δ : ℝ) (x : RVec m) (j : Fin m) (y : ℝ) :
    smoothSigns a δ (Function.update x j y) =
      Function.update (smoothSigns a δ x) j (smoothSign (a j) δ y) := by
  funext k
  by_cases h : k = j
  · subst h; simp [smoothSigns]
  · simp [smoothSigns, Function.update_of_ne h]
lemma smoothSigns_contDiff {m : ℕ} (a : RVec m) (δ : ℝ) : ContDiff ℝ 2 (smoothSigns a δ) :=
  contDiff_pi.2 fun i => (smoothSign_contDiff (a i) δ).comp (contDiff_apply ℝ ℝ i)
lemma hd1_differentiable (a δ : ℝ) : Differentiable ℝ (hd1 a δ) :=
  fun t => (hd1_hasDerivAt a δ t).differentiableAt
lemma coordDeriv_FH {m : ℕ} (F : RVec m → ℝ) (hF : ContDiff ℝ 2 F) (a : RVec m) (δ : ℝ)
    (i : Fin m) (x : RVec m) :
    coordDeriv (fun x => F (smoothSigns a δ x)) i x =
      hd1 (a i) δ (x i) * coordDeriv F i (smoothSigns a δ x) := by
  have hFd : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hQd : Differentiable ℝ (fun x => F (smoothSigns a δ x)) :=
    hFd.comp ((smoothSigns_contDiff a δ).differentiable (by norm_num))
  refine coordDeriv_eq_of_hasDerivAt _ hQd x i ?_
  have h := (hasDerivAt_update_comp F hFd (smoothSigns a δ x) i
    (smoothSign (a i) δ (x i))).comp (x i) (smoothSign_hasDerivAt (a i) δ (x i))
  have e : (fun y => F (smoothSigns a δ (Function.update x i y))) =
      (fun w => F (Function.update (smoothSigns a δ x) i w)) ∘ smoothSign (a i) δ := by
    funext y; simp only [Function.comp_def, smoothSigns_update]
  rw [e]
  refine h.congr_deriv ?_
  rw [show smoothSign (a i) δ (x i) = smoothSigns a δ x i from rfl, Function.update_eq_self,
    mul_comm]
lemma coordDeriv_FH_fun {m : ℕ} (F : RVec m → ℝ) (hF : ContDiff ℝ 2 F) (a : RVec m) (δ : ℝ)
    (i : Fin m) :
    coordDeriv (fun x => F (smoothSigns a δ x)) i =
      fun x => hd1 (a i) δ (x i) * coordDeriv F i (smoothSigns a δ x) :=
  funext (coordDeriv_FH F hF a δ i)
lemma diffG {m : ℕ} (F : RVec m → ℝ) (hF : ContDiff ℝ 2 F) (a : RVec m) (δ : ℝ) (i : Fin m) :
    Differentiable ℝ (fun x : RVec m => hd1 (a i) δ (x i) * coordDeriv F i (smoothSigns a δ x)) :=
  ((hd1_differentiable (a i) δ).comp (differentiable_apply i)).mul
    (((c1_of_c2 hF i).differentiable (by norm_num)).comp
      ((smoothSigns_contDiff a δ).differentiable (by norm_num)))
lemma partial₂_FH_ne {m : ℕ} (F : RVec m → ℝ) (hF : ContDiff ℝ 2 F) (a : RVec m) (δ : ℝ)
    (i j : Fin m) (hij : j ≠ i) (x : RVec m) :
    partial₂ (fun x => F (smoothSigns a δ x)) j i x =
      hd1 (a i) δ (x i) * hd1 (a j) δ (x j) * partial₂ F j i (smoothSigns a δ x) := by
  have hc1 := c1_of_c2 hF i
  unfold partial₂
  rw [coordDeriv_FH_fun F hF a δ i]
  refine coordDeriv_eq_of_hasDerivAt _ (diffG F hF a δ i) x j ?_
  have h := ((hasDerivAt_update_comp (coordDeriv F i) (hc1.differentiable (by norm_num))
    (smoothSigns a δ x) j (smoothSign (a j) δ (x j))).comp (x j)
    (smoothSign_hasDerivAt (a j) δ (x j))).const_mul (hd1 (a i) δ (x i))
  have e : (fun y => hd1 (a i) δ (Function.update x j y i) *
      coordDeriv F i (smoothSigns a δ (Function.update x j y))) =
      fun y => hd1 (a i) δ (x i) *
        ((fun w => coordDeriv F i (Function.update (smoothSigns a δ x) j w)) ∘
          smoothSign (a j) δ) y := by
    funext y
    simp only [Function.comp_def, smoothSigns_update, Function.update_of_ne (Ne.symm hij)]
  rw [e]
  refine h.congr_deriv ?_
  rw [show smoothSign (a j) δ (x j) = smoothSigns a δ x j from rfl, Function.update_eq_self]
  ring
lemma partial₂_FH_eq {m : ℕ} (F : RVec m → ℝ) (hF : ContDiff ℝ 2 F) (a : RVec m) (δ : ℝ)
    (i : Fin m) (x : RVec m) :
    partial₂ (fun x => F (smoothSigns a δ x)) i i x =
      hd2 (a i) δ (x i) * coordDeriv F i (smoothSigns a δ x) +
        hd1 (a i) δ (x i) * (partial₂ F i i (smoothSigns a δ x) * hd1 (a i) δ (x i)) := by
  have hc1 := c1_of_c2 hF i
  unfold partial₂
  rw [coordDeriv_FH_fun F hF a δ i]
  refine coordDeriv_eq_of_hasDerivAt _ (diffG F hF a δ i) x i ?_
  have h := (hd1_hasDerivAt (a i) δ (x i)).mul
    ((hasDerivAt_update_comp (coordDeriv F i) (hc1.differentiable (by norm_num))
      (smoothSigns a δ x) i (smoothSign (a i) δ (x i))).comp (x i)
      (smoothSign_hasDerivAt (a i) δ (x i)))
  have e : (fun y => hd1 (a i) δ (Function.update x i y i) *
      coordDeriv F i (smoothSigns a δ (Function.update x i y))) =
      fun y => hd1 (a i) δ y *
        ((fun w => coordDeriv F i (Function.update (smoothSigns a δ x) i w)) ∘
          smoothSign (a i) δ) y := by
    funext y
    simp only [Function.comp_def, smoothSigns_update, Function.update_self]
  rw [e]
  refine h.congr_deriv ?_
  simp only [Function.comp_apply]
  rw [show smoothSign (a i) δ (x i) = smoothSigns a δ x i from rfl, Function.update_eq_self]
lemma smoothSigns_mem_cube {m : ℕ} (a : RVec m) (δ : ℝ) (x : RVec m) :
    smoothSigns a δ x ∈ cube m := fun _ => abs_smoothSign_le _ _ _
lemma cube_compact (m : ℕ) : IsCompact (cube m) := by
  have : cube m = Set.pi Set.univ (fun _ : Fin m => Set.Icc (-1 : ℝ) 1) := by
    ext x; simp only [cube, Set.mem_setOf_eq, Set.mem_univ_pi, Set.mem_Icc, abs_le]
  rw [this]
  exact isCompact_univ_pi fun _ => isCompact_Icc
lemma bound_on_cube {m : ℕ} (f : RVec m → ℝ) (hf : Continuous f) :
    ∃ M, ∀ y ∈ cube m, |f y| ≤ M := by
  obtain ⟨C, hC⟩ := (cube_compact m).exists_bound_of_continuousOn hf.continuousOn
  exact ⟨C, fun y hy => by simpa [Real.norm_eq_abs] using hC y hy⟩
theorem lemma_6_5_core {m : ℕ} (F : RVec m → ℝ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (K : ℝ)
    (hhess : ∀ x ∈ cube m, hessianL1 F x ≤ K)
    (cov : Matrix (Fin m) (Fin m) ℝ) (hcov : cov.PosSemidef)
    (hdiag : ∀ i, cov i i = 1) (β : ℝ) (hβ : 0 ≤ β)
    (hoff : ∀ i j, i ≠ j → |cov i j| ≤ β)
    (a : RVec m) (δ : ℝ) (hδ : 0 < δ ∧ δ ≤ (1:ℝ)/2) :
    |(∫ z, F (smoothSigns a δ (interpolate 1 z)) ∂(gaussianPair 1 cov)) -
      (∫ z, F (smoothSigns a δ (interpolate ((1:ℝ)/2) z)) ∂(gaussianPair 1 cov))|
      ≤ β*K/(4*δ^2) := by
  have hδ0 := hδ.1
  have hF2 : ContDiff ℝ 2 F := hF.of_le (WithTop.coe_le_coe.2 (le_top : (2:ℕ∞) ≤ ⊤))
  have hQ2 : ContDiff ℝ 2 (fun x => F (smoothSigns a δ x)) :=
    hF2.comp (smoothSigns_contDiff a δ)
  have hH : Continuous (smoothSigns a δ) := (smoothSigns_contDiff a δ).continuous
  have hci : ∀ u, Continuous (fun z : RVec m × RVec m => interpolate u z) := fun u => by
    unfold interpolate; fun_prop
  choose M1 hM1 using fun i : Fin m => bound_on_cube (coordDeriv F i) (c1_of_c2 hF2 i).continuous
  choose M2 hM2 using fun p : Fin m × Fin m =>
    bound_on_cube (partial₂ F p.1 p.2) (continuous_partial₂ hF2 p.1 p.2)
  have hA1 : ∀ i y, y ∈ cube m → |coordDeriv F i y| ≤ ∑ k, |M1 k| := fun i y hy =>
    (hM1 i y hy).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun k => |M1 k|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
  have hA2 : ∀ i j y, y ∈ cube m → |partial₂ F i j y| ≤ ∑ p, |M2 p| := fun i j y hy =>
    (hM2 (i, j) y hy).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun p => |M2 p|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ (i, j))))
  have hA1n : 0 ≤ ∑ k, |M1 k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hA2n : 0 ≤ ∑ p, |M2 p| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hcube := smoothSigns_mem_cube a δ
  have h1 : ∀ i x, |coordDeriv (fun x => F (smoothSigns a δ x)) i x| ≤
      1 / δ * ∑ k, |M1 k| := fun i x => by
    rw [coordDeriv_FH F hF2 a δ i x, abs_mul]
    exact mul_le_mul (abs_hd1_le _ _ _ hδ0) (hA1 i _ (hcube x)) (abs_nonneg _) (by positivity)
  have h2 : ∀ i j x, |partial₂ (fun x => F (smoothSigns a δ x)) i j x| ≤
      1 / δ ^ 2 * ∑ k, |M1 k| + 1 / δ * ((∑ p, |M2 p|) * (1 / δ)) := fun i j x => by
    by_cases hij : i = j
    · subst hij
      rw [partial₂_FH_eq F hF2 a δ i x]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        exact mul_le_mul (abs_hd2_le _ _ _ hδ0) (hA1 i _ (hcube x)) (abs_nonneg _) (by positivity)
      · rw [abs_mul, abs_mul]
        exact mul_le_mul (abs_hd1_le _ _ _ hδ0) (mul_le_mul (hA2 i i _ (hcube x))
          (abs_hd1_le _ _ _ hδ0) (abs_nonneg _) hA2n) (by positivity) (by positivity)
    · rw [partial₂_FH_ne F hF2 a δ j i hij x, abs_mul, abs_mul]
      have e1 := abs_hd1_le (a j) δ (x j) hδ0
      have e2 := abs_hd1_le (a i) δ (x i) hδ0
      have e3 := hA2 i j _ (hcube x)
      have : 0 ≤ 1 / δ ^ 2 * ∑ k, |M1 k| := by positivity
      calc |hd1 (a j) δ (x j)| * |hd1 (a i) δ (x i)| * |partial₂ F i j (smoothSigns a δ x)|
          ≤ 1 / δ * (1 / δ) * ∑ p, |M2 p| := by gcongr
        _ ≤ 1 / δ ^ 2 * ∑ k, |M1 k| + 1 / δ * ((∑ p, |M2 p|) * (1 / δ)) := by
          nlinarith
  obtain ⟨M0, hM0⟩ := bound_on_cube F hF2.continuous
  have hqc : Continuous (fun u => ∫ z, F (smoothSigns a δ (interpolate u z))
      ∂(gaussianPair 1 cov)) := by
    refine continuous_of_dominated (bound := fun _ => M0) (fun u => ?_) (fun u => ?_)
      (integrable_const _) ?_
    · exact (hQ2.continuous.comp (hci u)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs]; exact hM0 _ (hcube _)
    · exact Filter.Eventually.of_forall fun z => hQ2.continuous.comp (by
        unfold interpolate; fun_prop)
  obtain ⟨c, hc, hcq⟩ := exists_hasDerivAt_eq_slope
    (fun u => ∫ z, F (smoothSigns a δ (interpolate u z)) ∂(gaussianPair 1 cov))
    (fun t => (1:ℝ)/2 * ∑ i, ∑ j, ((1 : Matrix (Fin m) (Fin m) ℝ) i j - cov i j) *
      (∫ z, partial₂ (fun x => F (smoothSigns a δ x)) i j (interpolate t z)
        ∂(gaussianPair 1 cov)))
    (by norm_num : (1:ℝ)/2 < 1) hqc.continuousOn
    (fun t ht => smart_path 1 cov Matrix.PosSemidef.one hcov _ hQ2 _ _ h1 h2 t
      ⟨by linarith [ht.1], ht.2⟩)
  have hT : ∀ i j, |((1 : Matrix (Fin m) (Fin m) ℝ) i j - cov i j) *
      ∫ z, partial₂ (fun x => F (smoothSigns a δ x)) i j (interpolate c z) ∂(gaussianPair 1 cov)|
      ≤ β / δ ^ 2 * ∫ z, |partial₂ F i j (smoothSigns a δ (interpolate c z))|
        ∂(gaussianPair 1 cov) := by
    intro i j
    have hI0 : 0 ≤ ∫ z, |partial₂ F i j (smoothSigns a δ (interpolate c z))|
        ∂(gaussianPair 1 cov) := integral_nonneg fun _ => abs_nonneg _
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply_eq, hdiag, sub_self, zero_mul, abs_zero]
      positivity
    · rw [Matrix.one_apply_ne hij, zero_sub, abs_mul, abs_neg]
      have hPint : Integrable (fun z => |partial₂ F i j (smoothSigns a δ (interpolate c z))|)
          (gaussianPair 1 cov) :=
        integrable_bdd 1 cov _ ((continuous_partial₂ hF2 i j).comp (hH.comp (hci c))).abs
          (∑ p, |M2 p|) fun z => by rw [abs_abs]; exact hA2 i j _ (hcube _)
      have hQint : Integrable (fun z => partial₂ (fun x => F (smoothSigns a δ x)) i j
          (interpolate c z)) (gaussianPair 1 cov) :=
        integrable_bdd 1 cov _ ((continuous_partial₂ hQ2 i j).comp (hci c)) _ fun z => h2 i j _
      have h3 : |∫ z, partial₂ (fun x => F (smoothSigns a δ x)) i j (interpolate c z)
          ∂(gaussianPair 1 cov)| ≤ 1 / δ ^ 2 * ∫ z,
            |partial₂ F i j (smoothSigns a δ (interpolate c z))| ∂(gaussianPair 1 cov) := by
        refine (abs_integral_le_integral_abs).trans ?_
        rw [← integral_const_mul]
        refine integral_mono hQint.abs (hPint.const_mul _) fun z => ?_
        simp only []
        rw [partial₂_FH_ne F hF2 a δ j i hij, abs_mul, abs_mul]
        have e1 := abs_hd1_le (a j) δ (interpolate c z j) hδ0
        have e2 := abs_hd1_le (a i) δ (interpolate c z i) hδ0
        calc |hd1 (a j) δ (interpolate c z j)| * |hd1 (a i) δ (interpolate c z i)| *
              |partial₂ F i j (smoothSigns a δ (interpolate c z))|
            ≤ 1 / δ * (1 / δ) * |partial₂ F i j (smoothSigns a δ (interpolate c z))| := by
              gcongr
          _ = 1 / δ ^ 2 * |partial₂ F i j (smoothSigns a δ (interpolate c z))| := by ring
      calc |cov i j| * |∫ z, partial₂ (fun x => F (smoothSigns a δ x)) i j (interpolate c z)
            ∂(gaussianPair 1 cov)|
          ≤ β * (1 / δ ^ 2 * ∫ z, |partial₂ F i j (smoothSigns a δ (interpolate c z))|
            ∂(gaussianPair 1 cov)) := mul_le_mul (hoff i j hij) h3 (abs_nonneg _) hβ
        _ = β / δ ^ 2 * ∫ z, |partial₂ F i j (smoothSigns a δ (interpolate c z))|
            ∂(gaussianPair 1 cov) := by ring
  have hPint' : ∀ i j, Integrable (fun z => |partial₂ F i j (smoothSigns a δ (interpolate c z))|)
      (gaussianPair 1 cov) := fun i j =>
    integrable_bdd 1 cov _ ((continuous_partial₂ hF2 i j).comp (hH.comp (hci c))).abs
      (∑ p, |M2 p|) fun z => by rw [abs_abs]; exact hA2 i j _ (hcube _)
  have hsum : ∑ i, ∑ j, ∫ z, |partial₂ F i j (smoothSigns a δ (interpolate c z))|
      ∂(gaussianPair 1 cov) ≤ K := by
    have e : ∫ z, ∑ i, ∑ j, |partial₂ F i j (smoothSigns a δ (interpolate c z))|
        ∂(gaussianPair 1 cov) = ∑ i, ∑ j, ∫ z,
          |partial₂ F i j (smoothSigns a δ (interpolate c z))| ∂(gaussianPair 1 cov) :=
      (integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hPint' i j)).trans
        (Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hPint' i j)
    rw [← e]
    calc ∫ z, ∑ i, ∑ j, |partial₂ F i j (smoothSigns a δ (interpolate c z))|
          ∂(gaussianPair 1 cov) ≤ ∫ _z, K ∂(gaussianPair 1 cov) :=
          integral_mono (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
            hPint' i j) (integrable_const K) fun z => hhess _ (hcube _)
      _ = K := by simp
  have hbound : |(1:ℝ)/2 * ∑ i, ∑ j, ((1 : Matrix (Fin m) (Fin m) ℝ) i j - cov i j) *
      (∫ z, partial₂ (fun x => F (smoothSigns a δ x)) i j (interpolate c z)
        ∂(gaussianPair 1 cov))| ≤ β * K / (2 * δ ^ 2) := by
    calc _ = 1 / 2 * |∑ i, ∑ j, ((1 : Matrix (Fin m) (Fin m) ℝ) i j - cov i j) *
          (∫ z, partial₂ (fun x => F (smoothSigns a δ x)) i j (interpolate c z)
            ∂(gaussianPair 1 cov))| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
      _ ≤ 1 / 2 * ∑ i, ∑ j, β / δ ^ 2 * ∫ z,
            |partial₂ F i j (smoothSigns a δ (interpolate c z))| ∂(gaussianPair 1 cov) := by
          gcongr
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hT i j)
      _ = 1 / 2 * (β / δ ^ 2) * ∑ i, ∑ j, ∫ z,
            |partial₂ F i j (smoothSigns a δ (interpolate c z))| ∂(gaussianPair 1 cov) := by
          simp_rw [← Finset.mul_sum]; ring
      _ ≤ 1 / 2 * (β / δ ^ 2) * K := by gcongr
      _ = β * K / (2 * δ ^ 2) := by field_simp
  have hfin : (∫ z, F (smoothSigns a δ (interpolate 1 z)) ∂(gaussianPair 1 cov)) -
      (∫ z, F (smoothSigns a δ (interpolate ((1:ℝ)/2) z)) ∂(gaussianPair 1 cov)) =
      ((1:ℝ)/2 * ∑ i, ∑ j, ((1 : Matrix (Fin m) (Fin m) ℝ) i j - cov i j) *
        (∫ z, partial₂ (fun x => F (smoothSigns a δ x)) i j (interpolate c z)
          ∂(gaussianPair 1 cov))) * (1 - 1 / 2) := by
    rw [hcq, div_mul_cancel₀ _ (by norm_num : (1:ℝ) - 1 / 2 ≠ 0)]
  rw [hfin, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 - 1 / 2)]
  calc _ ≤ β * K / (2 * δ ^ 2) * (1 - 1 / 2) :=
        mul_le_mul_of_nonneg_right hbound (by norm_num)
    _ = β * K / (4 * δ ^ 2) := by field_simp; ring
end BQPNotInIP.OracleSep.SP
open BQPNotInIP.OracleSep
theorem solution {m : ℕ} (hm : 0 < m) (F : RVec m → ℝ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hc : ConvexOn ℝ Set.univ F)
    (L K : ℝ) (hgrad : ∀ x ∈ cube m, gradientL1 F x ≤ L)
    (hhess : ∀ x ∈ cube m, hessianL1 F x ≤ K) (hL : L ≤ m)
    (cov : Matrix (Fin m) (Fin m) ℝ) (hcov : cov.PosSemidef)
    (hdiag : ∀ i, cov i i = 1) (β : ℝ) (hβ : 0 ≤ β)
    (hoff : ∀ i j, i ≠ j → |cov i j| ≤ β)
    (a : RVec m) (δ : ℝ) (hδ : 0 < δ ∧ δ ≤ (1:ℝ)/2) :
    |(∫ z, F (smoothSigns a δ (interpolate 1 z)) ∂(gaussianPair 1 cov)) -
      (∫ z, F (smoothSigns a δ (interpolate ((1:ℝ)/2) z)) ∂(gaussianPair 1 cov))|
      ≤ β*K/(4*δ^2) :=
  BQPNotInIP.OracleSep.SP.lemma_6_5_core F hF K hhess cov hcov hdiag β hβ hoff a δ hδ

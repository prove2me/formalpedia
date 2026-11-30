-- Prove2me | solution 1 for FoundationsML.MultiClass.gaussian_complexity_multiclass_structural_lemma
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:51:59.191468+00:00
-- url     : https://prove2.me/submissions/e1656cbb-afab-4a4d-890e-8b94da6dc064

import Mathlib
import Theorems.hex_81.hex_bb.Thm_HighDimProb_RandomProcesses_sudakov_fernique_finite_dim

open MeasureTheory ProbabilityTheory Real

namespace LDZ1Aux

lemma second_moment : ∫ x, x * x ∂(gaussianReal 0 1) = 1 := by
  have hv := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id.aemeasurable] at hv
  have h0 : ∫ x, id x ∂(gaussianReal 0 1) = 0 := integral_id_gaussianReal
  rw [h0] at hv
  simpa [sq] using hv

lemma cov {ι : Type} [Fintype ι] [DecidableEq ι] (i j : ι) :
    ∫ v : ι → ℝ, v i * v j ∂(Measure.pi fun _ : ι => gaussianReal 0 1) =
      if i = j then 1 else 0 := by
  classical
  have e : (fun v : ι → ℝ => v i * v j) = fun v => ∏ k, (fun k (x : ℝ) =>
      (if k = i then x else 1) * (if k = j then x else 1)) k (v k) := by
    funext v
    simp only
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i, Finset.prod_ite_eq' Finset.univ j]
    simp
  have hp := integral_fintype_prod_eq_prod (𝕜 := ℝ)
    (fun k (x : ℝ) => (if k = i then x else 1) * (if k = j then x else 1))
    (μ := fun _ : ι => gaussianReal 0 1)
  rw [e, hp]
  split_ifs with hij
  · subst hij
    apply Finset.prod_eq_one
    intro k _
    by_cases hk : k = i
    · subst hk; simp only [if_true]; exact second_moment
    · simp [hk]
  · apply Finset.prod_eq_zero (Finset.mem_univ i)
    have hji : ¬ i = j := hij
    simp only [if_true, hji, if_false, mul_one]
    exact integral_id_gaussianReal

lemma isometry {ι : Type} [Fintype ι] (a : ι → ℝ) :
    ∫ v : ι → ℝ, (∑ i, a i * v i) ^ 2 ∂(Measure.pi fun _ : ι => gaussianReal 0 1) =
      ∑ i, a i ^ 2 := by
  classical
  have hint : ∀ i j : ι, Integrable (fun v : ι → ℝ => a i * a j * (v i * v j))
      (Measure.pi fun _ : ι => gaussianReal 0 1) := by
    intro i j
    apply Integrable.const_mul
    have h2 : MemLp (fun v : ι → ℝ => v i) 2 (Measure.pi fun _ : ι => gaussianReal 0 1) :=
      (memLp_id_gaussianReal 2).comp_measurePreserving (measurePreserving_eval _ i)
    have h2' : MemLp (fun v : ι → ℝ => v j) 2 (Measure.pi fun _ : ι => gaussianReal 0 1) :=
      (memLp_id_gaussianReal 2).comp_measurePreserving (measurePreserving_eval _ j)
    exact h2.integrable_mul h2'
  have e : (fun v : ι → ℝ => (∑ i, a i * v i) ^ 2) =
      fun v => ∑ i, ∑ j, a i * a j * (v i * v j) := by
    funext v; rw [sq, Finset.sum_mul_sum]; congr 1; funext i; congr 1; funext j; ring
  rw [e, integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hint i j)]
  simp_rw [integral_const_mul, cov]
  simp [sq]

lemma isGaussianProcess_linear {ι : Type} [Fintype ι] {T : Type*} (a : T → ι → ℝ) :
    IsGaussianProcess (fun t (g : ι → ℝ) => ∑ i, a t i * g i)
      (Measure.pi fun _ : ι => gaussianReal 0 1) := by
  have h1 : HasGaussianLaw (fun g : ι → ℝ => (WithLp.toLp 2 g : EuclideanSpace ℝ ι))
      (Measure.pi fun _ : ι => gaussianReal 0 1) := by
    constructor
    rw [map_pi_eq_stdGaussian]
    infer_instance
  constructor
  intro I
  let Lin : EuclideanSpace ℝ ι →ₗ[ℝ] (I → ℝ) :=
    { toFun := fun v t => ∑ i, a t i * v i
      map_add' := by intro v w; funext t; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c v; funext t; simp [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring }
  have h2 := h1.map (LinearMap.toContinuousLinearMap Lin)
  have he : (fun g : ι → ℝ => I.restrict (fun t => ∑ i, a t i * g i)) =
      ⇑(LinearMap.toContinuousLinearMap Lin) ∘
        (fun g : ι → ℝ => (WithLp.toLp 2 g : EuclideanSpace ℝ ι)) := by
    funext g; rfl
  rw [he]
  exact h2


noncomputable abbrev γn (ι : Type) [Fintype ι] : Measure (ι → ℝ) := Measure.pi fun _ : ι => gaussianReal 0 1

lemma coord_integrable (ι : Type) [Fintype ι] (i : ι) : Integrable (fun g : ι → ℝ => g i) (γn ι) :=
  ((memLp_id_gaussianReal 1).comp_measurePreserving (measurePreserving_eval _ i)).integrable le_rfl

lemma coord_mean (ι : Type) [Fintype ι] (i : ι) : ∫ g : ι → ℝ, g i ∂(γn ι) = 0 := by
  have hmp := measurePreserving_eval (μ := fun _ : ι => gaussianReal 0 1) i
  have h0 : ∫ x, id x ∂(gaussianReal 0 1) = 0 := integral_id_gaussianReal
  rw [← h0]
  conv_rhs => rw [← hmp.map_eq]
  rw [integral_map hmp.measurable.aemeasurable measurable_id.aestronglyMeasurable]
  rfl

lemma lin_integrable (ι : Type) [Fintype ι] (a : ι → ℝ) :
    Integrable (fun g : ι → ℝ => ∑ i, a i * g i) (γn ι) :=
  integrable_finsetSum _ fun i _ => (coord_integrable ι i).const_mul _

lemma lin_mean (ι : Type) [Fintype ι] (a : ι → ℝ) : ∫ g : ι → ℝ, ∑ i, a i * g i ∂(γn ι) = 0 := by
  rw [integral_finsetSum _ fun i _ => (coord_integrable ι i).const_mul _]
  simp [integral_const_mul, coord_mean]

lemma lin_continuous (ι : Type) [Fintype ι] (a : ι → ℝ) : Continuous (fun g : ι → ℝ => ∑ i, a i * g i) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)

lemma sup_integrable {ι : Type} [Fintype ι] {T : Type} [Fintype T] [Nonempty T] (h : T → (ι → ℝ) → ℝ)
    (hc : ∀ t, Continuous (h t)) (hi : ∀ t, Integrable (h t) (γn ι)) :
    Integrable (fun g => Finset.univ.sup' Finset.univ_nonempty (fun t => h t g)) (γn ι) := by
  refine Integrable.mono' (integrable_finsetSum Finset.univ fun t _ => (hi t).abs) ?_ ?_
  · exact (Continuous.finset_sup'_apply Finset.univ_nonempty fun t _ => hc t).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun g => ?_
    rw [Real.norm_eq_abs, abs_le]
    obtain ⟨t0⟩ := (inferInstance : Nonempty T)
    constructor
    · have h1 : h t0 g ≤ Finset.univ.sup' Finset.univ_nonempty (fun t => h t g) :=
        Finset.le_sup' (fun t => h t g) (Finset.mem_univ t0)
      have h2 : |h t0 g| ≤ ∑ t, |h t g| :=
        Finset.single_le_sum (f := fun t => |h t g|) (fun t _ => abs_nonneg _) (Finset.mem_univ t0)
      have := neg_abs_le (h t0 g)
      linarith
    · apply Finset.sup'_le
      intro t _
      exact (le_abs_self _).trans
        (Finset.single_le_sum (f := fun t => |h t g|) (fun t _ => abs_nonneg _) (Finset.mem_univ t))

end LDZ1Aux

open LDZ1Aux

theorem solution {X T : Type} [Fintype T] [Nonempty T] (n c : ℕ) (x : Fin n → X)
    (h : T → X → Fin c → ℝ) (f : Fin n → (Fin c → ℝ) → ℝ) (r : Fin n → Fin c) (L1 L2 : ℝ)
    (hL1 : 0 ≤ L1) (hL2 : 0 ≤ L2)
    (hf : ∀ i u v, |f i u - f i v| ≤ L1 * Real.sqrt (∑ j, (u j - v j) ^ 2) + L2 * |u (r i) - v (r i)|) :
    ∫ ω, Finset.univ.sup' Finset.univ_nonempty
        (fun t => ∑ i, ω (Sum.inl i) * f i (h t (x i)))
        ∂(Measure.pi fun _ : Fin n ⊕ (Fin n × Fin c) => gaussianReal 0 1) ≤
      Real.sqrt 2 * L1 * ∫ ω, Finset.univ.sup' Finset.univ_nonempty
        (fun t => ∑ i, ∑ j, ω (Sum.inr (i, j)) * h t (x i) j)
        ∂(Measure.pi fun _ : Fin n ⊕ (Fin n × Fin c) => gaussianReal 0 1) +
      Real.sqrt 2 * L2 * ∫ ω, Finset.univ.sup' Finset.univ_nonempty
        (fun t => ∑ i, ω (Sum.inl i) * h t (x i) (r i))
        ∂(Measure.pi fun _ : Fin n ⊕ (Fin n × Fin c) => gaussianReal 0 1) := by
  change ∫ ω, _ ∂(γn (Fin n ⊕ (Fin n × Fin c))) ≤ Real.sqrt 2 * L1 * ∫ ω, _ ∂(γn (Fin n ⊕ (Fin n × Fin c))) + Real.sqrt 2 * L2 * ∫ ω, _ ∂(γn (Fin n ⊕ (Fin n × Fin c)))
  let a1 : T → (Fin n ⊕ (Fin n × Fin c)) → ℝ := fun t a => Sum.elim (fun i => f i (h t (x i))) (fun _ => 0) a
  let a2 : T → (Fin n ⊕ (Fin n × Fin c)) → ℝ := fun t a => Sum.elim (fun i => Real.sqrt 2 * L2 * h t (x i) (r i))
    (fun p => Real.sqrt 2 * L1 * h t (x p.1) p.2) a
  let Z1 : T → ((Fin n ⊕ (Fin n × Fin c)) → ℝ) → ℝ := fun t ω => ∑ a, a1 t a * ω a
  let Z2 : T → ((Fin n ⊕ (Fin n × Fin c)) → ℝ) → ℝ := fun t ω => ∑ a, a2 t a * ω a
  let A : T → ((Fin n ⊕ (Fin n × Fin c)) → ℝ) → ℝ := fun t ω => ∑ i, ∑ j, ω (Sum.inr (i, j)) * h t (x i) j
  let B : T → ((Fin n ⊕ (Fin n × Fin c)) → ℝ) → ℝ := fun t ω => ∑ i, ω (Sum.inl i) * h t (x i) (r i)
  have eZ1 : ∀ t ω, ∑ i, ω (Sum.inl i) * f i (h t (x i)) = Z1 t ω := by
    intro t ω
    simp only [Z1, a1, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mul,
      Finset.sum_const_zero, add_zero]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have eZ2 : ∀ t ω, Z2 t ω = Real.sqrt 2 * L1 * A t ω + Real.sqrt 2 * L2 * B t ω := by
    intro t ω
    simp only [Z2, a2, A, B, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Fintype.sum_prod_type, Finset.mul_sum]
    rw [add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    · exact Finset.sum_congr rfl fun i _ => by ring
  have hG1 : IsGaussianProcess Z1 (γn (Fin n ⊕ (Fin n × Fin c))) := isGaussianProcess_linear a1
  have hG2 : IsGaussianProcess Z2 (γn (Fin n ⊕ (Fin n × Fin c))) := isGaussianProcess_linear a2
  have hm1 : ∀ t, ∫ ω, Z1 t ω ∂(γn (Fin n ⊕ (Fin n × Fin c))) = 0 := fun t => lin_mean (Fin n ⊕ (Fin n × Fin c)) (a1 t)
  have hm2 : ∀ t, ∫ ω, Z2 t ω ∂(γn (Fin n ⊕ (Fin n × Fin c))) = 0 := fun t => lin_mean (Fin n ⊕ (Fin n × Fin c)) (a2 t)
  have hinc : ∀ t s, ∫ ω, (Z1 t ω - Z1 s ω) ^ 2 ∂(γn (Fin n ⊕ (Fin n × Fin c))) ≤ ∫ ω, (Z2 t ω - Z2 s ω) ^ 2 ∂(γn (Fin n ⊕ (Fin n × Fin c))) := by
    intro t s
    have e1 : ∀ ω, Z1 t ω - Z1 s ω = ∑ a, (a1 t a - a1 s a) * ω a := by
      intro ω; simp only [Z1, ← Finset.sum_sub_distrib, sub_mul]
    have e2 : ∀ ω, Z2 t ω - Z2 s ω = ∑ a, (a2 t a - a2 s a) * ω a := by
      intro ω; simp only [Z2, ← Finset.sum_sub_distrib, sub_mul]
    simp_rw [e1, e2, isometry]
    simp only [a1, a2, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sub_zero,
      zero_pow two_ne_zero, Finset.sum_const_zero, add_zero, Fintype.sum_prod_type]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    set u := h t (x i); set v := h s (x i)
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hfi := hf i u v
    set q := Real.sqrt (∑ j, (u j - v j) ^ 2)
    have hq0 : 0 ≤ q := Real.sqrt_nonneg _
    have hq2 : q ^ 2 = ∑ j, (u j - v j) ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)
    have hR : 0 ≤ L1 * q + L2 * |u (r i) - v (r i)| := by positivity
    have h1 : (f i u - f i v) ^ 2 ≤ (L1 * q + L2 * |u (r i) - v (r i)|) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hfi 2
    have h2 : (L1 * q + L2 * |u (r i) - v (r i)|) ^ 2 ≤
        2 * L1 ^ 2 * q ^ 2 + 2 * L2 ^ 2 * (u (r i) - v (r i)) ^ 2 := by
      have := sq_nonneg (L1 * q - L2 * |u (r i) - v (r i)|)
      rw [← sq_abs (u (r i) - v (r i))]; nlinarith
    have e3 : (Real.sqrt 2 * L2 * u (r i) - Real.sqrt 2 * L2 * v (r i)) ^ 2 =
        2 * L2 ^ 2 * (u (r i) - v (r i)) ^ 2 := by
      have : Real.sqrt 2 * L2 * u (r i) - Real.sqrt 2 * L2 * v (r i) =
          Real.sqrt 2 * (L2 * (u (r i) - v (r i))) := by ring
      rw [this, mul_pow, hs2]; ring
    have e4 : ∑ j, (Real.sqrt 2 * L1 * u j - Real.sqrt 2 * L1 * v j) ^ 2 = 2 * L1 ^ 2 * q ^ 2 := by
      rw [hq2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have : Real.sqrt 2 * L1 * u j - Real.sqrt 2 * L1 * v j = Real.sqrt 2 * (L1 * (u j - v j)) := by ring
      rw [this, mul_pow, hs2]; ring
    rw [e3, e4]; linarith
  have hSF := HighDimProb.RandomProcesses.sudakov_fernique_finite_dim (γn (Fin n ⊕ (Fin n × Fin c))) Z1 Z2 hG1 hG2 hm1 hm2 hinc
  -- integrability of the right-hand suprema
  have hcA : ∀ t, Continuous (A t) := fun t => by
    simp only [A]; fun_prop
  have hcB : ∀ t, Continuous (B t) := fun t => by
    simp only [B]; fun_prop
  have hiA : ∀ t, Integrable (A t) (γn (Fin n ⊕ (Fin n × Fin c))) := fun t => by
    simp only [A]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (coord_integrable (Fin n ⊕ (Fin n × Fin c)) _).mul_const _
  have hiB : ∀ t, Integrable (B t) (γn (Fin n ⊕ (Fin n × Fin c))) := fun t => by
    simp only [B]
    exact integrable_finsetSum _ fun i _ => (coord_integrable (Fin n ⊕ (Fin n × Fin c)) _).mul_const _
  have hIA := sup_integrable A hcA hiA
  have hIB := sup_integrable B hcB hiB
  have hI2 := sup_integrable Z2 (fun t => lin_continuous (Fin n ⊕ (Fin n × Fin c)) (a2 t)) (fun t => lin_integrable (Fin n ⊕ (Fin n × Fin c)) (a2 t))
  have hpt : ∀ ω, Finset.univ.sup' Finset.univ_nonempty (fun t => Z2 t ω) ≤
      Real.sqrt 2 * L1 * Finset.univ.sup' Finset.univ_nonempty (fun t => A t ω) +
        Real.sqrt 2 * L2 * Finset.univ.sup' Finset.univ_nonempty (fun t => B t ω) := by
    intro ω
    refine Finset.sup'_le _ _ fun t _ => ?_
    rw [eZ2]
    have h1 := Finset.le_sup' (fun t => A t ω) (Finset.mem_univ t)
    have h2 := Finset.le_sup' (fun t => B t ω) (Finset.mem_univ t)
    have c1 : 0 ≤ Real.sqrt 2 * L1 := by positivity
    have c2 : 0 ≤ Real.sqrt 2 * L2 := by positivity
    exact add_le_add (mul_le_mul_of_nonneg_left h1 c1) (mul_le_mul_of_nonneg_left h2 c2)
  simp_rw [eZ1]
  calc ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun t => Z1 t ω) ∂(γn (Fin n ⊕ (Fin n × Fin c)))
      ≤ ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun t => Z2 t ω) ∂(γn (Fin n ⊕ (Fin n × Fin c))) := hSF
    _ ≤ ∫ ω, (Real.sqrt 2 * L1 * Finset.univ.sup' Finset.univ_nonempty (fun t => A t ω) +
          Real.sqrt 2 * L2 * Finset.univ.sup' Finset.univ_nonempty (fun t => B t ω)) ∂(γn (Fin n ⊕ (Fin n × Fin c))) :=
        integral_mono hI2 ((hIA.const_mul _).add (hIB.const_mul _)) hpt
    _ = _ := by rw [integral_add (hIA.const_mul _) (hIB.const_mul _), integral_const_mul,
          integral_const_mul]

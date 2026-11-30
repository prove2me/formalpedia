-- Prove2me | solution 1 for FoundationsML.MultiClass.gaussian_complexity_odd_lipschitz_composition_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:26:06.185466+00:00
-- url     : https://prove2.me/submissions/9dffb8bc-0bb2-4a25-a51c-f7208bafe1aa

import Mathlib
import Theorems.hex_81.hex_bb.Thm_HighDimProb_RandomProcesses_sudakov_fernique_finite_dim

open MeasureTheory ProbabilityTheory Real

namespace KPODAux

lemma second_moment : ∫ x, x * x ∂(gaussianReal 0 1) = 1 := by
  have hv := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id.aemeasurable] at hv
  have h0 : ∫ x, id x ∂(gaussianReal 0 1) = 0 := integral_id_gaussianReal
  rw [h0] at hv
  simpa [sq] using hv

lemma cov (m : ℕ) (i j : Fin m) :
    ∫ v : Fin m → ℝ, v i * v j ∂(Measure.pi fun _ : Fin m => gaussianReal 0 1) =
      if i = j then 1 else 0 := by
  classical
  have e : (fun v : Fin m → ℝ => v i * v j) = fun v => ∏ k, (fun k (x : ℝ) =>
      (if k = i then x else 1) * (if k = j then x else 1)) k (v k) := by
    funext v
    simp only
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i, Finset.prod_ite_eq' Finset.univ j]
    simp
  have hp := integral_fintype_prod_eq_prod (𝕜 := ℝ)
    (fun k (x : ℝ) => (if k = i then x else 1) * (if k = j then x else 1))
    (μ := fun _ : Fin m => gaussianReal 0 1)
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

lemma isometry (m : ℕ) (a : Fin m → ℝ) :
    ∫ v : Fin m → ℝ, (∑ i, a i * v i) ^ 2 ∂(Measure.pi fun _ : Fin m => gaussianReal 0 1) =
      ∑ i, a i ^ 2 := by
  classical
  have hint : ∀ i j : Fin m, Integrable (fun v : Fin m → ℝ => a i * a j * (v i * v j))
      (Measure.pi fun _ : Fin m => gaussianReal 0 1) := by
    intro i j
    apply Integrable.const_mul
    have h2 : MemLp (fun v : Fin m → ℝ => v i) 2 (Measure.pi fun _ : Fin m => gaussianReal 0 1) :=
      (memLp_id_gaussianReal 2).comp_measurePreserving (measurePreserving_eval _ i)
    have h2' : MemLp (fun v : Fin m → ℝ => v j) 2 (Measure.pi fun _ : Fin m => gaussianReal 0 1) :=
      (memLp_id_gaussianReal 2).comp_measurePreserving (measurePreserving_eval _ j)
    exact h2.integrable_mul h2'
  have e : (fun v : Fin m → ℝ => (∑ i, a i * v i) ^ 2) =
      fun v => ∑ i, ∑ j, a i * a j * (v i * v j) := by
    funext v; rw [sq, Finset.sum_mul_sum]; congr 1; funext i; congr 1; funext j; ring
  rw [e, integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hint i j)]
  simp_rw [integral_const_mul, cov]
  simp [sq]

lemma isGaussianProcess_linear {n : ℕ} {T : Type*} (a : T → Fin n → ℝ) :
    IsGaussianProcess (fun t (g : Fin n → ℝ) => ∑ i, a t i * g i)
      (Measure.pi fun _ : Fin n => gaussianReal 0 1) := by
  have h1 : HasGaussianLaw (fun g : Fin n → ℝ => (WithLp.toLp 2 g : EuclideanSpace ℝ (Fin n)))
      (Measure.pi fun _ : Fin n => gaussianReal 0 1) := by
    constructor
    rw [map_pi_eq_stdGaussian]
    infer_instance
  constructor
  intro I
  let Lin : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] (I → ℝ) :=
    { toFun := fun v t => ∑ i, a t i * v i
      map_add' := by intro v w; funext t; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c v; funext t; simp [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring }
  have h2 := h1.map (LinearMap.toContinuousLinearMap Lin)
  have he : (fun g : Fin n → ℝ => I.restrict (fun t => ∑ i, a t i * g i)) =
      ⇑(LinearMap.toContinuousLinearMap Lin) ∘
        (fun g : Fin n → ℝ => (WithLp.toLp 2 g : EuclideanSpace ℝ (Fin n))) := by
    funext g; rfl
  rw [he]
  exact h2


noncomputable abbrev γn (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n => gaussianReal 0 1

lemma coord_integrable (n : ℕ) (i : Fin n) : Integrable (fun g : Fin n → ℝ => g i) (γn n) :=
  ((memLp_id_gaussianReal 1).comp_measurePreserving (measurePreserving_eval _ i)).integrable le_rfl

lemma coord_mean (n : ℕ) (i : Fin n) : ∫ g : Fin n → ℝ, g i ∂(γn n) = 0 := by
  have hmp := measurePreserving_eval (μ := fun _ : Fin n => gaussianReal 0 1) i
  have h0 : ∫ x, id x ∂(gaussianReal 0 1) = 0 := integral_id_gaussianReal
  rw [← h0]
  conv_rhs => rw [← hmp.map_eq]
  rw [integral_map hmp.measurable.aemeasurable measurable_id.aestronglyMeasurable]
  rfl

lemma lin_integrable (n : ℕ) (a : Fin n → ℝ) :
    Integrable (fun g : Fin n → ℝ => ∑ i, a i * g i) (γn n) :=
  integrable_finsetSum _ fun i _ => (coord_integrable n i).const_mul _

lemma lin_mean (n : ℕ) (a : Fin n → ℝ) : ∫ g : Fin n → ℝ, ∑ i, a i * g i ∂(γn n) = 0 := by
  rw [integral_finsetSum _ fun i _ => (coord_integrable n i).const_mul _]
  simp [integral_const_mul, coord_mean]

lemma lin_continuous (n : ℕ) (a : Fin n → ℝ) : Continuous (fun g : Fin n → ℝ => ∑ i, a i * g i) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)

lemma sup_integrable {n : ℕ} {T : Type} [Fintype T] [Nonempty T] (h : T → (Fin n → ℝ) → ℝ)
    (hc : ∀ t, Continuous (h t)) (hi : ∀ t, Integrable (h t) (γn n)) :
    Integrable (fun g => Finset.univ.sup' Finset.univ_nonempty (fun t => h t g)) (γn n) := by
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


end KPODAux

open KPODAux

theorem solution {S T : Type} [Fintype T] [Nonempty T] (n : ℕ) (hn : 0 < n) (X : Fin n → S)
    (f : T → S → ℝ) (σ : ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L) (hodd : ∀ u, σ (-u) = -σ u)
    (hσL : ∀ u v, |σ u - σ v| ≤ L * |u - v|) :
    ∫ g, Finset.univ.sup' Finset.univ_nonempty
        (fun t => |(1 / (n : ℝ)) * ∑ i, g i * σ (f t (X i))|)
        ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) ≤
      L * ∫ g, Finset.univ.sup' Finset.univ_nonempty
        (fun t => |(1 / (n : ℝ)) * ∑ i, g i * f t (X i)|)
        ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) := by
  change ∫ g, _ ∂(γn n) ≤ L * ∫ g, _ ∂(γn n)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  let sg : Bool → ℝ := fun b => if b then 1 else -1
  have hsg : ∀ b, sg b = 1 ∨ sg b = -1 := fun b => by cases b <;> simp [sg]
  have hσsg : ∀ b v, σ (sg b * v) = sg b * σ v := by
    intro b v; cases b
    · simp [sg, hodd]
    · simp [sg]
  set a1 : T × Bool → Fin n → ℝ := fun p i => σ (sg p.2 * f p.1 (X i)) / n with ha1
  set a2 : T × Bool → Fin n → ℝ := fun p i => L * (sg p.2 * f p.1 (X i)) / n with ha2
  set Z1 : T × Bool → (Fin n → ℝ) → ℝ := fun p g => ∑ i, a1 p i * g i with hZ1
  set Z2 : T × Bool → (Fin n → ℝ) → ℝ := fun p g => ∑ i, a2 p i * g i with hZ2
  have hG1 : IsGaussianProcess Z1 (γn n) := isGaussianProcess_linear a1
  have hG2 : IsGaussianProcess Z2 (γn n) := isGaussianProcess_linear a2
  have hm1 : ∀ p, ∫ g, Z1 p g ∂(γn n) = 0 := fun p => lin_mean n (a1 p)
  have hm2 : ∀ p, ∫ g, Z2 p g ∂(γn n) = 0 := fun p => lin_mean n (a2 p)
  have hinc : ∀ p q, ∫ g, (Z1 p g - Z1 q g) ^ 2 ∂(γn n) ≤ ∫ g, (Z2 p g - Z2 q g) ^ 2 ∂(γn n) := by
    intro p q
    have e1 : ∀ g, Z1 p g - Z1 q g = ∑ i, (a1 p i - a1 q i) * g i := by
      intro g; simp only [hZ1, ← Finset.sum_sub_distrib, sub_mul]
    have e2 : ∀ g, Z2 p g - Z2 q g = ∑ i, (a2 p i - a2 q i) * g i := by
      intro g; simp only [hZ2, ← Finset.sum_sub_distrib, sub_mul]
    simp_rw [e1, e2, isometry]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [ha1, ha2]
    set x := sg p.2 * f p.1 (X i)
    set y := sg q.2 * f q.1 (X i)
    have h := hσL x y
    have e3 : σ x / n - σ y / n = (σ x - σ y) / n := by ring
    have e4 : L * x / n - L * y / n = L * (x - y) / n := by ring
    rw [e3, e4, div_pow, div_pow]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [← sq_abs, ← sq_abs (L * _), abs_mul, abs_of_nonneg hL]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hSF := HighDimProb.RandomProcesses.sudakov_fernique_finite_dim (γn n) Z1 Z2 hG1 hG2 hm1 hm2 hinc
  -- pointwise identification of the maxima
  have key : ∀ (x : T → ℝ) (c : ℝ), 0 ≤ c →
      Finset.univ.sup' Finset.univ_nonempty (fun p : T × Bool => c * (sg p.2 * x p.1)) =
        c * Finset.univ.sup' Finset.univ_nonempty (fun t => |x t|) := by
    intro x c hc
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun p _ => ?_
      refine mul_le_mul_of_nonneg_left ?_ hc
      have h1 : sg p.2 * x p.1 ≤ |x p.1| := by
        rcases hsg p.2 with h | h <;> rw [h]
        · rw [one_mul]; exact le_abs_self _
        · rw [neg_one_mul]; exact neg_le_abs _
      exact h1.trans (Finset.le_sup' (fun t => |x t|) (Finset.mem_univ p.1))
    · obtain ⟨t, -, ht⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := T)) (fun t => |x t|)
      rw [ht]
      rcases abs_cases (x t) with ⟨h, _⟩ | ⟨h, _⟩
      · have := Finset.le_sup' (fun p : T × Bool => c * (sg p.2 * x p.1)) (Finset.mem_univ (t, true))
        simp only [sg, if_true, one_mul] at this; rw [h]; exact this
      · have := Finset.le_sup' (fun p : T × Bool => c * (sg p.2 * x p.1)) (Finset.mem_univ (t, false))
        simp only [sg, Bool.false_eq_true, if_false, neg_one_mul] at this; rw [h]; exact this
  have eL : ∀ g, Finset.univ.sup' Finset.univ_nonempty
      (fun t => |(1 / (n : ℝ)) * ∑ i, g i * σ (f t (X i))|) =
      Finset.univ.sup' Finset.univ_nonempty (fun p => Z1 p g) := by
    intro g
    have := key (fun t => (1 / (n : ℝ)) * ∑ i, g i * σ (f t (X i))) 1 zero_le_one
    simp only [one_mul] at this
    rw [← this]
    congr 1; funext p
    simp only [hZ1, ha1, hσsg, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by field_simp
  have eR : ∀ g, Finset.univ.sup' Finset.univ_nonempty (fun p => Z2 p g) =
      L * Finset.univ.sup' Finset.univ_nonempty
        (fun t => |(1 / (n : ℝ)) * ∑ i, g i * f t (X i)|) := by
    intro g
    rw [← key (fun t => (1 / (n : ℝ)) * ∑ i, g i * f t (X i)) L hL]
    congr 1; funext p
    simp only [hZ2, ha2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by field_simp
  simp_rw [eL]
  calc ∫ g, Finset.univ.sup' Finset.univ_nonempty (fun p => Z1 p g) ∂(γn n)
      ≤ ∫ g, Finset.univ.sup' Finset.univ_nonempty (fun p => Z2 p g) ∂(γn n) := hSF
    _ = L * ∫ g, Finset.univ.sup' Finset.univ_nonempty
          (fun t => |(1 / (n : ℝ)) * ∑ i, g i * f t (X i)|) ∂(γn n) := by
        simp_rw [eR]; rw [integral_const_mul]

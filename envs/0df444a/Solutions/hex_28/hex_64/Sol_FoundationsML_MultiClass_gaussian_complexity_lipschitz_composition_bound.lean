-- Prove2me | solution 1 for FoundationsML.MultiClass.gaussian_complexity_lipschitz_composition_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:22:02.128394+00:00
-- url     : https://prove2.me/submissions/366a8c3d-d1a5-46df-aacd-b9e1d49e30d8

import Mathlib
import Theorems.hex_81.hex_bb.Thm_HighDimProb_RandomProcesses_sudakov_fernique_finite_dim

open MeasureTheory ProbabilityTheory Real

namespace KP62Aux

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

lemma neg_map (n : ℕ) : (γn n).map (fun g => -g) = γn n := by
  have h := Measure.pi_map_pi (μ := fun _ : Fin n => gaussianReal 0 1)
    (f := fun _ (x : ℝ) => -x) (fun _ => measurable_neg.aemeasurable)
  have e : (fun g : Fin n → ℝ => -g) = fun g i => -(g i) := rfl
  show (Measure.pi fun _ : Fin n => gaussianReal 0 1).map (fun g => -g) =
    Measure.pi fun _ : Fin n => gaussianReal 0 1
  rw [e, h]
  congr 1; funext i; rw [gaussianReal_map_neg]; simp

end KP62Aux

open KP62Aux

theorem solution {S T : Type} [Fintype T] [Nonempty T] (n : ℕ) (hn : 0 < n) (X : Fin n → S)
    (f : T → S → ℝ) (t0 : T) (ht0 : ∀ i, f t0 (X i) = 0) (σ : ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hσ0 : σ 0 = 0) (hσL : ∀ u v, |σ u - σ v| ≤ L * |u - v|) :
    ∫ g, Finset.univ.sup' Finset.univ_nonempty
        (fun t => |(1 / (n : ℝ)) * ∑ i, g i * σ (f t (X i))|)
        ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) ≤
      2 * L * ∫ g, Finset.univ.sup' Finset.univ_nonempty
        (fun t => |(1 / (n : ℝ)) * ∑ i, g i * f t (X i)|)
        ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) := by
  change ∫ g, _ ∂(γn n) ≤ 2 * L * ∫ g, _ ∂(γn n)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  set a1 : T → Fin n → ℝ := fun t i => σ (f t (X i)) / n with ha1
  set a2 : T → Fin n → ℝ := fun t i => L * f t (X i) / n with ha2
  set Z1 : T → (Fin n → ℝ) → ℝ := fun t g => ∑ i, a1 t i * g i with hZ1
  set Z2 : T → (Fin n → ℝ) → ℝ := fun t g => ∑ i, a2 t i * g i with hZ2
  set W : T → (Fin n → ℝ) → ℝ := fun t g => (1 / (n : ℝ)) * ∑ i, g i * f t (X i) with hW
  have eZ1 : ∀ t g, (1 / (n : ℝ)) * ∑ i, g i * σ (f t (X i)) = Z1 t g := by
    intro t g; simp only [hZ1, ha1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by field_simp
  have eZ2 : ∀ t g, Z2 t g = L * W t g := by
    intro t g; simp only [hZ2, ha2, hW, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by field_simp
  simp_rw [eZ1]
  -- Gaussian processes, means, increments
  have hG1 : IsGaussianProcess Z1 (γn n) := isGaussianProcess_linear a1
  have hG2 : IsGaussianProcess Z2 (γn n) := isGaussianProcess_linear a2
  have hm1 : ∀ t, ∫ g, Z1 t g ∂(γn n) = 0 := fun t => lin_mean n (a1 t)
  have hm2 : ∀ t, ∫ g, Z2 t g ∂(γn n) = 0 := fun t => lin_mean n (a2 t)
  have hinc : ∀ t s, ∫ g, (Z1 t g - Z1 s g) ^ 2 ∂(γn n) ≤ ∫ g, (Z2 t g - Z2 s g) ^ 2 ∂(γn n) := by
    intro t s
    have e1 : ∀ g, Z1 t g - Z1 s g = ∑ i, (a1 t i - a1 s i) * g i := by
      intro g; simp only [hZ1, ← Finset.sum_sub_distrib, sub_mul]
    have e2 : ∀ g, Z2 t g - Z2 s g = ∑ i, (a2 t i - a2 s i) * g i := by
      intro g; simp only [hZ2, ← Finset.sum_sub_distrib, sub_mul]
    simp_rw [e1, e2, isometry]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [ha1, ha2]
    have h := hσL (f t (X i)) (f s (X i))
    have e3 : σ (f t (X i)) / n - σ (f s (X i)) / n = (σ (f t (X i)) - σ (f s (X i))) / n := by ring
    have e4 : L * f t (X i) / n - L * f s (X i) / n = L * (f t (X i) - f s (X i)) / n := by ring
    rw [e3, e4, div_pow, div_pow]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [← sq_abs, ← sq_abs (L * _), abs_mul, abs_of_nonneg hL]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hSF := HighDimProb.RandomProcesses.sudakov_fernique_finite_dim (γn n) Z1 Z2 hG1 hG2 hm1 hm2 hinc
  -- integrability
  have hc1 : ∀ t, Continuous (Z1 t) := fun t => lin_continuous n (a1 t)
  have hi1 : ∀ t, Integrable (Z1 t) (γn n) := fun t => lin_integrable n (a1 t)
  have hcW : ∀ t, Continuous (W t) := fun t => by
    simp only [hW]; exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
      (continuous_apply i).mul continuous_const)
  have hiW : ∀ t, Integrable (W t) (γn n) := fun t => by
    have : W t = fun g => ∑ i, (f t (X i) / n) * g i := by
      funext g; simp only [hW, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by field_simp
    rw [this]; exact lin_integrable n _
  have hI1 := sup_integrable Z1 hc1 hi1
  have hI1n := sup_integrable (fun t g => -Z1 t g) (fun t => (hc1 t).neg) (fun t => (hi1 t).neg)
  have hI1a := sup_integrable (fun t g => |Z1 t g|) (fun t => (hc1 t).abs) (fun t => (hi1 t).abs)
  have hI2 := sup_integrable Z2 (fun t => lin_continuous n (a2 t)) (fun t => lin_integrable n (a2 t))
  have hIWa := sup_integrable (fun t g => |W t g|) (fun t => (hcW t).abs) (fun t => (hiW t).abs)
  -- symmetry: E sup(-Z1) = E sup Z1
  have hsym : ∫ g, Finset.univ.sup' Finset.univ_nonempty (fun t => -Z1 t g) ∂(γn n) =
      ∫ g, Finset.univ.sup' Finset.univ_nonempty (fun t => Z1 t g) ∂(γn n) := by
    have e : (fun g => Finset.univ.sup' Finset.univ_nonempty (fun t => -Z1 t g)) =
        (fun g => Finset.univ.sup' Finset.univ_nonempty (fun t => Z1 t g)) ∘ (fun g => -g) := by
      funext g; simp only [Function.comp, hZ1, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
    have hmeas : AEStronglyMeasurable
        (fun g => Finset.univ.sup' Finset.univ_nonempty (fun t => Z1 t g)) ((γn n).map (fun g => -g)) := by
      rw [neg_map]
      exact (Continuous.finset_sup'_apply Finset.univ_nonempty fun t _ => hc1 t).aestronglyMeasurable
    have hm := integral_map measurable_neg.aemeasurable hmeas
    rw [neg_map] at hm
    rw [e]; exact hm.symm
  -- pointwise bound
  have hZ1t0 : ∀ g, Z1 t0 g = 0 := by
    intro g; simp [hZ1, ha1, ht0, hσ0]
  have hpt : ∀ g, Finset.univ.sup' Finset.univ_nonempty (fun t => |Z1 t g|) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun t => Z1 t g) +
        Finset.univ.sup' Finset.univ_nonempty (fun t => -Z1 t g) := by
    intro g
    have p1 : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun t => Z1 t g) := by
      have := Finset.le_sup' (fun t => Z1 t g) (Finset.mem_univ t0); rw [hZ1t0] at this; exact this
    have p2 : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun t => -Z1 t g) := by
      have := Finset.le_sup' (fun t => -Z1 t g) (Finset.mem_univ t0)
      simp only [hZ1t0, neg_zero] at this; exact this
    apply Finset.sup'_le
    intro t _
    have q1 := Finset.le_sup' (fun t => Z1 t g) (Finset.mem_univ t)
    have q2 := Finset.le_sup' (fun t => -Z1 t g) (Finset.mem_univ t)
    rcases abs_cases (Z1 t g) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
  have hpt2 : ∀ g, Finset.univ.sup' Finset.univ_nonempty (fun t => Z2 t g) ≤
      L * Finset.univ.sup' Finset.univ_nonempty (fun t => |W t g|) := by
    intro g
    apply Finset.sup'_le
    intro t _
    rw [eZ2]
    have := Finset.le_sup' (fun t => |W t g|) (Finset.mem_univ t)
    calc L * W t g ≤ L * |W t g| := mul_le_mul_of_nonneg_left (le_abs_self _) hL
      _ ≤ _ := mul_le_mul_of_nonneg_left this hL
  calc ∫ g, Finset.univ.sup' Finset.univ_nonempty (fun t => |Z1 t g|) ∂(γn n)
      ≤ ∫ g, (Finset.univ.sup' Finset.univ_nonempty (fun t => Z1 t g) +
          Finset.univ.sup' Finset.univ_nonempty (fun t => -Z1 t g)) ∂(γn n) :=
        integral_mono hI1a (hI1.add hI1n) hpt
    _ = 2 * ∫ g, Finset.univ.sup' Finset.univ_nonempty (fun t => Z1 t g) ∂(γn n) := by
        rw [integral_add hI1 hI1n, hsym]; ring
    _ ≤ 2 * ∫ g, Finset.univ.sup' Finset.univ_nonempty (fun t => Z2 t g) ∂(γn n) := by
        linarith [hSF]
    _ ≤ 2 * ∫ g, L * Finset.univ.sup' Finset.univ_nonempty (fun t => |W t g|) ∂(γn n) := by
        have := integral_mono hI2 (hIWa.const_mul L) hpt2
        linarith
    _ = 2 * L * ∫ g, Finset.univ.sup' Finset.univ_nonempty (fun t => |W t g|) ∂(γn n) := by
        rw [integral_const_mul]; ring

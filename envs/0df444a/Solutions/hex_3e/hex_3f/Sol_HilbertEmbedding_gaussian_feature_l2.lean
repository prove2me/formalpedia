-- Prove2me | solution 1 for HilbertEmbedding.gaussian_feature_l2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:22:01.941136+00:00
-- url     : https://prove2.me/submissions/122c6c5a-15a7-451e-aff5-7cb93e886187

import Mathlib

set_option autoImplicit false
open scoped BigOperators

namespace GFHelpers

/-- `∑_{f : Fin n → ℕ} ∏_j x (f j) = (∑ x)^n` for absolutely summable `x`. -/
lemma hasSum_pi_prod :
    ∀ n : ℕ, ∀ x : ℕ → ℝ, Summable (fun i => ‖x i‖) →
      HasSum (fun f : Fin n → ℕ => ∏ j, x (f j)) ((∑' i, x i) ^ n) := by
  intro n
  induction n with
  | zero =>
    intro x _
    simp only [Finset.univ_eq_empty, Finset.prod_empty, pow_zero]
    exact hasSum_single (default : Fin 0 → ℕ)
      (fun b hb => absurd (Subsingleton.elim b default) hb)
  | succ n ih =>
    intro x hx
    have hnorm : Summable (fun f : Fin n → ℕ => ‖∏ j, x (f j)‖) := by
      have h := (ih (fun i => ‖x i‖) (by simpa using hx)).summable
      refine h.congr (fun f => ?_)
      rw [norm_prod]
    have hprod : HasSum (fun p : ℕ × (Fin n → ℕ) => x p.1 * ∏ j, x (p.2 j))
        ((∑' i, x i) * (∑' i, x i) ^ n) :=
      HasSum.mul (f := x) (g := fun f : Fin n → ℕ => ∏ j, x (f j)) hx.of_norm.hasSum (ih x hx)
        (summable_mul_of_summable_norm (f := x) (g := fun f : Fin n → ℕ => ∏ j, x (f j)) hx hnorm)
    have key : HasSum ((fun f : Fin (n+1) → ℕ => ∏ j, x (f j)) ∘ Fin.consEquiv (fun _ => ℕ))
        ((∑' i, x i) ^ (n+1)) := by
      rw [pow_succ']
      refine hprod.congr_fun (fun p => ?_)
      show ∏ j : Fin (n+1), x (Fin.cons (α := fun _ => ℕ) p.1 p.2 j) = x p.1 * ∏ j, x (p.2 j)
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
    exact (Fin.consEquiv (fun _ => ℕ)).hasSum_iff.mp key

abbrev Idx := Σ n : ℕ, (Fin n → ℕ)

/-- The exponential series indexed by words. -/
lemma hasSum_sigma_exp (x : ℕ → ℝ) (hx : Summable fun i => ‖x i‖) :
    HasSum (fun σ : Idx => (∏ j, x (σ.2 j)) / (σ.1.factorial : ℝ))
      (Real.exp (∑' i, x i)) := by
  have hfib : ∀ n : ℕ, HasSum (fun f : Fin n → ℕ => ‖(∏ j, x (f j)) / (n.factorial : ℝ)‖)
      ((∑' i, ‖x i‖) ^ n / n.factorial) := by
    intro n
    have h := (hasSum_pi_prod n (fun i => ‖x i‖) (by simpa using hx)).div_const
      (n.factorial : ℝ)
    refine h.congr_fun (fun f => ?_)
    rw [norm_div, norm_prod]
    simp
  have habs : Summable (fun σ : Idx => ‖(∏ j, x (σ.2 j)) / (σ.1.factorial : ℝ)‖) := by
    rw [summable_sigma_of_nonneg (fun _ => norm_nonneg _)]
    refine ⟨fun n => (hfib n).summable, ?_⟩
    have : (fun n => ∑' f : Fin n → ℕ, ‖(∏ j, x (f j)) / (n.factorial : ℝ)‖) =
        fun n => (∑' i, ‖x i‖) ^ n / n.factorial := funext fun n => (hfib n).tsum_eq
    rw [this]
    exact Real.summable_pow_div_factorial _
  have hs := habs.of_norm
  have h1 := hs.hasSum.sigma (fun n => (hasSum_pi_prod n x hx).div_const (n.factorial : ℝ))
  have h2 : HasSum (fun n => (∑' i, x i) ^ n / (n.factorial : ℝ)) (Real.exp (∑' i, x i)) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp _
  have := h1.unique h2
  rw [← this]
  exact hs.hasSum

abbrev L2 := lp (fun _ : ℕ => ℝ) 2

instance : Infinite Idx :=
  Infinite.of_injective (fun n : ℕ => (⟨1, fun _ => n⟩ : Idx)) (by
    intro a b h
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h
    exact congrFun h 0)

noncomputable def eIdx : ℕ ≃ Idx := by
  haveI := (nonempty_denumerable Idx).some
  exact (Denumerable.eqv Idx).symm

lemma inner_real (a b : ℝ) : @inner ℝ ℝ _ a b = a * b := by simp [mul_comm]

lemma inner_eq (u v : L2) : @inner ℝ _ _ u v = ∑' i, u i * v i := by
  rw [lp.inner_eq_tsum]; simp only [inner_real]

lemma summable_mul (u v : L2) : Summable fun i => ‖u i * v i‖ := by
  have hu := lp.summable_inner (𝕜 := ℝ) u u
  have hv := lp.summable_inner (𝕜 := ℝ) v v
  simp only [inner_real] at hu hv
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_) ((hu.add hv).div_const 2)
  rw [Real.norm_eq_abs, abs_mul]
  nlinarith [sq_nonneg (|u i| - |v i|), sq_abs (u i), sq_abs (v i)]

/-- Raw feature coefficients. -/
noncomputable def phi (u : L2) (σ : Idx) : ℝ :=
  Real.exp (-‖u‖ ^ 2 / 2) * (∏ j, u (σ.2 j)) / Real.sqrt (σ.1.factorial)

lemma phi_mul (u v : L2) (σ : Idx) :
    phi u σ * phi v σ = Real.exp (-‖u‖ ^ 2 / 2) * Real.exp (-‖v‖ ^ 2 / 2) *
      ((∏ j, (u (σ.2 j) * v (σ.2 j))) / (σ.1.factorial : ℝ)) := by
  unfold phi
  have hf : (0:ℝ) < σ.1.factorial := by exact_mod_cast Nat.factorial_pos _
  have hs := Real.mul_self_sqrt hf.le
  have hs0 : Real.sqrt (σ.1.factorial) ≠ 0 := (Real.sqrt_pos.2 hf).ne'
  rw [Finset.prod_mul_distrib]
  rw [mul_div_assoc, mul_div_assoc, mul_mul_mul_comm, div_mul_div_comm, hs]

lemma hasSum_phi_mul (u v : L2) :
    HasSum (fun σ => phi u σ * phi v σ)
      (Real.exp (-‖u‖ ^ 2 / 2) * Real.exp (-‖v‖ ^ 2 / 2) * Real.exp (@inner ℝ _ _ u v)) := by
  simp_rw [phi_mul]
  rw [inner_eq]
  exact (hasSum_sigma_exp (fun i => u i * v i) (summable_mul u v)).mul_left _

lemma memℓp_phi (u : L2) : Memℓp (fun n => phi u (eIdx n)) 2 := by
  apply memℓp_gen
  have h := (hasSum_phi_mul u u).summable
  rw [← eIdx.summable_iff] at h
  refine h.congr (fun n => ?_)
  simp only [Function.comp_apply, ENNReal.toReal_ofNat, Real.norm_eq_abs]
  rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast, sq_abs, sq]

end GFHelpers

open GFHelpers in
theorem solution : ∃ G : lp (fun _ : ℕ => ℝ) 2 → lp (fun _ : ℕ => ℝ) 2,
    ∀ u v, @inner ℝ _ _ (G u) (G v) = Real.exp (-(‖u - v‖ ^ 2) / 2) := by
  refine ⟨fun u => ⟨fun n => phi u (eIdx n), memℓp_phi u⟩, fun u v => ?_⟩
  rw [lp.inner_eq_tsum]
  simp only [inner_real]
  have h := (hasSum_phi_mul u v)
  rw [← eIdx.hasSum_iff] at h
  rw [show (∑' i, (⟨fun n => phi u (eIdx n), memℓp_phi u⟩ : L2) i *
      (⟨fun n => phi v (eIdx n), memℓp_phi v⟩ : L2) i) = ∑' n, phi u (eIdx n) * phi v (eIdx n)
      from rfl]
  rw [show (∑' n, phi u (eIdx n) * phi v (eIdx n)) = _ from h.tsum_eq]
  rw [← Real.exp_add, ← Real.exp_add, norm_sub_sq_real]
  congr 1
  ring

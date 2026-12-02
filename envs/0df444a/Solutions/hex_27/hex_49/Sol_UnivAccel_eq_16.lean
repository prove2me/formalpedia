-- Prove2me | solution 1 for UnivAccel.eq_16
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T03:06:04.262076+00:00
-- url     : https://prove2.me/submissions/e3d276a9-aa69-4755-ac3c-305eb8a9cd30

import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

namespace UnivAccel

/-- (15)–(16), §4.1, pp.11–12 (Adil–Kyng, *Universal Acceleration: New Approaches to Heavy Ball Discretization*, STOC 2027 submission manuscript (sha256 c7b64bc2…980250)): implicit Euler contracts the potential for every
step size. Let `f` be differentiable and `μ`-strongly convex, `μ > 0`, `f(0) = min f = 0`, `h > 0`,
and let `(x₊, v₊)` solve the implicit Euler step (13) from `(x, v)`:
`x₊ − x = h v₊`, `v₊ − v = −h∇f(x₊) − 2h√μ v₊`. With `w = v + √μ x`, `H = f(x) + ½‖w‖²`, and the
discretization term
`h²𝓡 := μ/2 ‖x₊ − x‖² + ½‖Δw‖² = h²/2 (μ‖v₊‖² + ‖∇f(x₊) + √μ v₊‖²)` (15),
`H − H₊ ≥ h√μ H₊ + (h√μ/2)‖v₊‖² + h²𝓡`, and hence `(1 + h√μ) H₊ ≤ H` (16). -/
theorem _root_.solution {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (μ h : ℝ)
    (x v x' v' : EuclideanSpace ℝ (Fin n))
    (hf : Differentiable ℝ f) (hsc : StrongConvexOn Set.univ μ f) (hμ : 0 < μ)
    (hf0 : f 0 = 0) (hmin : ∀ y, f 0 ≤ f y) (hh : 0 < h)
    (h13x : x' - x = h • v')
    (h13v : v' - v = -(h • gradient f x') - (2 * h * Real.sqrt μ) • v') :
    let H := f x + 1 / 2 * ‖v + Real.sqrt μ • x‖ ^ 2
    let H' := f x' + 1 / 2 * ‖v' + Real.sqrt μ • x'‖ ^ 2
    let hR := h ^ 2 / 2 * (μ * ‖v'‖ ^ 2 + ‖gradient f x' + Real.sqrt μ • v'‖ ^ 2)
    μ / 2 * ‖x' - x‖ ^ 2 + 1 / 2 * ‖(v' + Real.sqrt μ • x') - (v + Real.sqrt μ • x)‖ ^ 2 = hR ∧
    H - H' ≥ h * Real.sqrt μ * H' + h * Real.sqrt μ / 2 * ‖v'‖ ^ 2 + hR ∧
    (1 + h * Real.sqrt μ) * H' ≤ H  := by
  classical
  intro H H' hR
  set s : ℝ := Real.sqrt μ with hs
  have hs2 : s ^ 2 = μ := Real.sq_sqrt hμ.le
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  -- gradient inequality from strong convexity
  have hgi : ∀ x y : EuclideanSpace ℝ (Fin n),
      f x + inner ℝ (gradient f x) (y - x) + μ / 2 * ‖y - x‖ ^ 2 ≤ f y := by
    intro x y
    set d : EuclideanSpace ℝ (Fin n) := y - x with hd
    have hder : HasDerivAt (fun t : ℝ => f (x + t • d)) (inner ℝ (gradient f x) d) 0 := by
      have h1 : HasFDerivAt f (fderiv ℝ f x) x := (hf x).hasFDerivAt
      have h2 : HasDerivAt (fun t : ℝ => x + t • d) d 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x
      have h1' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • d) := by simpa using h1
      have h3 := h1'.comp_hasDerivAt (0 : ℝ) h2
      have e : inner ℝ (gradient f x) d = fderiv ℝ f x d := by
        rw [gradient, InnerProductSpace.toDual_symm_apply]
      rw [e]
      exact h3
    have hslope := hder.tendsto_slope_zero_right
    have hle : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t⁻¹ • (f (x + (0 + t) • d) - f (x + (0 : ℝ) • d))
        ≤ (f y - f x) - μ / 2 * (1 - t) * ‖d‖ ^ 2 := by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
      have ht0 : 0 < t := ht.1
      have := hsc.2 (Set.mem_univ x) (Set.mem_univ y) (show 0 ≤ 1 - t by linarith [ht.2]) ht0.le (by ring)
      simp only [smul_eq_mul] at this
      have e : (1 - t) • x + t • y = x + t • d := by simp [hd]; module
      rw [e] at this
      have e2 : ‖x - y‖ = ‖d‖ := by rw [hd, norm_sub_rev]
      rw [e2] at this
      simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
      rw [inv_mul_le_iff₀ ht0]
      nlinarith
    have hlim2 : Filter.Tendsto (fun t : ℝ => (f y - f x) - μ / 2 * (1 - t) * ‖d‖ ^ 2) (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds ((f y - f x) - μ / 2 * ‖d‖ ^ 2)) := by
      have : Continuous (fun t : ℝ => (f y - f x) - μ / 2 * (1 - t) * ‖d‖ ^ 2) := by fun_prop
      have h0 : Filter.Tendsto (fun t : ℝ => (f y - f x) - μ / 2 * (1 - t) * ‖d‖ ^ 2) (nhdsWithin (0 : ℝ) (Set.Ioi 0))
          (nhds ((f y - f x) - μ / 2 * (1 - 0) * ‖d‖ ^ 2)) := (this.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa using h0
    have := le_of_tendsto_of_tendsto hslope hlim2 hle
    linarith
  set g : EuclideanSpace ℝ (Fin n) := gradient f x' with hg
  set w : EuclideanSpace ℝ (Fin n) := g + s • v' with hw
  have hΔ : (v' + s • x') - (v + s • x) = -(h • w) := by
    have e1 : v' - v = -(h • g) - (2 * h * s) • v' := h13v
    have e2 : x' - x = h • v' := h13x
    have : (v' + s • x') - (v + s • x) = (v' - v) + s • (x' - x) := by module
    rw [this, e1, e2, hw]
    module
  have n1 : ‖x' - x‖ ^ 2 = h ^ 2 * ‖v'‖ ^ 2 := by
    rw [h13x, norm_smul, Real.norm_eq_abs, abs_of_pos hh]; ring
  have n2 : ‖(v' + s • x') - (v + s • x)‖ ^ 2 = h ^ 2 * ‖w‖ ^ 2 := by
    rw [hΔ, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hh]; ring
  have hRe : hR = h ^ 2 / 2 * (μ * ‖v'‖ ^ 2 + ‖w‖ ^ 2) := rfl
  have hP1 : μ / 2 * ‖x' - x‖ ^ 2 + 1 / 2 * ‖(v' + s • x') - (v + s • x)‖ ^ 2 = hR := by
    rw [n1, n2, hRe]; ring
  have hvs : v + s • x = (v' + s • x') + h • w := by
    have : v + s • x = (v' + s • x') - ((v' + s • x') - (v + s • x)) := by abel
    rw [this, hΔ]; abel
  have hnv : ‖v + s • x‖ ^ 2 = ‖v' + s • x'‖ ^ 2 + 2 * (h * inner ℝ (v' + s • x') w) + h ^ 2 * ‖w‖ ^ 2 := by
    rw [hvs, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hh]; ring
  have hnv' : ‖v' + s • x'‖ ^ 2 = ‖v'‖ ^ 2 + 2 * (s * inner ℝ v' x') + μ * ‖x'‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0, mul_pow, hs2]
  have hip : inner ℝ (v' + s • x') w = inner ℝ v' g + s * ‖v'‖ ^ 2 + s * inner ℝ x' g + μ * inner ℝ x' v' := by
    rw [hw, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have : s * (s * inner ℝ x' v') = μ * inner ℝ x' v' := by rw [← mul_assoc, ← sq, hs2]
    linarith
  have hgi1 := hgi x' x
  have hgi2 := hgi x' 0
  have e1 : x - x' = -(h • v') := by
    have : x - x' = -(x' - x) := by abel
    rw [this, h13x]
  have hin1 : inner ℝ g (x - x') = -(h * inner ℝ g v') := by
    rw [e1, inner_neg_right, real_inner_smul_right]
  have hn1' : ‖x - x'‖ ^ 2 = h ^ 2 * ‖v'‖ ^ 2 := by rw [e1, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hh]; ring
  have hin2 : inner ℝ g ((0 : EuclideanSpace ℝ (Fin n)) - x') = -inner ℝ g x' := by simp
  have hn2' : ‖(0 : EuclideanSpace ℝ (Fin n)) - x'‖ = ‖x'‖ := by simp
  rw [hin1, hn1'] at hgi1
  rw [hin2, hn2', hf0] at hgi2
  have hgx : inner ℝ x' g = inner ℝ g x' := real_inner_comm _ _
  have hvg : inner ℝ v' g = inner ℝ g v' := real_inner_comm _ _
  have hxv : inner ℝ x' v' = inner ℝ v' x' := real_inner_comm _ _
  have hHd : H - H' = f x - f x' + 1 / 2 * (2 * (h * inner ℝ (v' + s • x') w) + h ^ 2 * ‖w‖ ^ 2) := by
    show f x + 1 / 2 * ‖v + s • x‖ ^ 2 - (f x' + 1 / 2 * ‖v' + s • x'‖ ^ 2) = _
    rw [hnv]; ring
  have hH'e : H' = f x' + 1 / 2 * (‖v'‖ ^ 2 + 2 * (s * inner ℝ v' x') + μ * ‖x'‖ ^ 2) := by
    show f x' + 1 / 2 * ‖v' + s • x'‖ ^ 2 = _
    rw [hnv']
  have hhs : 0 ≤ h * s := mul_nonneg hh.le hs0
  have hkey := mul_le_mul_of_nonneg_left (show f x' - inner ℝ g x' + μ / 2 * ‖x'‖ ^ 2 ≤ 0 by linarith) hhs
  have hP2 : H - H' ≥ h * s * H' + h * s / 2 * ‖v'‖ ^ 2 + hR := by
    rw [hHd, hip, hH'e, hRe]
    rw [hgx, hvg, hxv] at *
    have hq : h * s * (2 * (s * inner ℝ v' x')) = 2 * (h * μ * inner ℝ v' x') := by rw [← hs2]; ring
    linarith [hkey, hgi1, hq]
  refine ⟨hP1, hP2, ?_⟩
  have hnn1 : 0 ≤ h * s / 2 * ‖v'‖ ^ 2 := by positivity
  have hnn2 : 0 ≤ hR := by rw [hRe]; positivity
  linarith [hP2, hnn1, hnn2]


end UnivAccel


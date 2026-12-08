-- Prove2me | solution 1 for HOTrap.lemma_3_9
-- status  : ACCEPTED   (prove)
-- author  : @Huanjian Zhou
-- created : 2026-12-08T09:34:31.07457+00:00
-- url     : https://prove2.me/submissions/7052097c-2481-47a6-a7e1-f1afa2c7d939

import Mathlib
import Definitions.hex_24.hex_b8.Def_HOTrap_CkNear
import Definitions.hex_82.hex_b7.Def_GeomDRSub_cube
import Definitions.hex_fb.hex_10.Def_HOTrap_projGrad
import Definitions.hex_ee.hex_da.Def_HOTrap_Unreachable
import Definitions.hex_89.hex_0a.Def_HOTrap_cubeInterior
import Definitions.hex_d3.hex_25.Def_HOTrap_cubeBoundary
import Definitions.hex_03.hex_34.Def_HOTrap_penalizedModel

/-!
# Lemma 3.9 (stationarity from an approximate model)

Zhou–Sugiyama–Suzuki, *Finding Stationary Points under Higher-Order Smoothness: Trapping Algorithms
and First-Order Lower Bounds*, arXiv:2610.02791, Lemma 3.9.

The minimizer `z` of `Ψ(y) = P(y) − P(x) + (3ε/4)‖y − x‖` over `R` has `Ψ(z) ≤ Ψ(x) = 0`, while
`Ψ > 0` at every `(ε/2)`-unreachable point of `R`; this keeps `z` off the certified boundary.
Minimality along segments gives the first-order condition `DP(z)[v] ≥ −(3ε/4)‖v‖` for every
feasible direction `v`. In the interior all directions are feasible, which bounds `‖∇P(z)‖`.
In the cube, the direction toward the projected point is feasible, and the variational
inequality of the projection bounds the projected-gradient mapping.
-/

namespace HOTrap.ModelStationarity

open Set Filter Topology

variable {d : ℕ}

/-! ### Gradients and derivatives -/

/-- Pairing with the gradient is the derivative. -/
theorem inner_gradient (g : EuclideanSpace ℝ (Fin d) → ℝ) (y h : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (gradient g y) h = fderiv ℝ g y h := by
  unfold gradient
  exact InnerProductSpace.toDual_symm_apply

theorem norm_gradient_sub (P f : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    ‖gradient P z - gradient f z‖ = ‖fderiv ℝ P z - fderiv ℝ f z‖ := by
  unfold gradient
  rw [← map_sub, LinearIsometryEquiv.norm_map]

theorem differentiableAt_of_ckNear {R : Set (EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : CkNear R 1 g) {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ R) : DifferentiableAt ℝ g z := by
  obtain ⟨U, hUo, hRU, hgU⟩ := hg
  have hgU' : ContDiffOn ℝ 1 g U := by exact_mod_cast hgU
  exact (hgU'.differentiableOn one_ne_zero).differentiableAt (hUo.mem_nhds (hRU hz))

theorem inner_eq_sum (a b : EuclideanSpace ℝ (Fin d)) : inner ℝ a b = ∑ i, a i * b i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_comm]

/-! ### The model increment error and the boundary barrier -/

/-- `|P(y) − P(x) − f(y) + f(x)| ≤ κ ‖y − x‖` on a convex set where `‖∇P − ∇f‖ ≤ κ`. -/
theorem increment_error {R : Set (EuclideanSpace ℝ (Fin d))} (hRv : Convex ℝ R)
    {f P : EuclideanSpace ℝ (Fin d) → ℝ} (hf : CkNear R 1 f) (hP : CkNear R 1 P) {κ : ℝ}
    (hgrad : ∀ y ∈ R, ‖gradient P y - gradient f y‖ ≤ κ) {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ R) (hy : y ∈ R) : |P y - P x - f y + f x| ≤ κ * ‖y - x‖ := by
  have hd : ∀ w ∈ R, DifferentiableAt ℝ (fun w => P w - f w) w := fun w hw =>
    (differentiableAt_of_ckNear hP hw).sub (differentiableAt_of_ckNear hf hw)
  have hb : ∀ w ∈ R, ‖fderiv ℝ (fun w => P w - f w) w‖ ≤ κ := by
    intro w hw
    rw [fderiv_fun_sub (differentiableAt_of_ckNear hP hw) (differentiableAt_of_ckNear hf hw),
      ← norm_gradient_sub]
    exact hgrad w hw
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) hd hb hRv hx hy
  rw [Real.norm_eq_abs] at h
  have e : P y - P x - f y + f x = (P y - f y) - (P x - f x) := by ring
  rw [e]
  exact h

/-- The penalized model is positive at every `(ε/2)`-unreachable point of `R`. -/
theorem penalized_pos {R : Set (EuclideanSpace ℝ (Fin d))} (hRv : Convex ℝ R)
    {f P : EuclideanSpace ℝ (Fin d) → ℝ} (hf : CkNear R 1 f) (hP : CkNear R 1 P) {ε : ℝ}
    (hε : 0 < ε) (hgrad : ∀ y ∈ R, ‖gradient P y - gradient f y‖ ≤ ε / 8)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ R) (hy : y ∈ R)
    (hun : Unreachable f x (ε / 2) y) : 0 < penalizedModel P x ε y := by
  have h1 := (abs_le.mp (increment_error hRv hf hP hgrad hx hy)).1
  have h2 : 0 < f y - f x + ε / 2 * ‖y - x‖ := hun
  have h3 : 0 ≤ ε * ‖y - x‖ := mul_nonneg hε.le (norm_nonneg _)
  show 0 < P y - P x + 3 * ε / 4 * ‖y - x‖
  linarith

/-- A minimizer of the penalized model is not `(ε/2)`-unreachable. -/
theorem not_unreachable_min {R : Set (EuclideanSpace ℝ (Fin d))} (hRv : Convex ℝ R)
    {f P : EuclideanSpace ℝ (Fin d) → ℝ} (hf : CkNear R 1 f) (hP : CkNear R 1 P) {ε : ℝ}
    (hε : 0 < ε) (hgrad : ∀ y ∈ R, ‖gradient P y - gradient f y‖ ≤ ε / 8)
    {x z : EuclideanSpace ℝ (Fin d)} (hx : x ∈ R) (hz : z ∈ R)
    (hmin : ∀ y ∈ R, penalizedModel P x ε z ≤ penalizedModel P x ε y) :
    ¬ Unreachable f x (ε / 2) z := by
  intro hun
  have h1 := penalized_pos hRv hf hP hε hgrad hx hz hun
  have h2 := hmin x hx
  have h3 : penalizedModel P x ε x = 0 := by simp [penalizedModel]
  linarith

/-! ### The first-order condition -/

/-- A small positive step from `z` in any direction stays in a neighbourhood of `z`. -/
theorem exists_pos_le_one_mem {z : EuclideanSpace ℝ (Fin d)}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : U ∈ 𝓝 z) (v : EuclideanSpace ℝ (Fin d)) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ z + t • v ∈ U := by
  have hc : ContinuousAt (fun t : ℝ => z + t • v) 0 := by fun_prop
  have h0 : U ∈ 𝓝 ((fun t : ℝ => z + t • v) 0) := by simpa using hU
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), z + t • v ∈ U := hc.eventually_mem h0
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), z + t • v ∈ U := h1.filter_mono nhdsWithin_le_nhds
  have h3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioc (0 : ℝ) 1 :=
    eventually_mem_set.mpr (Ioc_mem_nhdsGT zero_lt_one)
  obtain ⟨t, htU, ht⟩ := (h2.and h3).exists
  exact ⟨t, ht.1, ht.2, htU⟩

/-- **First-order condition.** If `z` minimizes `Ψ` over the convex set `R` and `z + t v ∈ R` for
some `t > 0`, then `DP(z)[v] ≥ −(3ε/4) ‖v‖`. -/
theorem first_order {R : Set (EuclideanSpace ℝ (Fin d))} (hRv : Convex ℝ R)
    {x z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ R) {ε : ℝ} (hε : 0 < ε)
    {P : EuclideanSpace ℝ (Fin d) → ℝ} (hPd : DifferentiableAt ℝ P z)
    (hmin : ∀ y ∈ R, penalizedModel P x ε z ≤ penalizedModel P x ε y)
    {v : EuclideanSpace ℝ (Fin d)} {t : ℝ} (ht : 0 < t) (hv : z + t • v ∈ R) :
    -(3 * ε / 4 * ‖v‖) ≤ fderiv ℝ P z v := by
  have hline : ∀ s : ℝ, HasDerivAt (fun s : ℝ => z + s • v) v s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const v).const_add z
  have hPd' : DifferentiableAt ℝ P (z + (0 : ℝ) • v) := by simpa using hPd
  have hder : HasDerivAt (fun s : ℝ => P (z + s • v)) (fderiv ℝ P (z + (0 : ℝ) • v) v) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := P) (f := fun s : ℝ => z + s • v) 0 hPd'.hasFDerivAt
      (hline 0)
  rw [zero_smul, add_zero] at hder
  refine ge_of_tendsto hder.tendsto_slope_zero_right ?_
  filter_upwards [Ioc_mem_nhdsGT ht] with s hs
  have hsR : z + s • v ∈ R := by
    have h := hRv.add_smul_sub_mem hz hv (t := s / t)
      ⟨div_nonneg hs.1.le ht.le, (div_le_one ht).mpr hs.2⟩
    have e : z + (s / t) • (z + t • v - z) = z + s • v := by
      rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ s ht.ne']
    rwa [e] at h
  have hm : P z - P x + 3 * ε / 4 * ‖z - x‖ ≤
      P (z + s • v) - P x + 3 * ε / 4 * ‖z + s • v - x‖ := hmin _ hsR
  have htri : ‖z + s • v - x‖ ≤ ‖z - x‖ + s * ‖v‖ := by
    have e : z + s • v - x = (z - x) + s • v := by abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs.1]
  have hmul := mul_le_mul_of_nonneg_left htri (by positivity : (0 : ℝ) ≤ 3 * ε / 4)
  simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
  rw [inv_mul_eq_div, le_div_iff₀ hs.1]
  linarith

/-! ### Case (1): the interior -/

theorem case_interior {R : Set (EuclideanSpace ℝ (Fin d))} (hRv : Convex ℝ R)
    {f P : EuclideanSpace ℝ (Fin d) → ℝ} (hP : CkNear R 1 P) {ε : ℝ} (hε : 0 < ε)
    (hgrad : ∀ y ∈ R, ‖gradient P y - gradient f y‖ ≤ ε / 8)
    {x z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ R)
    (hmin : ∀ y ∈ R, penalizedModel P x ε z ≤ penalizedModel P x ε y)
    (hzi : z ∈ interior R) : ‖gradient f z‖ ≤ ε := by
  have hPd := differentiableAt_of_ckNear hP hz
  obtain ⟨t, ht, -, htR⟩ := exists_pos_le_one_mem (mem_interior_iff_mem_nhds.mp hzi)
    (-gradient P z)
  have h := first_order hRv hz hε hPd hmin ht htR
  rw [← inner_gradient, inner_neg_right, real_inner_self_eq_norm_sq, norm_neg, pow_two] at h
  have hu : ‖gradient P z‖ ≤ 3 * ε / 4 := by
    by_contra hlt
    push Not at hlt
    have hpos : 0 < ‖gradient P z‖ := lt_of_le_of_lt (by positivity) hlt
    have := mul_lt_mul_of_pos_right hlt hpos
    linarith
  calc ‖gradient f z‖ = ‖gradient P z - (gradient P z - gradient f z)‖ := by
        congr 1
        abel
    _ ≤ ‖gradient P z‖ + ‖gradient P z - gradient f z‖ := norm_sub_le _ _
    _ ≤ 3 * ε / 4 + ε / 8 := add_le_add hu (hgrad z hz)
    _ ≤ ε := by linarith

/-! ### Case (2): the cube -/

theorem clamp_term (u z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    (u - max 0 (min 1 u)) * (z - max 0 (min 1 u)) ≤ 0 := by
  rcases le_total u 0 with h | h
  · have e : max 0 (min 1 u) = 0 := by
      rw [min_eq_right (by linarith), max_eq_left h]
    rw [e]
    nlinarith
  · rcases le_total u 1 with h1 | h1
    · have e : max 0 (min 1 u) = u := by
        rw [min_eq_right h1, max_eq_right h]
      rw [e]
      simp
    · have e : max 0 (min 1 u) = 1 := by
        rw [min_eq_left h1, max_eq_right zero_le_one]
      rw [e]
      nlinarith

theorem boxProj_mem (u : EuclideanSpace ℝ (Fin d)) : boxProj u ∈ GeomDRSub.cube d := by
  intro i
  show 0 ≤ max 0 (min 1 (u i)) ∧ max 0 (min 1 (u i)) ≤ 1
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- The variational inequality of the projection onto the cube. -/
theorem boxProj_vi (u z : EuclideanSpace ℝ (Fin d)) (hz : z ∈ GeomDRSub.cube d) :
    inner ℝ (u - boxProj u) (z - boxProj u) ≤ 0 := by
  rw [inner_eq_sum]
  refine Finset.sum_nonpos fun i _ => ?_
  show (u i - max 0 (min 1 (u i))) * (z i - max 0 (min 1 (u i))) ≤ 0
  exact clamp_term (u i) (z i) (hz i).1 (hz i).2

theorem cube_segment {a b : EuclideanSpace ℝ (Fin d)} (ha : a ∈ GeomDRSub.cube d)
    (hb : b ∈ GeomDRSub.cube d) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    a + t • (b - a) ∈ GeomDRSub.cube d := by
  intro i
  have e : (a + t • (b - a)) i = a i + t * (b i - a i) := by simp
  rw [e]
  obtain ⟨ha0, ha1⟩ := ha i
  obtain ⟨hb0, hb1⟩ := hb i
  have h1 := mul_nonneg (sub_nonneg.mpr ht1) ha0
  have h2 := mul_nonneg ht0 hb0
  have h3 := mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr ha1)
  have h4 := mul_nonneg ht0 (sub_nonneg.mpr hb1)
  constructor <;> nlinarith

theorem case_cube {R : Set (EuclideanSpace ℝ (Fin d))} (hRv : Convex ℝ R)
    {f P : EuclideanSpace ℝ (Fin d) → ℝ} (hP : CkNear R 1 P) {ε : ℝ} (hε : 0 < ε)
    (hgrad : ∀ y ∈ R, ‖gradient P y - gradient f y‖ ≤ ε / 8)
    {x z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ R)
    (hmin : ∀ y ∈ R, penalizedModel P x ε z ≤ penalizedModel P x ε y)
    (hRcube : R ⊆ GeomDRSub.cube d) (hzc : z ∈ cubeInterior R) (γ : ℝ) (hγ : 0 < γ) :
    ‖projGrad f γ z‖ ≤ ε := by
  obtain ⟨-, U, hUo, hzU, hUR⟩ := hzc
  have hPd := differentiableAt_of_ckNear hP hz
  have hzcube : z ∈ GeomDRSub.cube d := hRcube hz
  have hwc : boxProj (z - γ • gradient f z) ∈ GeomDRSub.cube d := boxProj_mem _
  -- a small step from `z` toward the projected point stays in `R`
  obtain ⟨t, ht0, ht1, htU⟩ := exists_pos_le_one_mem (hUo.mem_nhds hzU)
    (boxProj (z - γ • gradient f z) - z)
  have htR : z + t • (boxProj (z - γ • gradient f z) - z) ∈ R :=
    hUR ⟨htU, cube_segment hzcube hwc ht0.le ht1⟩
  have h1 := first_order hRv hz hε hPd hmin ht0 htR
  rw [← inner_gradient] at h1
  have h2 := boxProj_vi (z - γ • gradient f z) z hzcube
  -- abbreviate `D = z − proj(z − γ ∇f(z))`
  obtain ⟨D, hD⟩ : ∃ D, D = z - boxProj (z - γ • gradient f z) := ⟨_, rfl⟩
  have e1 : boxProj (z - γ • gradient f z) - z = -D := by
    rw [hD]
    abel
  have e2 : z - γ • gradient f z - boxProj (z - γ • gradient f z) = D - γ • gradient f z := by
    rw [hD]
    abel
  rw [e1, inner_neg_right, norm_neg] at h1
  rw [e2, ← hD, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_smul_left] at h2
  have h5 : inner ℝ (gradient f z - gradient P z) D ≤ ε / 8 * ‖D‖ := by
    refine (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [norm_sub_rev]
    exact hgrad z hz
  rw [inner_sub_left] at h5
  have h6 : ‖D‖ * ‖D‖ ≤ γ * (7 * ε / 8) * ‖D‖ := by
    have h7 : inner ℝ (gradient f z) D ≤ 7 * ε / 8 * ‖D‖ := by linarith
    have h8 := mul_le_mul_of_nonneg_left h7 hγ.le
    rw [pow_two] at h2
    linarith
  have h9 : ‖D‖ ≤ γ * (7 * ε / 8) := by
    by_contra hlt
    push Not at hlt
    have hpos : 0 < ‖D‖ := lt_of_le_of_lt (by positivity) hlt
    have := mul_lt_mul_of_pos_right hlt hpos
    linarith
  show ‖γ⁻¹ • (z - boxProj (z - γ • gradient f z))‖ ≤ ε
  rw [← hD, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hγ)]
  calc γ⁻¹ * ‖D‖ ≤ γ⁻¹ * (γ * (7 * ε / 8)) :=
        mul_le_mul_of_nonneg_left h9 (inv_pos.mpr hγ).le
    _ = 7 * ε / 8 := by
        field_simp
    _ ≤ ε := by linarith

end HOTrap.ModelStationarity

open HOTrap HOTrap.ModelStationarity

theorem solution {d : ℕ} (R : Set (EuclideanSpace ℝ (Fin d))) (hRne : R.Nonempty) (hRc : IsCompact R)
    (hRv : Convex ℝ R) (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ R) (ε : ℝ) (hε : 0 < ε) (f P : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : CkNear R 1 f) (hP : CkNear R 1 P)
    (hgrad : ∀ y ∈ R, ‖gradient P y - gradient f y‖ ≤ ε / 8) (z : EuclideanSpace ℝ (Fin d)) (hz : z ∈ R)
    (hmin : ∀ y ∈ R, penalizedModel P x ε z ≤ penalizedModel P x ε y) :
    ((∀ y ∈ frontier R, Unreachable f x (ε / 2) y) → z ∈ interior R ∧ ‖gradient f z‖ ≤ ε) ∧
    (R ⊆ GeomDRSub.cube d → (∀ y ∈ cubeBoundary R, Unreachable f x (ε / 2) y) →
      z ∈ cubeInterior R ∧ ∀ γ : ℝ, 0 < γ → ‖projGrad f γ z‖ ≤ ε) := by
  have hnot : ¬ Unreachable f x (ε / 2) z := not_unreachable_min hRv hf hP hε hgrad hx hz hmin
  constructor
  · intro hfr
    have hzi : z ∈ interior R := by
      by_contra hzi
      exact hnot (hfr z ⟨subset_closure hz, hzi⟩)
    exact ⟨hzi, case_interior hRv hP hε hgrad hz hmin hzi⟩
  · intro hRcube hcb
    have hzc : z ∈ cubeInterior R := by
      by_contra hzc
      exact hnot (hcb z ⟨hz, hzc⟩)
    exact ⟨hzc, fun γ hγ => case_cube hRv hP hε hgrad hz hmin hRcube hzc γ hγ⟩

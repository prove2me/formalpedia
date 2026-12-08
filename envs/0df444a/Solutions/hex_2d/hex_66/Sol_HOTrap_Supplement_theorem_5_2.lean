-- Prove2me | solution 1 for HOTrap.Supplement.theorem_5_2
-- status  : ACCEPTED   (prove)
-- author  : @Huanjian Zhou
-- created : 2026-12-08T13:00:33.067261+00:00
-- url     : https://prove2.me/submissions/4c35f97c-d005-4ec6-ab9f-44d22fe8919c

import Mathlib
import Definitions.hex_82.hex_b7.Def_GeomDRSub_cube
import Definitions.hex_4f.hex_d4.Def_HOTrap_HolderClass
import Definitions.hex_fb.hex_10.Def_HOTrap_projGrad
import Definitions.hex_75.hex_f4.Def_HOTrap_Supplement_StrictBatchAlg
import Definitions.hex_24.hex_b8.Def_HOTrap_CkNear
import Definitions.hex_ee.hex_da.Def_HOTrap_Unreachable
import Definitions.hex_89.hex_0a.Def_HOTrap_cubeInterior
import Definitions.hex_d3.hex_25.Def_HOTrap_cubeBoundary
import Definitions.hex_03.hex_34.Def_HOTrap_penalizedModel
import Definitions.hex_40.hex_db.Def_HOTrap_PolyLE
import Definitions.hex_6c.hex_3f.Def_HOTrap_taylorConst
import Definitions.hex_a0.hex_23.Def_HOTrap_HolderNear
import Definitions.hex_6a.hex_25.Def_HOTrap_LocalReconstruction
import Definitions.hex_a2.hex_07.Def_HOTrap_interpolant
import Definitions.hex_c7.hex_34.Def_HOTrap_lineIntegralModel
import Definitions.hex_b4.hex_83.Def_HOTrap_GradModelBounds
import Theorems.hex_a6.hex_8f.Thm_HOTrap_proposition_A_5
import Theorems.hex_d4.hex_0d.Thm_HOTrap_corollary_A_8
import Theorems.hex_04.hex_8e.Thm_HOTrap_Supplement_theorem_5_1

/-!
# Theorem 5.2 (lazy trapping or descent)

Zhou–Sugiyama–Suzuki, *Finding Stationary Points under Higher-Order Smoothness: Trapping Algorithms
and First-Order Lower Bounds*, arXiv:2610.02791, Theorem 5.2.

For `p = 1` the two bounds coincide with those of Theorem 5.1, which is imported. For `p ≥ 2` the
algorithm runs in phases of `m = d` rounds on balls of radius `r`. The first round of a phase, at
the pivot `a`, builds a fresh degree-`p` model `M` of `f` on `B(a, r)` (Proposition A.5 for values,
Corollary A.8 for gradients). A later round of the phase, at the pivot `x` with `s = x − a`,
`‖s‖ ≤ (m − 1) r`, uses the model

  `P(y) = M(y − s) + J(y)`,

where `J` is a model of one degree less of the correction `g(y) = f(y) − f(y − s)`. Since
`D^p g(y) = D^p f(y) − D^p f(y − s)` has norm at most `L ‖s‖^β`, the correction lies in
`C^{p−1,1}(L ‖s‖^β)`, and its data at a node `v` is the difference of the responses at `v` and at
`v − s`. The gradient error of `P` on `B(x, r)` is at most
`(G₁ + G₂ m^β) L r^{p+β−1} ≤ ε/8` for the radius chosen. Each round then minimizes
`P(y) − P(x) + (3ε/4)‖y − x‖` over `X ∩ B(x, r)` exactly as in Theorem 5.1: a minimizer strictly
inside the ball is `ε`-stationary (an `ε`-KKT point on the cube), and otherwise `f` decreases by
`(5/8) ε r`.

The file has the following parts: the first-order lemmas of Lemma 3.9
(`HOTrap.ModelStationarity`), polynomial facts (`HOTrap.TrapDescent`), and in
`HOTrap.LazyDescent` the one-round analysis, strict batched algorithms with round-dependent batch
sizes, the lazy loop and its invariant, the reconstruction packages on balls, and the choice of
the radius with the count of queries.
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

namespace HOTrap.TrapDescent

open Set Filter Topology

variable {d : ℕ}

/-! ### Polynomial functions -/

/-- Polynomial functions on `ℝ^d` are smooth. -/
theorem contDiff_polyEval (n : WithTop ℕ∞) (P : MvPolynomial (Fin d) ℝ) :
    ContDiff ℝ n (polyEval d P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have h : polyEval d (MvPolynomial.C a) = fun _ => a := by
      funext y
      simp [polyEval]
    rw [h]
    exact contDiff_const
  | add p q hp hq =>
    rw [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    have h : polyEval d (p * MvPolynomial.X i) =
        fun y => polyEval d p y * (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) y := by
      funext y
      simp [polyEval]
    rw [h]
    exact hp.mul (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff

theorem contDiff_of_mem_polyLE (n : WithTop ℕ∞) {q : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : φ ∈ PolyLE d q) : ContDiff ℝ n φ := by
  obtain ⟨P, -, rfl⟩ := Submodule.mem_map.mp hφ
  exact contDiff_polyEval n P

/-- The Riesz map `(ℝ^d)* → ℝ^d` as a real-linear continuous map. -/
noncomputable def riesz (d : ℕ) :
    (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.mkContinuous
    { toFun := fun φ => (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm φ
      map_add' := fun a b => map_add _ a b
      map_smul' := fun c a => by simp }
    1 (fun φ => by simp)

/-- The stability sums of a polynomial Lagrange basis are bounded on a compact set. -/
theorem exists_stability_bounds {q : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))} (hSc : IsCompact S)
    {ι : Type*} [Fintype ι] {ℓ : ι → EuclideanSpace ℝ (Fin d) → ℝ} (hℓ : ∀ x, ℓ x ∈ PolyLE d q) :
    ∃ Λ₀ Λ₁ : ℝ, (∀ y ∈ S, ∑ x, |ℓ x y| ≤ Λ₀) ∧ (∀ y ∈ S, ∑ x, ‖gradient (ℓ x) y‖ ≤ Λ₁) := by
  have h0 : Continuous fun y => ∑ x, |ℓ x y| :=
    continuous_finsetSum _ fun x _ => ((contDiff_of_mem_polyLE 0 (hℓ x)).continuous).abs
  have h1 : Continuous fun y => ∑ x, ‖gradient (ℓ x) y‖ := by
    refine continuous_finsetSum _ fun x _ => Continuous.norm ?_
    exact (riesz d).continuous.comp
      ((contDiff_of_mem_polyLE 1 (hℓ x)).continuous_fderiv one_ne_zero)
  obtain ⟨Λ₀, hΛ₀⟩ := hSc.exists_bound_of_continuousOn h0.continuousOn
  obtain ⟨Λ₁, hΛ₁⟩ := hSc.exists_bound_of_continuousOn h1.continuousOn
  exact ⟨Λ₀, Λ₁, fun y hy => (Real.le_norm_self _).trans (hΛ₀ y hy),
    fun y hy => (Real.le_norm_self _).trans (hΛ₁ y hy)⟩

theorem taylorConst_nonneg (j : ℕ) {β : ℝ} (hβ : 0 < β) : 0 ≤ taylorConst j β := by
  unfold taylorConst
  exact Finset.prod_nonneg fun i _ => by positivity

end HOTrap.TrapDescent

namespace HOTrap.LazyDescent

open Set Metric HOTrap HOTrap.ModelStationarity HOTrap.TrapDescent

variable {d : ℕ}

/-! ### One round: minimize the penalized model over the cap -/

/-- A minimizer of `Ψ` over `Q` if there is one, and `x` otherwise. -/
noncomputable def pick (Q : Set (EuclideanSpace ℝ (Fin d))) (Ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  open Classical in
  if h : ∃ z, z ∈ Q ∧ ∀ y ∈ Q, Ψ z ≤ Ψ y then h.choose else x

theorem pick_spec {Q : Set (EuclideanSpace ℝ (Fin d))} {Ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (h : ∃ z, z ∈ Q ∧ ∀ y ∈ Q, Ψ z ≤ Ψ y) :
    pick Q Ψ x ∈ Q ∧ ∀ y ∈ Q, Ψ (pick Q Ψ x) ≤ Ψ y := by
  unfold pick
  rw [dif_pos h]
  exact h.choose_spec

/-- **One round.** The chosen point minimizes the penalized model over the cap; if it lies on the
sphere, the objective has decreased by `5 ε r / 8`. -/
theorem round_core {dom : Set (EuclideanSpace ℝ (Fin d))} (hdomc : IsClosed dom)
    (hdomv : Convex ℝ dom) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ dom) {ε r : ℝ}
    (hr : 0 < r) {f P : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : CkNear (dom ∩ closedBall x r) 1 f) (hP : CkNear (dom ∩ closedBall x r) 1 P)
    (hgrad : ∀ y ∈ dom ∩ closedBall x r, ‖gradient P y - gradient f y‖ ≤ ε / 8) :
    pick (dom ∩ closedBall x r) (penalizedModel P x ε) x ∈ dom ∩ closedBall x r ∧
      (∀ y ∈ dom ∩ closedBall x r,
        penalizedModel P x ε (pick (dom ∩ closedBall x r) (penalizedModel P x ε) x) ≤
          penalizedModel P x ε y) ∧
      (¬ ‖pick (dom ∩ closedBall x r) (penalizedModel P x ε) x - x‖ < r →
        f (pick (dom ∩ closedBall x r) (penalizedModel P x ε) x) ≤ f x - 5 * ε / 8 * r) := by
  have hQc : IsCompact (dom ∩ closedBall x r) := (isCompact_closedBall x r).inter_left hdomc
  have hQv : Convex ℝ (dom ∩ closedBall x r) := hdomv.inter (convex_closedBall x r)
  have hxQ : x ∈ dom ∩ closedBall x r := ⟨hx, mem_closedBall_self hr.le⟩
  have hPc : ContinuousOn P (dom ∩ closedBall x r) := by
    obtain ⟨U, -, hQU, hPU⟩ := hP
    exact hPU.continuousOn.mono hQU
  have hΨc : ContinuousOn (penalizedModel P x ε) (dom ∩ closedBall x r) := by
    show ContinuousOn (fun y => P y - P x + 3 * ε / 4 * ‖y - x‖) (dom ∩ closedBall x r)
    exact (hPc.sub continuousOn_const).add (continuousOn_const.mul (by fun_prop))
  obtain ⟨z₀, hz₀, hmin₀⟩ := hQc.exists_isMinOn ⟨x, hxQ⟩ hΨc
  have hex : ∃ z, z ∈ dom ∩ closedBall x r ∧
      ∀ y ∈ dom ∩ closedBall x r, penalizedModel P x ε z ≤ penalizedModel P x ε y :=
    ⟨z₀, hz₀, fun y hy => hmin₀ hy⟩
  obtain ⟨hz, hmin⟩ := pick_spec (x := x) hex
  refine ⟨hz, hmin, fun hnot => ?_⟩
  generalize pick (dom ∩ closedBall x r) (penalizedModel P x ε) x = z at hz hmin hnot ⊢
  have hzle : ‖z - x‖ ≤ r := by
    have := hz.2
    rwa [mem_closedBall, dist_eq_norm] at this
  have hzr : ‖z - x‖ = r := le_antisymm hzle (not_lt.mp hnot)
  have h1 : P z - P x + 3 * ε / 4 * ‖z - x‖ ≤ P x - P x + 3 * ε / 4 * ‖x - x‖ := hmin x hxQ
  have h3 := (abs_le.mp (increment_error hQv hf hP hgrad hxQ hz)).1
  simp only [sub_self, norm_zero, mul_zero, add_zero] at h1
  rw [hzr] at h1 h3
  linarith

/-! ### Interior minimizers are stationary -/

/-- Unconstrained case: a minimizer strictly inside the ball is `ε`-stationary. -/
theorem good_univ {x : EuclideanSpace ℝ (Fin d)} {ε r : ℝ} (hε : 0 < ε)
    {f P : EuclideanSpace ℝ (Fin d) → ℝ}
    (hP : CkNear ((univ : Set (EuclideanSpace ℝ (Fin d))) ∩ closedBall x r) 1 P)
    (hgrad : ∀ y ∈ (univ : Set (EuclideanSpace ℝ (Fin d))) ∩ closedBall x r,
      ‖gradient P y - gradient f y‖ ≤ ε / 8)
    {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ (univ : Set (EuclideanSpace ℝ (Fin d))) ∩ closedBall x r)
    (hmin : ∀ y ∈ (univ : Set (EuclideanSpace ℝ (Fin d))) ∩ closedBall x r,
      penalizedModel P x ε z ≤ penalizedModel P x ε y)
    (hlt : ‖z - x‖ < r) : ‖gradient f z‖ ≤ ε := by
  refine case_interior (convex_univ.inter (convex_closedBall x r)) hP hε hgrad hz hmin ?_
  refine mem_interior.mpr ⟨ball x r, fun y hy => ⟨mem_univ y, ball_subset_closedBall hy⟩,
    isOpen_ball, ?_⟩
  rwa [mem_ball, dist_eq_norm]

theorem convex_cube : Convex ℝ (GeomDRSub.cube d) := by
  intro a ha b hb s t hs ht hst i
  have e : (s • a + t • b) i = s * a i + t * b i := by simp
  rw [e]
  obtain ⟨ha0, ha1⟩ := ha i
  obtain ⟨hb0, hb1⟩ := hb i
  constructor
  · positivity
  · calc s * a i + t * b i ≤ s * 1 + t * 1 := by gcongr
      _ = 1 := by linarith

theorem isClosed_cube : IsClosed (GeomDRSub.cube d) := by
  have h : GeomDRSub.cube d = ⋂ i : Fin d,
      ({y : EuclideanSpace ℝ (Fin d) | 0 ≤ y i} ∩ {y : EuclideanSpace ℝ (Fin d) | y i ≤ 1}) := by
    ext y
    constructor
    · intro hy
      exact mem_iInter.mpr fun i => hy i
    · intro hy i
      exact mem_iInter.mp hy i
  rw [h]
  exact isClosed_iInter fun i =>
    (isClosed_le continuous_const
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous).inter
    (isClosed_le (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous
      continuous_const)

/-- Cube case: a minimizer strictly inside the ball is an `ε`-KKT point. -/
theorem good_cube {x : EuclideanSpace ℝ (Fin d)} {ε r : ℝ} (hε : 0 < ε)
    {f P : EuclideanSpace ℝ (Fin d) → ℝ}
    (hP : CkNear (GeomDRSub.cube d ∩ closedBall x r) 1 P)
    (hgrad : ∀ y ∈ GeomDRSub.cube d ∩ closedBall x r, ‖gradient P y - gradient f y‖ ≤ ε / 8)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ GeomDRSub.cube d ∩ closedBall x r)
    (hmin : ∀ y ∈ GeomDRSub.cube d ∩ closedBall x r,
      penalizedModel P x ε z ≤ penalizedModel P x ε y)
    (hlt : ‖z - x‖ < r) (γ : ℝ) (hγ : 0 < γ) : ‖projGrad f γ z‖ ≤ ε := by
  refine case_cube (convex_cube.inter (convex_closedBall x r)) hP hε hgrad hz hmin
    inter_subset_left ⟨hz, ball x r, isOpen_ball, ?_, fun y hy =>
      ⟨hy.2, ball_subset_closedBall hy.1⟩⟩ γ hγ
  rwa [mem_ball, dist_eq_norm]

/-! ### The Hölder class and the local classes -/

theorem holderNear_of_class {p : ℕ} {β L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HolderClass p β L f) (S : Set (EuclideanSpace ℝ (Fin d))) : HolderNear S p β L f :=
  ⟨univ, subset_univ S, isOpen_univ, hf.1.contDiffOn, fun x _ y _ => hf.2 x y⟩

theorem ckNear_of_contDiff {P : EuclideanSpace ℝ (Fin d) → ℝ} (hP : ContDiff ℝ 1 P)
    (S : Set (EuclideanSpace ℝ (Fin d))) : CkNear S 1 P :=
  ⟨univ, isOpen_univ, subset_univ S, by exact_mod_cast hP.contDiffOn⟩

theorem contDiff_one_of_class {p : ℕ} (hp : 1 ≤ p) {β L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : HolderClass p β L f) : ContDiff ℝ 1 f :=
  hf.1.of_le (by exact_mod_cast hp)

/-! ### The accuracy constant and the cap data -/

/-- A constant dominating the gradient-error constants of both reconstructions. -/
noncomputable def gradConst (p : ℕ) (β : ℝ) : ℝ :=
  2 * taylorConst (p - 1) β + taylorConst (p - 2) β + 1

theorem one_le_gradConst (p : ℕ) {β : ℝ} (hβ : 0 < β) : 1 ≤ gradConst p β := by
  have h1 := taylorConst_nonneg (p - 1) hβ
  have h2 := taylorConst_nonneg (p - 2) hβ
  unfold gradConst
  linarith

end HOTrap.LazyDescent

namespace HOTrap.LazyDescent

open HOTrap HOTrap.Supplement

variable {d : ℕ} {R : Type*} [Inhabited R] {σ : Type*}

/-! ### Batched algorithms with round-dependent batch sizes -/

/-- The position of the first response of round `r` in the transcript. -/
def off (N : ℕ → ℕ) (r : ℕ) : ℕ := ∑ s ∈ Finset.range r, N s

omit [Inhabited R] in
theorem off_succ (N : ℕ → ℕ) (r : ℕ) : off N (r + 1) = off N r + N r :=
  Finset.sum_range_succ _ _

/-- The state of the machine, recomputed from a response transcript. -/
noncomputable def stateOf (N : ℕ → ℕ) (init : σ)
    (next : (r : ℕ) → σ → (Fin (N r) → R) → σ) : ℕ → List R → σ
  | 0, _ => init
  | r + 1, lst =>
      next r (stateOf N init next r (lst.take (off N r)))
        (fun i => (lst.drop (off N r)).getD (i : ℕ) default)

/-- The strict batched algorithm with `T` rounds and `N r` queries in round `r`. -/
noncomputable def machineAlg (T : ℕ) (N : ℕ → ℕ) (init : σ)
    (nodes : (r : ℕ) → σ → Fin (N r) → EuclideanSpace ℝ (Fin d))
    (next : (r : ℕ) → σ → (Fin (N r) → R) → σ)
    (out : σ → EuclideanSpace ℝ (Fin d)) : StrictBatchAlg d R Unit where
  rounds := T
  batch := N
  query := fun r _ lst i => nodes r (stateOf N init next r lst) i
  output := fun _ lst => out (stateOf N init next T lst)

/-- The trajectory of the machine under an oracle. -/
noncomputable def traj (N : ℕ → ℕ) (init : σ)
    (nodes : (r : ℕ) → σ → Fin (N r) → EuclideanSpace ℝ (Fin d))
    (next : (r : ℕ) → σ → (Fin (N r) → R) → σ)
    (oracle : EuclideanSpace ℝ (Fin d) → R) : ℕ → σ
  | 0 => init
  | r + 1 =>
      next r (traj N init nodes next oracle r)
        (fun i => oracle (nodes r (traj N init nodes next oracle r) i))

theorem answers_spec (T : ℕ) (N : ℕ → ℕ) (init : σ)
    (nodes : (r : ℕ) → σ → Fin (N r) → EuclideanSpace ℝ (Fin d))
    (next : (r : ℕ) → σ → (Fin (N r) → R) → σ) (out : σ → EuclideanSpace ℝ (Fin d))
    (oracle : EuclideanSpace ℝ (Fin d) → R) (r : ℕ) :
    ((machineAlg T N init nodes next out).answers oracle () r).length = off N r ∧
      stateOf N init next r ((machineAlg T N init nodes next out).answers oracle () r) =
        traj N init nodes next oracle r := by
  induction r with
  | zero => exact ⟨by simp [StrictBatchAlg.answers, off], rfl⟩
  | succ r ih =>
    obtain ⟨hlen, hst⟩ := ih
    have hans : (machineAlg T N init nodes next out).answers oracle () (r + 1) =
        (machineAlg T N init nodes next out).answers oracle () r ++
          List.ofFn (fun i : Fin (N r) => oracle (nodes r (traj N init nodes next oracle r) i)) := by
      show (machineAlg T N init nodes next out).answers oracle () r ++
          List.ofFn (fun i : Fin (N r) => oracle (nodes r (stateOf N init next r
            ((machineAlg T N init nodes next out).answers oracle () r)) i)) = _
      rw [hst]
    refine ⟨?_, ?_⟩
    · rw [hans, List.length_append, hlen, List.length_ofFn, off_succ]
    · show next r (stateOf N init next r
          (((machineAlg T N init nodes next out).answers oracle () (r + 1)).take (off N r)))
          (fun i : Fin (N r) => (((machineAlg T N init nodes next out).answers oracle ()
            (r + 1)).drop (off N r)).getD (i : ℕ) default) =
        next r (traj N init nodes next oracle r)
          (fun i => oracle (nodes r (traj N init nodes next oracle r) i))
      rw [hans, List.take_left' hlen, List.drop_left' hlen, hst]
      congr 1
      funext i
      simp [List.getD_eq_getElem?_getD]

theorem run_eq (T : ℕ) (N : ℕ → ℕ) (init : σ)
    (nodes : (r : ℕ) → σ → Fin (N r) → EuclideanSpace ℝ (Fin d))
    (next : (r : ℕ) → σ → (Fin (N r) → R) → σ) (out : σ → EuclideanSpace ℝ (Fin d))
    (oracle : EuclideanSpace ℝ (Fin d) → R) :
    (machineAlg T N init nodes next out).run oracle () =
      out (traj N init nodes next oracle T) := by
  show out (stateOf N init next T ((machineAlg T N init nodes next out).answers oracle () T)) = _
  rw [(answers_spec T N init nodes next out oracle T).2]

omit [Inhabited R] in
/-- An invariant preserved by every round holds along the trajectory. -/
theorem traj_invariant (N : ℕ → ℕ) (init : σ)
    (nodes : (r : ℕ) → σ → Fin (N r) → EuclideanSpace ℝ (Fin d))
    (next : (r : ℕ) → σ → (Fin (N r) → R) → σ) (oracle : EuclideanSpace ℝ (Fin d) → R)
    (I : ℕ → σ → Prop) (h0 : I 0 init)
    (hstep : ∀ k s, I k s → I (k + 1) (next k s (fun i => oracle (nodes k s i)))) (k : ℕ) :
    I k (traj N init nodes next oracle k) := by
  induction k with
  | zero => exact h0
  | succ k ih => exact hstep k _ ih

/-! ### Two kinds of rounds -/

/-- Batch sizes of a schedule with period `m`: `Ntop` queries in the rounds divisible by `m`
and `Nlow` queries in the others. -/
def lazyBatch (m Ntop Nlow : ℕ) (k : ℕ) : ℕ := if k % m = 0 then Ntop else Nlow

theorem lazyBatch_top {m Ntop Nlow k : ℕ} (h : k % m = 0) : lazyBatch m Ntop Nlow k = Ntop := by
  unfold lazyBatch
  rw [if_pos h]

theorem lazyBatch_low {m Ntop Nlow k : ℕ} (h : ¬ k % m = 0) :
    lazyBatch m Ntop Nlow k = Nlow := by
  unfold lazyBatch
  rw [if_neg h]

/-- The nodes of round `k` in a two-kind schedule. -/
noncomputable def twoNodes {m Ntop Nlow : ℕ}
    (nodesTop : σ → Fin Ntop → EuclideanSpace ℝ (Fin d))
    (nodesLow : σ → Fin Nlow → EuclideanSpace ℝ (Fin d)) (k : ℕ) (s : σ) :
    Fin (lazyBatch m Ntop Nlow k) → EuclideanSpace ℝ (Fin d) :=
  if h : k % m = 0 then fun i => nodesTop s (Fin.cast (lazyBatch_top h) i)
  else fun i => nodesLow s (Fin.cast (lazyBatch_low h) i)

/-- The transition of round `k` in a two-kind schedule. -/
noncomputable def twoNext {m Ntop Nlow : ℕ} (nextTop : σ → (Fin Ntop → R) → σ)
    (nextLow : σ → (Fin Nlow → R) → σ) (k : ℕ) (s : σ)
    (data : Fin (lazyBatch m Ntop Nlow k) → R) : σ :=
  if h : k % m = 0 then nextTop s (fun i => data (Fin.cast (lazyBatch_top h).symm i))
  else nextLow s (fun i => data (Fin.cast (lazyBatch_low h).symm i))

omit [Inhabited R] in
theorem two_step_top {m Ntop Nlow : ℕ} (nodesTop : σ → Fin Ntop → EuclideanSpace ℝ (Fin d))
    (nodesLow : σ → Fin Nlow → EuclideanSpace ℝ (Fin d)) (nextTop : σ → (Fin Ntop → R) → σ)
    (nextLow : σ → (Fin Nlow → R) → σ) (oracle : EuclideanSpace ℝ (Fin d) → R) {k : ℕ}
    (h : k % m = 0) (s : σ) :
    twoNext (m := m) nextTop nextLow k s
        (fun i => oracle (twoNodes (m := m) nodesTop nodesLow k s i)) =
      nextTop s (fun i => oracle (nodesTop s i)) := by
  unfold twoNext twoNodes
  rw [dif_pos h]
  simp only [dif_pos h]
  rfl

omit [Inhabited R] in
theorem two_step_low {m Ntop Nlow : ℕ} (nodesTop : σ → Fin Ntop → EuclideanSpace ℝ (Fin d))
    (nodesLow : σ → Fin Nlow → EuclideanSpace ℝ (Fin d)) (nextTop : σ → (Fin Ntop → R) → σ)
    (nextLow : σ → (Fin Nlow → R) → σ) (oracle : EuclideanSpace ℝ (Fin d) → R) {k : ℕ}
    (h : ¬ k % m = 0) (s : σ) :
    twoNext (m := m) nextTop nextLow k s
        (fun i => oracle (twoNodes (m := m) nodesTop nodesLow k s i)) =
      nextLow s (fun i => oracle (nodesLow s i)) := by
  unfold twoNext twoNodes
  rw [dif_neg h]
  simp only [dif_neg h]
  rfl

/-- The number of queries of a two-kind schedule: at most `c` rounds of the first kind, where
`m c < T + m`. -/
theorem off_lazyBatch_le {m : ℕ} (hm : 1 ≤ m) (Ntop Nlow : ℕ) (T : ℕ) :
    ∃ c : ℕ, off (lazyBatch m Ntop Nlow) T ≤ c * Ntop + T * Nlow ∧ m * c < T + m := by
  induction T with
  | zero => exact ⟨0, by simp [off], by omega⟩
  | succ T ih =>
    obtain ⟨c, hc1, hc2⟩ := ih
    rw [off_succ]
    by_cases h : T % m = 0
    · rw [lazyBatch_top h]
      refine ⟨c + 1, by nlinarith, ?_⟩
      obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h
      have h1 : m * c < m * (q + 1) := by
        rw [hq] at hc2
        nlinarith
      have h2 : c ≤ q := Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left h1)
      have h3 : m * c ≤ m * q := Nat.mul_le_mul_left m h2
      rw [hq]
      nlinarith
    · rw [lazyBatch_low h]
      exact ⟨c, by nlinarith, by omega⟩

theorem off_lazyBatch_le_real {m : ℕ} (hm : 1 ≤ m) (Ntop Nlow : ℕ) (T : ℕ) :
    ((off (lazyBatch m Ntop Nlow) T : ℕ) : ℝ) ≤
      ((T : ℝ) / m + 1) * Ntop + (T : ℝ) * Nlow := by
  obtain ⟨c, hc1, hc2⟩ := off_lazyBatch_le hm Ntop Nlow T
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : ((off (lazyBatch m Ntop Nlow) T : ℕ) : ℝ) ≤ (c : ℝ) * Ntop + (T : ℝ) * Nlow := by
    exact_mod_cast hc1
  have h2 : (m : ℝ) * c < (T : ℝ) + m := by exact_mod_cast hc2
  have h3 : (c : ℝ) ≤ (T : ℝ) / m + 1 := by
    rw [div_add_one hm0.ne', le_div_iff₀ hm0]
    nlinarith
  have h4 : (0 : ℝ) ≤ Ntop := Nat.cast_nonneg _
  nlinarith

end HOTrap.LazyDescent

namespace HOTrap.LazyDescent

open Set Metric HOTrap HOTrap.Supplement HOTrap.ModelStationarity HOTrap.TrapDescent

variable {d : ℕ}

/-! ### Gradients of translates and the correction class -/

theorem gradient_shift_add {M J : EuclideanSpace ℝ (Fin d) → ℝ} (hM : Differentiable ℝ M)
    (hJ : Differentiable ℝ J) (s y : EuclideanSpace ℝ (Fin d)) :
    gradient (fun y => M (y - s) + J y) y = gradient M (y - s) + gradient J y := by
  unfold gradient
  rw [fderiv_fun_add ((differentiableAt_comp_sub s).mpr (hM _)) (hJ y), fderiv_comp_sub s,
    map_add]

theorem gradient_diff {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Differentiable ℝ f)
    (s y : EuclideanSpace ℝ (Fin d)) :
    gradient (fun y => f y - f (y - s)) y = gradient f y - gradient f (y - s) := by
  unfold gradient
  rw [fderiv_fun_sub (hf y) ((differentiableAt_comp_sub s).mpr (hf _)), fderiv_comp_sub s,
    map_sub]

/-- **The correction class.** If `f ∈ C^{n+1,β}(L)`, the difference `y ↦ f(y) − f(y − s)` has an
`n`-th derivative that is Lipschitz with constant `L ‖s‖^β`. -/
theorem corr_class_succ {n : ℕ} {β L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HolderClass (n + 1) β L f) (s : EuclideanSpace ℝ (Fin d)) :
    HolderClass n 1 (L * ‖s‖ ^ β) (fun y => f y - f (y - s)) := by
  obtain ⟨hfc, hfh⟩ := hf
  have hfn : ContDiff ℝ n f := hfc.of_le (by exact_mod_cast Nat.le_succ n)
  have hshift : ContDiff ℝ n (fun y => f (y - s)) :=
    hfn.comp (contDiff_id.sub contDiff_const)
  refine ⟨hfn.sub hshift, fun x y => ?_⟩
  have hD : ∀ z, iteratedFDeriv ℝ n (fun y => f y - f (y - s)) z =
      iteratedFDeriv ℝ n f z - iteratedFDeriv ℝ n f (z - s) := by
    intro z
    have h := iteratedFDeriv_sub_apply (𝕜 := ℝ) (i := n) (f := f) (g := fun y => f (y - s))
      (x := z) hfn.contDiffAt hshift.contDiffAt
    rw [iteratedFDeriv_comp_sub] at h
    exact h
  rw [hD x, hD y]
  have hdiff : Differentiable ℝ (fun z => iteratedFDeriv ℝ n f z) :=
    hfc.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self n)
  have hH : ∀ z, DifferentiableAt ℝ
      (fun z => iteratedFDeriv ℝ n f z - iteratedFDeriv ℝ n f (z - s)) z := fun z =>
    (hdiff z).sub ((differentiableAt_comp_sub s).mpr (hdiff _))
  have hbound : ∀ z, ‖fderiv ℝ
      (fun z => iteratedFDeriv ℝ n f z - iteratedFDeriv ℝ n f (z - s)) z‖ ≤ L * ‖s‖ ^ β := by
    intro z
    rw [fderiv_fun_sub (hdiff z) ((differentiableAt_comp_sub s).mpr (hdiff _)),
      fderiv_comp_sub s]
    have e : ‖fderiv ℝ (fun z => iteratedFDeriv ℝ n f z) z -
        fderiv ℝ (fun z => iteratedFDeriv ℝ n f z) (z - s)‖ =
        ‖iteratedFDeriv ℝ (n + 1) f z - iteratedFDeriv ℝ (n + 1) f (z - s)‖ := by
      rw [iteratedFDeriv_succ_eq_comp_left]
      simp only [Function.comp_apply]
      rw [← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map]
    rw [e]
    have h := hfh z (z - s)
    rwa [sub_sub_cancel] at h
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun z _ => hH z)
    (fun z _ => hbound z) convex_univ (mem_univ y) (mem_univ x)
  rw [Real.rpow_one]
  exact h

theorem corr_class {p : ℕ} (hp : 1 ≤ p) {β L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HolderClass p β L f) (s : EuclideanSpace ℝ (Fin d)) :
    HolderClass (p - 1) 1 (L * ‖s‖ ^ β) (fun y => f y - f (y - s)) := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
  exact corr_class_succ hf s

/-! ### The lazy model -/

/-- The lazy model at the pivot `x` in the phase of centre `a`: the model `M` retained from the
start of the phase, translated by `x − a`, plus the correction `J`. -/
noncomputable def lazyModel (M J : EuclideanSpace ℝ (Fin d) → ℝ)
    (x a : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) → ℝ :=
  fun y => M (y - (x - a)) + J y

theorem lazyModel_contDiff {M J : EuclideanSpace ℝ (Fin d) → ℝ} (hM : ContDiff ℝ 1 M)
    (hJ : ContDiff ℝ 1 J) (x a : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ 1 (lazyModel M J x a) :=
  (hM.comp (contDiff_id.sub contDiff_const)).add hJ

/-- The gradient error of the lazy model splits into the error of the retained model at the
translated point and the error of the correction. -/
theorem lazyModel_grad_error {M J f : EuclideanSpace ℝ (Fin d) → ℝ} (hM : ContDiff ℝ 1 M)
    (hJ : ContDiff ℝ 1 J) (x a y : EuclideanSpace ℝ (Fin d)) :
    ‖gradient (lazyModel M J x a) y - gradient f y‖ ≤
      ‖gradient M (y - (x - a)) - gradient f (y - (x - a))‖ +
        ‖gradient J y - (gradient f y - gradient f (y - (x - a)))‖ := by
  have h : gradient (lazyModel M J x a) y = gradient M (y - (x - a)) + gradient J y :=
    gradient_shift_add (hM.differentiable one_ne_zero) (hJ.differentiable one_ne_zero) (x - a) y
  rw [h]
  have e : gradient M (y - (x - a)) + gradient J y - gradient f y =
      (gradient M (y - (x - a)) - gradient f (y - (x - a))) +
        (gradient J y - (gradient f y - gradient f (y - (x - a)))) := by abel
  rw [e]
  exact norm_add_le _ _

/-! ### One move -/

/-- The move from the pivot `x` with the model `P`: a minimizer of the penalized model over the
cap `dom ∩ B(x, r)`, flagged when it lies strictly inside the ball. -/
noncomputable def move (dom : Set (EuclideanSpace ℝ (Fin d))) (ε r : ℝ)
    (P : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) × Bool :=
  (pick (dom ∩ closedBall x r) (penalizedModel P x ε) x,
    decide (‖pick (dom ∩ closedBall x r) (penalizedModel P x ε) x - x‖ < r))

theorem move_spec {dom : Set (EuclideanSpace ℝ (Fin d))} (hdomc : IsClosed dom)
    (hdomv : Convex ℝ dom) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ dom) {ε r : ℝ} (hr : 0 < r)
    {f P : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f) (hP : ContDiff ℝ 1 P)
    (hgrad : ∀ y ∈ dom ∩ closedBall x r, ‖gradient P y - gradient f y‖ ≤ ε / 8)
    {good : EuclideanSpace ℝ (Fin d) → Prop}
    (hgood : ∀ (P : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)),
      CkNear (dom ∩ closedBall x r) 1 P →
      (∀ y ∈ dom ∩ closedBall x r, ‖gradient P y - gradient f y‖ ≤ ε / 8) →
      z ∈ dom ∩ closedBall x r →
      (∀ y ∈ dom ∩ closedBall x r, penalizedModel P x ε z ≤ penalizedModel P x ε y) →
      ‖z - x‖ < r → good z) :
    (move dom ε r P x).1 ∈ dom ∧ ‖(move dom ε r P x).1 - x‖ ≤ r ∧
      ((move dom ε r P x).2 = true → good (move dom ε r P x).1) ∧
      ((move dom ε r P x).2 = false → f (move dom ε r P x).1 ≤ f x - 5 * ε / 8 * r) := by
  obtain ⟨hz, hmin, hdesc⟩ := round_core hdomc hdomv hx hr (ckNear_of_contDiff hf _)
    (ckNear_of_contDiff hP _) hgrad
  refine ⟨hz.1, ?_, fun hflag => ?_, fun hflag => ?_⟩
  · have h := hz.2
    rwa [mem_closedBall, dist_eq_norm] at h
  · exact hgood P _ (ckNear_of_contDiff hP _) hgrad hz hmin (of_decide_eq_true hflag)
  · exact hdesc (of_decide_eq_false hflag)

/-! ### The state and the two kinds of rounds -/

/-- The state of the lazy method: the pivot, the stop flag, the centre of the current phase and
the model retained from the start of the phase. -/
structure LState (d : ℕ) where
  piv : EuclideanSpace ℝ (Fin d)
  flag : Bool
  ctr : EuclideanSpace ℝ (Fin d)
  mdl : EuclideanSpace ℝ (Fin d) → ℝ

/-- A refresh round: a fresh model at the pivot, which becomes the centre of a new phase. -/
noncomputable def topNext {R : Type*} {Ntop : ℕ} (dom : Set (EuclideanSpace ℝ (Fin d)))
    (modelT : EuclideanSpace ℝ (Fin d) → (Fin Ntop → R) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ε r : ℝ) (s : LState d) (data : Fin Ntop → R) : LState d :=
  if s.flag = true then s
  else
    { piv := (move dom ε r (modelT s.piv data) s.piv).1
      flag := (move dom ε r (modelT s.piv data) s.piv).2
      ctr := s.piv
      mdl := modelT s.piv data }

/-- The queries of a reuse round: the low-degree nodes at the pivot and their translates to the
centre of the phase. -/
noncomputable def lowNodes {Nl : ℕ}
    (nodesL : EuclideanSpace ℝ (Fin d) → Fin Nl → EuclideanSpace ℝ (Fin d)) (s : LState d) :
    Fin (Nl + Nl) → EuclideanSpace ℝ (Fin d) :=
  Fin.append (nodesL s.piv) (fun i => nodesL s.piv i - (s.piv - s.ctr))

/-- A reuse round: the retained model is corrected by a low-degree model of the difference
`f − f(· − (x − a))`, whose data are differences of responses. -/
noncomputable def lowNext {R : Type*} [Sub R] {Nl : ℕ} (dom : Set (EuclideanSpace ℝ (Fin d)))
    (modelL : EuclideanSpace ℝ (Fin d) → (Fin Nl → R) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ε r : ℝ) (s : LState d) (data : Fin (Nl + Nl) → R) : LState d :=
  if s.flag = true then s
  else
    { piv := (move dom ε r (lazyModel s.mdl
        (modelL s.piv fun i => data (Fin.castAdd Nl i) - data (Fin.natAdd Nl i))
        s.piv s.ctr) s.piv).1
      flag := (move dom ε r (lazyModel s.mdl
        (modelL s.piv fun i => data (Fin.castAdd Nl i) - data (Fin.natAdd Nl i))
        s.piv s.ctr) s.piv).2
      ctr := s.ctr
      mdl := s.mdl }

/-- The lazy algorithm: `T` rounds; the rounds divisible by `m` refresh the model. -/
noncomputable def lazyAlg {R : Type*} [Inhabited R] [Sub R] {Ntop Nl : ℕ} (T m : ℕ)
    (dom : Set (EuclideanSpace ℝ (Fin d)))
    (nodesT : EuclideanSpace ℝ (Fin d) → Fin Ntop → EuclideanSpace ℝ (Fin d))
    (modelT : EuclideanSpace ℝ (Fin d) → (Fin Ntop → R) → EuclideanSpace ℝ (Fin d) → ℝ)
    (nodesL : EuclideanSpace ℝ (Fin d) → Fin Nl → EuclideanSpace ℝ (Fin d))
    (modelL : EuclideanSpace ℝ (Fin d) → (Fin Nl → R) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ε r : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) : StrictBatchAlg d R Unit :=
  machineAlg T (lazyBatch m Ntop (Nl + Nl)) (⟨x₀, false, x₀, fun _ => 0⟩ : LState d)
    (twoNodes (m := m) (fun s => nodesT s.piv) (lowNodes nodesL))
    (twoNext (m := m) (topNext dom modelT ε r) (lowNext dom modelL ε r))
    (fun s => s.piv)

/-! ### The invariant -/

/-- The invariant of the lazy loop after `k` rounds: the pivot is in the domain; a flagged pivot
is good; otherwise the objective has decreased `k` times by `η`, and inside a phase the pivot is
within `(k mod m) r` of the centre of the phase, whose retained model is accurate on `B(a, r)`. -/
def LInv (dom : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (good : EuclideanSpace ℝ (Fin d) → Prop) (x₀ : EuclideanSpace ℝ (Fin d)) (η r e₁ : ℝ)
    (m k : ℕ) (s : LState d) : Prop :=
  s.piv ∈ dom ∧ (s.flag = true → good s.piv) ∧
    (s.flag = false → f s.piv ≤ f x₀ - k * η ∧
      (k % m ≠ 0 → ‖s.piv - s.ctr‖ ≤ ((k % m : ℕ) : ℝ) * r ∧ ContDiff ℝ 1 s.mdl ∧
        ∀ u ∈ closedBall s.ctr r, ‖gradient s.mdl u - gradient f u‖ ≤ e₁))

theorem succ_mod_of_ne {m k : ℕ} (hm : 1 ≤ m) (h : (k + 1) % m ≠ 0) :
    (k + 1) % m = k % m + 1 := by
  have h1 : k % m < m := Nat.mod_lt k hm
  have h2 : (k + 1) % m = (k % m + 1) % m := (Nat.mod_add_mod k m 1).symm
  rcases Nat.lt_or_ge (k % m + 1) m with h3 | h3
  · rw [h2, Nat.mod_eq_of_lt h3]
  · have h4 : k % m + 1 = m := by omega
    rw [h2, h4, Nat.mod_self] at h
    exact absurd rfl h

theorem linv_stay {dom : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {good : EuclideanSpace ℝ (Fin d) → Prop} {x₀ : EuclideanSpace ℝ (Fin d)} {η r e₁ : ℝ}
    {m k : ℕ} {s : LState d} (h : LInv dom f good x₀ η r e₁ m k s) (hfl : s.flag = true) :
    LInv dom f good x₀ η r e₁ m (k + 1) s := by
  unfold LInv at h ⊢
  exact ⟨h.1, h.2.1, fun h0 => absurd hfl (by rw [h0]; simp)⟩

theorem linv_top {dom : Set (EuclideanSpace ℝ (Fin d))} (hdomc : IsClosed dom)
    (hdomv : Convex ℝ dom) {ε r e₁ : ℝ} (hr : 0 < r) (he₁ : e₁ ≤ ε / 8) {m k : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f)
    {good : EuclideanSpace ℝ (Fin d) → Prop} {x₀ : EuclideanSpace ℝ (Fin d)} {s : LState d}
    {P : EuclideanSpace ℝ (Fin d) → ℝ} (hPc : ContDiff ℝ 1 P)
    (hPacc : ∀ y ∈ closedBall s.piv r, ‖gradient P y - gradient f y‖ ≤ e₁)
    (hgood : ∀ x ∈ dom, ∀ (P : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)),
      CkNear (dom ∩ closedBall x r) 1 P →
      (∀ y ∈ dom ∩ closedBall x r, ‖gradient P y - gradient f y‖ ≤ ε / 8) →
      z ∈ dom ∩ closedBall x r →
      (∀ y ∈ dom ∩ closedBall x r, penalizedModel P x ε z ≤ penalizedModel P x ε y) →
      ‖z - x‖ < r → good z)
    (h : LInv dom f good x₀ (5 * ε / 8 * r) r e₁ m k s) (hfl : s.flag = false) :
    LInv dom f good x₀ (5 * ε / 8 * r) r e₁ m (k + 1)
      ⟨(move dom ε r P s.piv).1, (move dom ε r P s.piv).2, s.piv, P⟩ := by
  unfold LInv at h ⊢
  obtain ⟨hxd, -, h3⟩ := h
  obtain ⟨hdesc0, -⟩ := h3 hfl
  have hgrad : ∀ y ∈ dom ∩ closedBall s.piv r, ‖gradient P y - gradient f y‖ ≤ ε / 8 :=
    fun y hy => (hPacc y hy.2).trans he₁
  obtain ⟨hz, hzr, hg, hd⟩ := move_spec hdomc hdomv hxd hr hf hPc hgrad (hgood s.piv hxd)
  refine ⟨hz, hg, fun hflag => ⟨?_, fun hk1 => ⟨?_, hPc, hPacc⟩⟩⟩
  · have h1 := hd hflag
    push_cast
    linarith
  · have h1 : (1 : ℝ) ≤ (((k + 1) % m : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk1
    have h2 := mul_le_mul_of_nonneg_right h1 hr.le
    linarith

theorem linv_low {dom : Set (EuclideanSpace ℝ (Fin d))} (hdomc : IsClosed dom)
    (hdomv : Convex ℝ dom) {ε r e₁ e₂ : ℝ} (hr : 0 < r) (he : e₁ + e₂ ≤ ε / 8) {m k : ℕ}
    (hm : 1 ≤ m) (hk : k % m ≠ 0) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f)
    {good : EuclideanSpace ℝ (Fin d) → Prop} {x₀ : EuclideanSpace ℝ (Fin d)} {s : LState d}
    {J : EuclideanSpace ℝ (Fin d) → ℝ} (hJc : ContDiff ℝ 1 J)
    (hJacc : ∀ y ∈ closedBall s.piv r,
      ‖gradient J y - (gradient f y - gradient f (y - (s.piv - s.ctr)))‖ ≤ e₂)
    (hgood : ∀ x ∈ dom, ∀ (P : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)),
      CkNear (dom ∩ closedBall x r) 1 P →
      (∀ y ∈ dom ∩ closedBall x r, ‖gradient P y - gradient f y‖ ≤ ε / 8) →
      z ∈ dom ∩ closedBall x r →
      (∀ y ∈ dom ∩ closedBall x r, penalizedModel P x ε z ≤ penalizedModel P x ε y) →
      ‖z - x‖ < r → good z)
    (h : LInv dom f good x₀ (5 * ε / 8 * r) r e₁ m k s) (hfl : s.flag = false) :
    LInv dom f good x₀ (5 * ε / 8 * r) r e₁ m (k + 1)
      ⟨(move dom ε r (lazyModel s.mdl J s.piv s.ctr) s.piv).1,
        (move dom ε r (lazyModel s.mdl J s.piv s.ctr) s.piv).2, s.ctr, s.mdl⟩ := by
  unfold LInv at h ⊢
  obtain ⟨hxd, -, h3⟩ := h
  obtain ⟨hdesc0, h4⟩ := h3 hfl
  obtain ⟨hdist, hMc, hMacc⟩ := h4 hk
  have hPc := lazyModel_contDiff hMc hJc s.piv s.ctr
  have hgrad : ∀ y ∈ dom ∩ closedBall s.piv r,
      ‖gradient (lazyModel s.mdl J s.piv s.ctr) y - gradient f y‖ ≤ ε / 8 := by
    intro y hy
    have hy' : y - (s.piv - s.ctr) ∈ closedBall s.ctr r := by
      have h1 := hy.2
      rw [mem_closedBall, dist_eq_norm] at h1 ⊢
      have e : y - (s.piv - s.ctr) - s.ctr = y - s.piv := by abel
      rw [e]
      exact h1
    have h1 := lazyModel_grad_error (f := f) hMc hJc s.piv s.ctr y
    have h2 := hMacc _ hy'
    have h3 := hJacc y hy.2
    linarith
  obtain ⟨hz, hzr, hg, hd⟩ := move_spec hdomc hdomv hxd hr hf hPc hgrad (hgood s.piv hxd)
  refine ⟨hz, hg, fun hflag => ⟨?_, fun hk1 => ⟨?_, hMc, hMacc⟩⟩⟩
  · have h1 := hd hflag
    push_cast
    linarith
  · have hmod : (k + 1) % m = k % m + 1 := succ_mod_of_ne hm hk1
    rw [hmod]
    push_cast
    have htri : ‖(move dom ε r (lazyModel s.mdl J s.piv s.ctr) s.piv).1 - s.ctr‖ ≤
        ‖(move dom ε r (lazyModel s.mdl J s.piv s.ctr) s.piv).1 - s.piv‖ + ‖s.piv - s.ctr‖ := by
      have e : (move dom ε r (lazyModel s.mdl J s.piv s.ctr) s.piv).1 - s.ctr =
          ((move dom ε r (lazyModel s.mdl J s.piv s.ctr) s.piv).1 - s.piv) +
            (s.piv - s.ctr) := by abel
      rw [e]
      exact norm_add_le _ _
    linarith

/-! ### The guarantee of the lazy loop -/

/-- **The lazy loop.** Suppose the fresh model has gradient error `e₁` on every ball `B(x, r)`
and the correction model has error `e₂` on `B(x, r)` whenever `‖x − a‖ ≤ m r`, with
`e₁ + e₂ ≤ ε/8`, and that a minimizer of the penalized model strictly inside the ball is good.
If `T` moves would decrease the objective by more than the gap `Δ`, the lazy algorithm with
refresh period `m` returns a good point of the domain. -/
theorem lazy_loop {R : Type*} [Inhabited R] [Sub R] {Ntop Nl : ℕ}
    {dom : Set (EuclideanSpace ℝ (Fin d))} (hdomc : IsClosed dom) (hdomv : Convex ℝ dom)
    {ε r Δ e₁ e₂ : ℝ} (hr : 0 < r) {m : ℕ} (hm : 1 ≤ m)
    (nodesT : EuclideanSpace ℝ (Fin d) → Fin Ntop → EuclideanSpace ℝ (Fin d))
    (modelT : EuclideanSpace ℝ (Fin d) → (Fin Ntop → R) → EuclideanSpace ℝ (Fin d) → ℝ)
    (nodesL : EuclideanSpace ℝ (Fin d) → Fin Nl → EuclideanSpace ℝ (Fin d))
    (modelL : EuclideanSpace ℝ (Fin d) → (Fin Nl → R) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (oracle : EuclideanSpace ℝ (Fin d) → R)
    (good : EuclideanSpace ℝ (Fin d) → Prop) (hf : ContDiff ℝ 1 f) (he₂ : 0 ≤ e₂)
    (he : e₁ + e₂ ≤ ε / 8)
    (hTop : ∀ x, ContDiff ℝ 1 (modelT x fun i => oracle (nodesT x i)) ∧
      ∀ y ∈ closedBall x r,
        ‖gradient (modelT x fun i => oracle (nodesT x i)) y - gradient f y‖ ≤ e₁)
    (hLow : ∀ x a : EuclideanSpace ℝ (Fin d), ‖x - a‖ ≤ m * r →
      ContDiff ℝ 1 (modelL x fun i => oracle (nodesL x i) - oracle (nodesL x i - (x - a))) ∧
      ∀ y ∈ closedBall x r,
        ‖gradient (modelL x fun i => oracle (nodesL x i) - oracle (nodesL x i - (x - a))) y -
          (gradient f y - gradient f (y - (x - a)))‖ ≤ e₂)
    (hgood : ∀ x ∈ dom, ∀ (P : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)),
      CkNear (dom ∩ closedBall x r) 1 P →
      (∀ y ∈ dom ∩ closedBall x r, ‖gradient P y - gradient f y‖ ≤ ε / 8) →
      z ∈ dom ∩ closedBall x r →
      (∀ y ∈ dom ∩ closedBall x r, penalizedModel P x ε z ≤ penalizedModel P x ε y) →
      ‖z - x‖ < r → good z)
    (x₀ : EuclideanSpace ℝ (Fin d)) (hx₀ : x₀ ∈ dom) (hgap : ∀ y ∈ dom, f x₀ - f y ≤ Δ)
    (T : ℕ) (hT : Δ < T * (5 * ε / 8 * r)) :
    (lazyAlg T m dom nodesT modelT nodesL modelL ε r x₀).run oracle () ∈ dom ∧
      good ((lazyAlg T m dom nodesT modelT nodesL modelL ε r x₀).run oracle ()) := by
  have hinv : ∀ k, LInv dom f good x₀ (5 * ε / 8 * r) r e₁ m k
      (traj (lazyBatch m Ntop (Nl + Nl)) (⟨x₀, false, x₀, fun _ => 0⟩ : LState d)
        (twoNodes (m := m) (fun s => nodesT s.piv) (lowNodes nodesL))
        (twoNext (m := m) (topNext dom modelT ε r) (lowNext dom modelL ε r)) oracle k) := by
    refine traj_invariant _ _ _ _ oracle (LInv dom f good x₀ (5 * ε / 8 * r) r e₁ m) ?_ ?_
    · unfold LInv
      exact ⟨hx₀, fun h => absurd h (by simp), fun _ => ⟨by simp,
        fun h => absurd (Nat.zero_mod m) h⟩⟩
    · intro k s hs
      by_cases hk : k % m = 0
      · rw [two_step_top _ _ _ _ oracle hk s]
        unfold topNext
        by_cases hfl : s.flag = true
        · rw [if_pos hfl]
          exact linv_stay hs hfl
        · rw [if_neg hfl]
          obtain ⟨hPc, hPacc⟩ := hTop s.piv
          exact linv_top hdomc hdomv hr (by linarith) hf hPc hPacc hgood hs
            (Bool.eq_false_iff.mpr hfl)
      · rw [two_step_low _ _ _ _ oracle hk s]
        unfold lowNext
        by_cases hfl : s.flag = true
        · rw [if_pos hfl]
          exact linv_stay hs hfl
        · rw [if_neg hfl]
          have hfl' : s.flag = false := Bool.eq_false_iff.mpr hfl
          have hdist : ‖s.piv - s.ctr‖ ≤ m * r := by
            have hs' := hs
            unfold LInv at hs'
            have h1 := ((hs'.2.2 hfl').2 hk).1
            have h2 : ((k % m : ℕ) : ℝ) ≤ m := by exact_mod_cast (Nat.mod_lt k hm).le
            have h3 := mul_le_mul_of_nonneg_right h2 hr.le
            linarith
          obtain ⟨hJc, hJacc⟩ := hLow s.piv s.ctr hdist
          simp only [lowNodes, Fin.append_left, Fin.append_right]
          exact linv_low hdomc hdomv hr he hm hk hf hJc hJacc hgood hs hfl'
  unfold LInv at hinv
  unfold lazyAlg
  rw [run_eq]
  obtain ⟨hd, hg, hdesc⟩ := hinv T
  refine ⟨hd, ?_⟩
  by_contra hng
  have hfl : _ = false := Bool.eq_false_iff.mpr (fun h => hng (hg h))
  have h1 := (hdesc hfl).1
  have h2 := hgap _ hd
  linarith

end HOTrap.LazyDescent

namespace HOTrap.LazyDescent

open Set Metric HOTrap HOTrap.ModelStationarity HOTrap.TrapDescent

variable {d : ℕ}

/-! ### Reconstruction on a ball -/

/-- The centre of a ball is an interior point, and the largest distance to the centre is at most
the radius. -/
theorem ball_data (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    x ∈ interior (closedBall x r) ∧
      ∃ ρ : ℝ, IsGreatest ((fun y => ‖y - x‖) '' closedBall x r) ρ ∧ 0 ≤ ρ ∧ ρ ≤ r := by
  have hxS : x ∈ closedBall x r := mem_closedBall_self hr.le
  have hcont : Continuous fun y : EuclideanSpace ℝ (Fin d) => ‖y - x‖ := by fun_prop
  obtain ⟨ρ, hρ⟩ := ((isCompact_closedBall x r).image hcont).exists_isGreatest
    ⟨_, mem_image_of_mem _ hxS⟩
  obtain ⟨y, hy, hyρ⟩ := hρ.1
  refine ⟨mem_interior.mpr ⟨ball x r, ball_subset_closedBall, isOpen_ball, mem_ball_self hr⟩,
    ρ, hρ, ?_, ?_⟩
  · rw [← hyρ]
    exact norm_nonneg _
  · rw [← hyρ]
    show ‖y - x‖ ≤ r
    rw [← dist_eq_norm]
    exact hy

/-- **Value package on a ball.** There are `binom(d+p, p)` nodes and a reconstruction map from
the values at these nodes such that, for every `f ∈ C^{p,β}(L)`, the model is smooth and its
gradient error on `B(x, r)` is at most `gradConst p β · L · r^{p+β−1}`. -/
theorem ball_value_package {p : ℕ} (hp : 1 ≤ p) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    ∃ (nodes : Fin ((d + p).choose p) → EuclideanSpace ℝ (Fin d))
      (model : (Fin ((d + p).choose p) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ),
      ∀ (L : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ), 0 ≤ L → HolderClass p β L f →
        ContDiff ℝ 1 (model fun i => f (nodes i)) ∧
        ∀ y ∈ closedBall x r,
          ‖gradient (model fun i => f (nodes i)) y - gradient f y‖ ≤
            gradConst p β * L * r ^ ((p : ℝ) + β - 1) := by
  obtain ⟨hc, ρ, hρ, hρ0, hρr⟩ := ball_data x hr
  have hSc : IsCompact (closedBall x r) := isCompact_closedBall x r
  have hSv : Convex ℝ (closedBall x r) := convex_closedBall x r
  obtain ⟨X, ℓ, hXS, hcard, -, hℓ, hcX, hrec⟩ :=
    (HOTrap.proposition_A_5.{0} hp β hβ0 hβ1 _ hSc hSv x hc ρ hρ).1
  obtain ⟨e⟩ : Nonempty (X ≃ Fin ((d + p).choose p)) := ⟨X.equivFinOfCardEq hcard⟩
  refine ⟨fun i => ((e.symm i : X) : EuclideanSpace ℝ (Fin d)),
    fun data => interpolant ℓ (fun v => data (e v)), fun L f hL hf => ?_⟩
  simp only [Equiv.symm_apply_apply]
  obtain ⟨Λ₀, Λ₁, hΛ₀, hΛ₁⟩ := exists_stability_bounds hSc (fun v => hℓ.1 v)
  obtain ⟨-, -, -, hder⟩ := hrec ℝ f (fun v : X => f v) L 0 Λ₀ Λ₁ hL le_rfl
    (holderNear_of_class hf _) (fun v => by simp) hΛ₀ hΛ₁
  have hPsm : ContDiff ℝ 1 (interpolant ℓ (fun v : X => f v)) := by
    show ContDiff ℝ 1 (fun y => ∑ i, ℓ i y • f i)
    exact ContDiff.sum fun i _ => (contDiff_of_mem_polyLE 1 (hℓ.1 i)).smul contDiff_const
  refine ⟨hPsm, fun y hy => ?_⟩
  have hfd : DifferentiableAt ℝ f y :=
    ((contDiff_one_of_class hp hf).differentiable one_ne_zero).differentiableAt
  rw [norm_gradient_sub, ← fderiv_fun_sub (hPsm.differentiable one_ne_zero).differentiableAt hfd]
  refine (hder y hy).trans ?_
  have hcast : (((p - 1 : ℕ) : ℝ) + β) = (p : ℝ) + β - 1 := by
    rw [Nat.cast_sub hp, Nat.cast_one]
    ring
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hpow : ρ ^ ((p : ℝ) + β - 1) ≤ r ^ ((p : ℝ) + β - 1) :=
    Real.rpow_le_rpow hρ0 hρr (by linarith)
  have ha1 := taylorConst_nonneg (p - 1) hβ0
  have ha2 := taylorConst_nonneg (p - 2) hβ0
  have hA : 3 / 2 * taylorConst (p - 1) β ≤ gradConst p β := by
    unfold gradConst
    linarith
  have hG : 0 ≤ gradConst p β := le_trans zero_le_one (one_le_gradConst p hβ0)
  have h1 : 3 / 2 * taylorConst (p - 1) β * L * ρ ^ ((p : ℝ) + β - 1) ≤
      gradConst p β * L * r ^ ((p : ℝ) + β - 1) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hA hL) hpow (Real.rpow_nonneg hρ0 _)
      (mul_nonneg hG hL)
  rw [hcast, mul_zero, add_zero]
  exact h1

/-- **Gradient package on a ball.** The same with `binom(d+p-1, p-1)` gradient queries. -/
theorem ball_grad_package {p : ℕ} (hp : 1 ≤ p) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    ∃ (nodes : Fin ((d + p - 1).choose (p - 1)) → EuclideanSpace ℝ (Fin d))
      (model : (Fin ((d + p - 1).choose (p - 1)) → EuclideanSpace ℝ (Fin d)) →
        EuclideanSpace ℝ (Fin d) → ℝ),
      ∀ (L : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ), 0 ≤ L → HolderClass p β L f →
        ContDiff ℝ 1 (model fun i => gradient f (nodes i)) ∧
        ∀ y ∈ closedBall x r,
          ‖gradient (model fun i => gradient f (nodes i)) y - gradient f y‖ ≤
            gradConst p β * L * r ^ ((p : ℝ) + β - 1) := by
  obtain ⟨hc, ρ, hρ, hρ0, hρr⟩ := ball_data x hr
  have hSc : IsCompact (closedBall x r) := isCompact_closedBall x r
  have hSv : Convex ℝ (closedBall x r) := convex_closedBall x r
  obtain ⟨X, ℓ, hcX, hXS, hcard, -, hℓ, -, hmain⟩ :=
    HOTrap.corollary_A_8 hp β hβ0 hβ1 _ hSc hSv x hc ρ hρ ((p : ℝ) + β) rfl
  obtain ⟨e⟩ : Nonempty (X ≃ Fin ((d + p - 1).choose (p - 1))) := ⟨X.equivFinOfCardEq hcard⟩
  refine ⟨fun i => ((e.symm i : X) : EuclideanSpace ℝ (Fin d)),
    fun data => lineIntegralModel (interpolant ℓ (fun v => data (e v))) x,
    fun L f hL hf => ?_⟩
  simp only [Equiv.symm_apply_apply]
  obtain ⟨hmem, -, -, h2, h1, -⟩ := hmain f L 0 (fun v : X => gradient f v) hL le_rfl
    (holderNear_of_class hf _) (fun v => by simp)
  have hPsm : ContDiff ℝ 1
      (lineIntegralModel (interpolant ℓ (fun v : X => gradient f v)) x) :=
    contDiff_of_mem_polyLE 1 hmem
  refine ⟨hPsm, fun y hy => ?_⟩
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hpow : ρ ^ ((p : ℝ) + β - 1) ≤ r ^ ((p : ℝ) + β - 1) :=
    Real.rpow_le_rpow hρ0 hρr (by linarith)
  have ha1 := taylorConst_nonneg (p - 1) hβ0
  have ha2 := taylorConst_nonneg (p - 2) hβ0
  have hG : 0 ≤ gradConst p β := le_trans zero_le_one (one_le_gradConst p hβ0)
  have hρpow : 0 ≤ ρ ^ ((p : ℝ) + β - 1) := Real.rpow_nonneg hρ0 _
  obtain h1p | hp2 : p = 1 ∨ 2 ≤ p := by omega
  · have hb := (h1 h1p).2.1 y hy
    have hpe : (p : ℝ) + β - 1 = β := by
      rw [h1p]
      push_cast
      ring
    rw [hpe] at hpow hρpow ⊢
    have hA : (1 : ℝ) ≤ gradConst p β := one_le_gradConst p hβ0
    have h3 : L * ρ ^ β ≤ gradConst p β * L * r ^ β := by
      have h4 := mul_le_mul (mul_le_mul_of_nonneg_right hA hL) hpow hρpow (mul_nonneg hG hL)
      rw [one_mul] at h4
      exact h4
    linarith
  · obtain ⟨Λ₀, Λ₁, hΛ₀, hΛ₁⟩ := exists_stability_bounds hSc (fun v => hℓ.1 v)
    have hb := (h2 hp2 Λ₀ Λ₁ hΛ₀ hΛ₁).2.1 y hy
    have hA : 2 * taylorConst (p - 1) β + taylorConst (p - 2) β ≤ gradConst p β := by
      unfold gradConst
      linarith
    have h3 : (2 * taylorConst (p - 1) β + taylorConst (p - 2) β) * L *
        ρ ^ ((p : ℝ) + β - 1) ≤ gradConst p β * L * r ^ ((p : ℝ) + β - 1) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hA hL) hpow hρpow (mul_nonneg hG hL)
    rw [mul_zero, add_zero] at hb
    exact hb.trans h3

/-! ### The correction models -/

/-- **Low-degree value package.** For the correction, whose class is `C^{p−1,1}`, the degree
drops to `p − 1`: `binom(d+p−1, p−1)` values and gradient error `gradConst (p−1) 1 · L' · r^{p−1}`. -/
theorem low_value_package {p : ℕ} (hp : 2 ≤ p) (x : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr : 0 < r) :
    ∃ (nodes : Fin ((d + (p - 1)).choose (p - 1)) → EuclideanSpace ℝ (Fin d))
      (model : (Fin ((d + (p - 1)).choose (p - 1)) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ),
      ∀ (L' : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ), 0 ≤ L' → HolderClass (p - 1) 1 L' g →
        ContDiff ℝ 1 (model fun i => g (nodes i)) ∧
        ∀ y ∈ closedBall x r,
          ‖gradient (model fun i => g (nodes i)) y - gradient g y‖ ≤
            gradConst (p - 1) 1 * L' * r ^ ((p : ℝ) - 1) := by
  obtain ⟨nodes, model, h⟩ :=
    ball_value_package (p := p - 1) (by omega) one_pos le_rfl x hr
  refine ⟨nodes, model, fun L' g hL' hg => ?_⟩
  have hcast : ((p - 1 : ℕ) : ℝ) + 1 - 1 = (p : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    ring
  have h1 := h L' g hL' hg
  rw [hcast] at h1
  exact h1

/-- **Low-degree gradient package.** `binom(d+p−2, p−2)` gradients for the correction. -/
theorem low_grad_package {p : ℕ} (hp : 2 ≤ p) (x : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr : 0 < r) :
    ∃ (nodes : Fin ((d + (p - 1) - 1).choose (p - 1 - 1)) → EuclideanSpace ℝ (Fin d))
      (model : (Fin ((d + (p - 1) - 1).choose (p - 1 - 1)) → EuclideanSpace ℝ (Fin d)) →
        EuclideanSpace ℝ (Fin d) → ℝ),
      ∀ (L' : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ), 0 ≤ L' → HolderClass (p - 1) 1 L' g →
        ContDiff ℝ 1 (model fun i => gradient g (nodes i)) ∧
        ∀ y ∈ closedBall x r,
          ‖gradient (model fun i => gradient g (nodes i)) y - gradient g y‖ ≤
            gradConst (p - 1) 1 * L' * r ^ ((p : ℝ) - 1) := by
  obtain ⟨nodes, model, h⟩ :=
    ball_grad_package (p := p - 1) (by omega) one_pos le_rfl x hr
  refine ⟨nodes, model, fun L' g hL' hg => ?_⟩
  have hcast : ((p - 1 : ℕ) : ℝ) + 1 - 1 = (p : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    ring
  have h1 := h L' g hL' hg
  rw [hcast] at h1
  exact h1

end HOTrap.LazyDescent

namespace HOTrap.LazyDescent

open Set Metric HOTrap HOTrap.Supplement HOTrap.ModelStationarity HOTrap.TrapDescent

variable {d : ℕ}

/-! ### Radius and number of rounds -/

/-- The radius `r` and the number of rounds `T` for an accuracy constant `G`: the error
`G L r^{ν−1}` is at most `ε/8`, `T` moves would exhaust the gap, and `T` is at most the announced
bound. -/
theorem params_gen (G : ℝ) (hG : 0 < G) (ν : ℝ) (hν : 1 < ν) (L Δ ε : ℝ) (hL : 0 ≤ L)
    (hΔ : 0 ≤ Δ) (hε : 0 < ε) :
    ∃ (r : ℝ) (T : ℕ), 0 < r ∧ G * L * r ^ (ν - 1) ≤ ε / 8 ∧ Δ < T * (5 * ε / 8 * r) ∧
      (T : ℝ) ≤ 1 + 8 / 5 * (8 * G) ^ (1 / (ν - 1)) *
        (L ^ (1 / (ν - 1)) * Δ * ε ^ (-ν / (ν - 1))) := by
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = ν - 1 := ⟨_, rfl⟩
  rw [← hμ]
  have hμ0 : 0 < μ := by
    rw [hμ]
    linarith
  rcases hL.eq_or_lt with hL0 | hLpos
  · refine ⟨8 * Δ / (5 * ε) + 1, 1, by positivity, ?_, ?_, ?_⟩
    · rw [← hL0, mul_zero, zero_mul]
      positivity
    · have h : 5 * ε / 8 * (8 * Δ / (5 * ε) + 1) = Δ + 5 * ε / 8 := by
        field_simp
      rw [Nat.cast_one, one_mul, h]
      linarith
    · rw [← hL0, Real.zero_rpow (one_div_pos.mpr hμ0).ne']
      simp
  · obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 8 * G * L / ε := ⟨_, rfl⟩
    have hX0 : 0 < X := by
      rw [hX]
      positivity
    have hXθ : 0 < X ^ (1 / μ) := Real.rpow_pos_of_pos hX0 _
    have hXne : X ^ (1 / μ) ≠ 0 := hXθ.ne'
    have hεθ : 0 < ε ^ (1 / μ) := Real.rpow_pos_of_pos hε _
    have hεne : ε ^ (1 / μ) ≠ 0 := hεθ.ne'
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (X ^ (1 / μ))⁻¹ := ⟨_, rfl⟩
    have hr0 : 0 < r := by
      rw [hr]
      positivity
    refine ⟨r, ⌊8 * Δ / (5 * ε * r)⌋₊ + 1, hr0, ?_, ?_, ?_⟩
    · rw [hr, Real.inv_rpow hXθ.le, ← Real.rpow_mul hX0.le, one_div_mul_cancel hμ0.ne',
        Real.rpow_one, hX]
      apply le_of_eq
      field_simp
    · have hη : 0 < 5 * ε / 8 * r := by positivity
      have hfl := Nat.lt_floor_add_one (8 * Δ / (5 * ε * r))
      have hΔeq : Δ = 8 * Δ / (5 * ε * r) * (5 * ε / 8 * r) := by
        field_simp
      push_cast
      calc Δ = 8 * Δ / (5 * ε * r) * (5 * ε / 8 * r) := hΔeq
        _ < ((⌊8 * Δ / (5 * ε * r)⌋₊ : ℝ) + 1) * (5 * ε / 8 * r) :=
            mul_lt_mul_of_pos_right hfl hη
    · have hfl := Nat.floor_le (show 0 ≤ 8 * Δ / (5 * ε * r) by positivity)
      have hXpow : X ^ (1 / μ) = (8 * G) ^ (1 / μ) * L ^ (1 / μ) / ε ^ (1 / μ) := by
        rw [hX, Real.div_rpow (by positivity) hε.le, Real.mul_rpow (by positivity) hL]
      have hεpow : ε ^ (-ν / μ) = ε⁻¹ * (ε ^ (1 / μ))⁻¹ := by
        have h : -ν / μ = -1 + -(1 / μ) := by
          have hν' : ν = μ + 1 := by
            rw [hμ]
            ring
          rw [hν']
          field_simp
          ring
        rw [h, Real.rpow_add hε, Real.rpow_neg hε.le, Real.rpow_neg hε.le, Real.rpow_one]
      have key : 8 * Δ / (5 * ε * r) =
          8 / 5 * (8 * G) ^ (1 / μ) * (L ^ (1 / μ) * Δ * ε ^ (-ν / μ)) := by
        rw [hεpow, hr, hXpow]
        field_simp
      push_cast
      rw [← key]
      linarith

/-! ### Counting -/

/-- **The count.** With refresh period `D`, at most `τ ≤ 1 + c W K` rounds, `B D A` queries in a
refresh round and `2 B A` in a reuse round, the number of queries is at most
`B (4 + 3c) (D A + A W K)`. -/
theorem count_bound {D A W B c K τ Nt Nlw n : ℝ} (hD : 1 ≤ D) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hB : 0 ≤ B) (hc : 0 ≤ c) (hK : 0 ≤ K) (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1 + c * W * K)
    (hNt : Nt ≤ B * (D * A)) (hNl : Nlw ≤ 2 * B * A)
    (hn : n ≤ (τ / D + 1) * Nt + τ * Nlw) :
    n ≤ B * (4 + 3 * c) * (D * A + A * W * K) := by
  have hD0 : 0 < D := lt_of_lt_of_le one_pos hD
  have h1 : (τ / D + 1) * Nt ≤ (τ / D + 1) * (B * (D * A)) :=
    mul_le_mul_of_nonneg_left hNt (by positivity)
  have h2 : τ * Nlw ≤ τ * (2 * B * A) := mul_le_mul_of_nonneg_left hNl hτ0
  have h3 : (τ / D + 1) * (B * (D * A)) = B * A * (τ + D) := by
    field_simp
  have hBA : 0 ≤ B * A := mul_nonneg hB hA
  have h4 : B * A * τ ≤ B * A * (1 + c * W * K) := mul_le_mul_of_nonneg_left hτ hBA
  have h5 : 0 ≤ B * A * (D - 1) := mul_nonneg hBA (sub_nonneg.mpr hD)
  have h6 : 0 ≤ B * A * W * K := by positivity
  have h7 : 0 ≤ B * c * (D * A) := by positivity
  nlinarith

theorem choose_value_le (p : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    (((d + p).choose p : ℕ) : ℝ) ≤ ((p : ℝ) + 1) ^ p * (d : ℝ) ^ p := by
  have h1 : (d + p).choose p ≤ (d + p) ^ p := Nat.choose_le_pow _ _
  have h2 : d + p ≤ (p + 1) * d := by nlinarith
  have h3 : (d + p) ^ p ≤ ((p + 1) * d) ^ p := Nat.pow_le_pow_left h2 p
  calc (((d + p).choose p : ℕ) : ℝ) ≤ ((((p + 1) * d) ^ p : ℕ) : ℝ) := by
        exact_mod_cast h1.trans h3
    _ = ((p : ℝ) + 1) ^ p * (d : ℝ) ^ p := by
        push_cast
        rw [mul_pow]

theorem choose_grad_le (p : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    (((d + p - 1).choose (p - 1) : ℕ) : ℝ) ≤ ((p : ℝ) + 1) ^ p * (d : ℝ) ^ (p - 1) := by
  have h1 : (d + p - 1).choose (p - 1) ≤ (d + p - 1) ^ (p - 1) := Nat.choose_le_pow _ _
  have h2 : d + p - 1 ≤ (p + 1) * d := by
    have : d + p ≤ (p + 1) * d := by nlinarith
    omega
  have h3 : (d + p - 1) ^ (p - 1) ≤ ((p + 1) * d) ^ (p - 1) := Nat.pow_le_pow_left h2 (p - 1)
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  calc (((d + p - 1).choose (p - 1) : ℕ) : ℝ) ≤ ((((p + 1) * d) ^ (p - 1) : ℕ) : ℝ) := by
        exact_mod_cast h1.trans h3
    _ = ((p : ℝ) + 1) ^ (p - 1) * (d : ℝ) ^ (p - 1) := by
        push_cast
        rw [mul_pow]
    _ ≤ ((p : ℝ) + 1) ^ p * (d : ℝ) ^ (p - 1) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact pow_le_pow_right₀ (by linarith) (Nat.sub_le p 1)

theorem choose_low_value_le (p : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    (((d + (p - 1)).choose (p - 1) : ℕ) : ℝ) ≤ ((p : ℝ) + 1) ^ p * (d : ℝ) ^ (p - 1) := by
  have h1 := choose_value_le (p - 1) hd
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have h2 : (((p - 1 : ℕ) : ℝ) + 1) ^ (p - 1) ≤ ((p : ℝ) + 1) ^ p := by
    have h3 : (((p - 1 : ℕ) : ℝ) + 1) ≤ (p : ℝ) + 1 := by
      have : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.sub_le p 1
      linarith
    calc (((p - 1 : ℕ) : ℝ) + 1) ^ (p - 1) ≤ ((p : ℝ) + 1) ^ (p - 1) :=
          pow_le_pow_left₀ (by positivity) h3 _
      _ ≤ ((p : ℝ) + 1) ^ p := pow_le_pow_right₀ (by linarith) (Nat.sub_le p 1)
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))

theorem choose_low_grad_le {p : ℕ} (hp : 2 ≤ p) {d : ℕ} (hd : 1 ≤ d) :
    (((d + (p - 1) - 1).choose (p - 1 - 1) : ℕ) : ℝ) ≤
      ((p : ℝ) + 1) ^ p * (d : ℝ) ^ (p - 2) := by
  have h1 := choose_grad_le (p - 1) hd
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have h2 : (((p - 1 : ℕ) : ℝ) + 1) ^ (p - 1) ≤ ((p : ℝ) + 1) ^ p := by
    have h3 : (((p - 1 : ℕ) : ℝ) + 1) ≤ (p : ℝ) + 1 := by
      have : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.sub_le p 1
      linarith
    calc (((p - 1 : ℕ) : ℝ) + 1) ^ (p - 1) ≤ ((p : ℝ) + 1) ^ (p - 1) :=
          pow_le_pow_left₀ (by positivity) h3 _
      _ ≤ ((p : ℝ) + 1) ^ p := pow_le_pow_right₀ (by linarith) (Nat.sub_le p 1)
  have e : p - 1 - 1 = p - 2 := by omega
  rw [e] at h1 ⊢
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))

/-! ### One clause of the theorem -/

/-- **Lazy trapping or descent, one oracle and one domain.** Given the fresh and the low-degree
reconstruction packages on balls and the fact that interior minimizers are good, there is a
strict batched algorithm with refresh period `m`, `Ntop` queries in a refresh round and `2 Nl` in
a reuse round, running for at most `τ` rounds, which returns a good point of the domain; for
`Δ = 0` it makes no query and returns `x₀`. -/
theorem lazy_clause {R : Type*} [Inhabited R] [Sub R] {Ntop Nl : ℕ}
    {dom : Set (EuclideanSpace ℝ (Fin d))} (hdomc : IsClosed dom) (hdomv : Convex ℝ dom)
    {p : ℕ} (hp : 2 ≤ p) {β : ℝ} (hβ0 : 0 < β) {L Δ ε : ℝ} (hL : 0 ≤ L) (hΔ : 0 ≤ Δ)
    (hε : 0 < ε) {G₁ G₂ : ℝ} (hG₁ : 1 ≤ G₁) (hG₂ : 0 ≤ G₂)
    (orc : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → R)
    (good : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → Prop)
    (horc : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, HolderClass p β L f →
      ∀ s v : EuclideanSpace ℝ (Fin d),
        orc (fun y => f y - f (y - s)) v = orc f v - orc f (v - s))
    (hTopPack : ∀ (x : EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r →
      ∃ (nodes : Fin Ntop → EuclideanSpace ℝ (Fin d))
        (model : (Fin Ntop → R) → EuclideanSpace ℝ (Fin d) → ℝ),
        ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, HolderClass p β L f →
          ContDiff ℝ 1 (model fun i => orc f (nodes i)) ∧
          ∀ y ∈ closedBall x r,
            ‖gradient (model fun i => orc f (nodes i)) y - gradient f y‖ ≤
              G₁ * L * r ^ ((p : ℝ) + β - 1))
    (hLowPack : ∀ (x : EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r →
      ∃ (nodes : Fin Nl → EuclideanSpace ℝ (Fin d))
        (model : (Fin Nl → R) → EuclideanSpace ℝ (Fin d) → ℝ),
        ∀ (L' : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ), 0 ≤ L' → HolderClass (p - 1) 1 L' g →
          ContDiff ℝ 1 (model fun i => orc g (nodes i)) ∧
          ∀ y ∈ closedBall x r,
            ‖gradient (model fun i => orc g (nodes i)) y - gradient g y‖ ≤
              G₂ * L' * r ^ ((p : ℝ) - 1))
    (hgood : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, HolderClass p β L f → ∀ r : ℝ, ∀ x ∈ dom,
      ∀ (P : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)),
        CkNear (dom ∩ closedBall x r) 1 P →
        (∀ y ∈ dom ∩ closedBall x r, ‖gradient P y - gradient f y‖ ≤ ε / 8) →
        z ∈ dom ∩ closedBall x r →
        (∀ y ∈ dom ∩ closedBall x r, penalizedModel P x ε z ≤ penalizedModel P x ε y) →
        ‖z - x‖ < r → good f z)
    (m : ℕ) (hm : 1 ≤ m) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ (A : StrictBatchAlg d R Unit) (τ : ℝ), 0 ≤ τ ∧
      τ ≤ 1 + 8 / 5 * (8 * ((G₁ + G₂) * (m : ℝ) ^ β)) ^ (1 / ((p : ℝ) + β - 1)) *
        (L ^ (1 / ((p : ℝ) + β - 1)) * Δ * ε ^ (-((p : ℝ) + β) / ((p : ℝ) + β - 1))) ∧
      (A.numQueries : ℝ) ≤ (τ / m + 1) * Ntop + τ * ((Nl + Nl : ℕ) : ℝ) ∧
      ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, HolderClass p β L f → x₀ ∈ dom →
        (∀ y ∈ dom, f x₀ - f y ≤ Δ) →
        A.run (orc f) () ∈ dom ∧ good f (A.run (orc f) ()) ∧
        (Δ = 0 → A.numQueries = 0 ∧ A.run (orc f) () = x₀) := by
  have hp1 : 1 ≤ p := by omega
  have hpr : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hMβ : 1 ≤ (m : ℝ) ^ β := Real.one_le_rpow hm1 hβ0.le
  have hGG : 0 < G₁ + G₂ := by linarith
  have hGpos : 0 < (G₁ + G₂) * (m : ℝ) ^ β := mul_pos hGG (by linarith)
  have hKnn : 0 ≤ 8 / 5 * (8 * ((G₁ + G₂) * (m : ℝ) ^ β)) ^ (1 / ((p : ℝ) + β - 1)) *
      (L ^ (1 / ((p : ℝ) + β - 1)) * Δ * ε ^ (-((p : ℝ) + β) / ((p : ℝ) + β - 1))) := by
    have h1 : 0 ≤ (8 * ((G₁ + G₂) * (m : ℝ) ^ β)) ^ (1 / ((p : ℝ) + β - 1)) :=
      Real.rpow_nonneg (by positivity) _
    positivity
  by_cases hΔ0 : Δ = 0
  · refine ⟨⟨0, fun _ => 0, fun _ _ _ _ => x₀, fun _ _ => x₀⟩, 0, le_rfl, by linarith, ?_,
      fun f hf hx₀ hgap => ⟨hx₀, ?_, fun _ => ⟨?_, rfl⟩⟩⟩
    · have h0 : (StrictBatchAlg.numQueries
          (⟨0, fun _ => 0, fun _ _ _ _ => x₀, fun _ _ => x₀⟩ : StrictBatchAlg d R Unit)) = 0 := by
        simp [StrictBatchAlg.numQueries]
      rw [h0, Nat.cast_zero, zero_div, zero_add, one_mul, zero_mul, add_zero]
      exact Nat.cast_nonneg _
    · refine hgood f hf 1 x₀ hx₀ f x₀ (ckNear_of_contDiff (contDiff_one_of_class hp1 hf) _)
        (fun y _ => ?_) ⟨hx₀, mem_closedBall_self zero_le_one⟩ (fun y hy => ?_) (by simp)
      · rw [sub_self, norm_zero]
        positivity
      · show f x₀ - f x₀ + 3 * ε / 4 * ‖x₀ - x₀‖ ≤ f y - f x₀ + 3 * ε / 4 * ‖y - x₀‖
        have h1 := hgap y hy.1
        have h2 : 0 ≤ 3 * ε / 4 * ‖y - x₀‖ := by positivity
        simp only [sub_self, norm_zero, mul_zero, add_zero]
        rw [hΔ0] at h1
        linarith
    · simp [StrictBatchAlg.numQueries]
  · obtain ⟨r, T, hr, hacc, hT, hTle⟩ := params_gen ((G₁ + G₂) * (m : ℝ) ^ β) hGpos
      ((p : ℝ) + β) (by linarith) L Δ ε hL hΔ hε
    choose nodesT modelT hTp using fun x => hTopPack x r hr
    choose nodesL modelL hLp using fun x => hLowPack x r hr
    refine ⟨lazyAlg T m dom nodesT modelT nodesL modelL ε r x₀, T, Nat.cast_nonneg T, hTle,
      off_lazyBatch_le_real hm Ntop (Nl + Nl) T, fun f hf hx₀ hgap => ?_⟩
    have hfc : ContDiff ℝ 1 f := contDiff_one_of_class hp1 hf
    have hfd : Differentiable ℝ f := hfc.differentiable one_ne_zero
    have hρ : 0 ≤ r ^ ((p : ℝ) + β - 1) := Real.rpow_nonneg hr.le _
    have hρ' : 0 ≤ r ^ ((p : ℝ) - 1) := Real.rpow_nonneg hr.le _
    have hmrβ : 0 ≤ ((m : ℝ) * r) ^ β := Real.rpow_nonneg (by positivity) _
    have he₂ : 0 ≤ G₂ * (L * ((m : ℝ) * r) ^ β) * r ^ ((p : ℝ) - 1) := by positivity
    have he : G₁ * L * r ^ ((p : ℝ) + β - 1) +
        G₂ * (L * ((m : ℝ) * r) ^ β) * r ^ ((p : ℝ) - 1) ≤ ε / 8 := by
      have h1 : ((m : ℝ) * r) ^ β * r ^ ((p : ℝ) - 1) =
          (m : ℝ) ^ β * r ^ ((p : ℝ) + β - 1) := by
        rw [Real.mul_rpow hm0.le hr.le, mul_assoc, ← Real.rpow_add hr]
        congr 2
        ring
      have h2 : G₂ * (L * ((m : ℝ) * r) ^ β) * r ^ ((p : ℝ) - 1) =
          G₂ * L * ((m : ℝ) ^ β * r ^ ((p : ℝ) + β - 1)) := by
        rw [← h1]
        ring
      rw [h2]
      have h3 : 0 ≤ G₁ * L * r ^ ((p : ℝ) + β - 1) * ((m : ℝ) ^ β - 1) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hL) hρ) (sub_nonneg.mpr hMβ)
      linarith
    have hLow' : ∀ x a : EuclideanSpace ℝ (Fin d), ‖x - a‖ ≤ m * r →
        ContDiff ℝ 1 (modelL x fun i => orc f (nodesL x i) - orc f (nodesL x i - (x - a))) ∧
        ∀ y ∈ closedBall x r,
          ‖gradient (modelL x fun i => orc f (nodesL x i) - orc f (nodesL x i - (x - a))) y -
            (gradient f y - gradient f (y - (x - a)))‖ ≤
            G₂ * (L * ((m : ℝ) * r) ^ β) * r ^ ((p : ℝ) - 1) := by
      intro x a hxa
      have hg := corr_class hp1 hf (x - a)
      obtain ⟨hc, hacc'⟩ := hLp x (L * ‖x - a‖ ^ β) _ (by positivity) hg
      have hdata : (fun i => orc (fun y => f y - f (y - (x - a))) (nodesL x i)) =
          fun i => orc f (nodesL x i) - orc f (nodesL x i - (x - a)) :=
        funext fun i => horc f hf _ _
      rw [hdata] at hc hacc'
      refine ⟨hc, fun y hy => ?_⟩
      have h1 := hacc' y hy
      rw [gradient_diff hfd] at h1
      refine h1.trans ?_
      have h2 : ‖x - a‖ ^ β ≤ ((m : ℝ) * r) ^ β :=
        Real.rpow_le_rpow (norm_nonneg _) hxa hβ0.le
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hL) hG₂) hρ'
    obtain ⟨hdom, hg⟩ := lazy_loop hdomc hdomv hr hm nodesT modelT nodesL modelL f (orc f)
      (good f) hfc he₂ he (fun x => hTp x f hf) hLow'
      (fun x hx P z hP hgrad hz hmin hlt => hgood f hf r x hx P z hP hgrad hz hmin hlt)
      x₀ hx₀ hgap T hT
    exact ⟨hdom, hg, fun h => absurd h hΔ0⟩

end HOTrap.LazyDescent

open HOTrap HOTrap.Supplement HOTrap.TrapDescent HOTrap.LazyDescent

theorem solution (p : ℕ) (hp : 1 ≤ p) (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (d : ℕ) (hd : 1 ≤ d) (L Δ ε ν : ℝ), 0 ≤ L → 0 ≤ Δ → 0 < ε →
        ν = (p : ℝ) + β →
        ∀ x₀ : EuclideanSpace ℝ (Fin d),
          (∃ A : StrictBatchAlg d ℝ Unit,
            (A.numQueries : ℝ) ≤ C *
              ((d : ℝ) ^ p +
                Real.rpow (d : ℝ) ((p : ℝ) - 1 + β / (ν - 1)) *
                  Real.rpow L (1 / (ν - 1)) * Δ * Real.rpow ε (-ν / (ν - 1))) ∧
            ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, HOTrap.HolderClass p β L f →
              (∀ x, 0 ≤ f x) → (∀ y, f x₀ - f y ≤ Δ) →
              ‖gradient f (A.run f ())‖ ≤ ε ∧
                (Δ = 0 → A.numQueries = 0 ∧ A.run f () = x₀)) ∧
          (∃ A : StrictBatchAlg d (EuclideanSpace ℝ (Fin d)) Unit,
            (A.numQueries : ℝ) ≤ C *
              ((d : ℝ) ^ (p - 1) +
                Real.rpow (d : ℝ) ((p : ℝ) - 2 + β / (ν - 1)) *
                  Real.rpow L (1 / (ν - 1)) * Δ * Real.rpow ε (-ν / (ν - 1))) ∧
            ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, HOTrap.HolderClass p β L f →
              (∀ x, 0 ≤ f x) → (∀ y, f x₀ - f y ≤ Δ) →
              ‖gradient f (A.run (gradient f) ())‖ ≤ ε ∧
                (Δ = 0 → A.numQueries = 0 ∧ A.run (gradient f) () = x₀)) ∧
          (∃ A : StrictBatchAlg d ℝ Unit,
            (A.numQueries : ℝ) ≤ C *
              ((d : ℝ) ^ p +
                Real.rpow (d : ℝ) ((p : ℝ) - 1 + β / (ν - 1)) *
                  Real.rpow L (1 / (ν - 1)) * Δ * Real.rpow ε (-ν / (ν - 1))) ∧
            ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, HOTrap.HolderClass p β L f →
              (∀ y ∈ GeomDRSub.cube d, f x₀ - f y ≤ Δ) →
              x₀ ∈ GeomDRSub.cube d →
              A.run f () ∈ GeomDRSub.cube d ∧
              (∀ γ : ℝ, 0 < γ → ‖HOTrap.projGrad f γ (A.run f ())‖ ≤ ε) ∧
              (Δ = 0 → A.numQueries = 0 ∧ A.run f () = x₀)) ∧
          (∃ A : StrictBatchAlg d (EuclideanSpace ℝ (Fin d)) Unit,
            (A.numQueries : ℝ) ≤ C *
              ((d : ℝ) ^ (p - 1) +
                Real.rpow (d : ℝ) ((p : ℝ) - 2 + β / (ν - 1)) *
                  Real.rpow L (1 / (ν - 1)) * Δ * Real.rpow ε (-ν / (ν - 1))) ∧
            ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, HOTrap.HolderClass p β L f →
              (∀ y ∈ GeomDRSub.cube d, f x₀ - f y ≤ Δ) →
              x₀ ∈ GeomDRSub.cube d →
              A.run (gradient f) () ∈ GeomDRSub.cube d ∧
              (∀ γ : ℝ, 0 < γ →
                ‖HOTrap.projGrad f γ (A.run (gradient f) ())‖ ≤ ε) ∧
              (Δ = 0 → A.numQueries = 0 ∧ A.run (gradient f) () = x₀)) := by
  obtain ⟨C₁, hC₁, h51⟩ := HOTrap.Supplement.theorem_5_1 p hp β hβ0 hβ1
  have hG1 : 1 ≤ gradConst p β := one_le_gradConst p hβ0
  have hG2 : 1 ≤ gradConst (p - 1) 1 := one_le_gradConst (p - 1) one_pos
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 8 / 5 *
      (8 * (gradConst p β + gradConst (p - 1) 1)) ^ (1 / ((p : ℝ) + β - 1)) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    rw [hc]
    have h : 0 ≤ (8 * (gradConst p β + gradConst (p - 1) 1)) ^ (1 / ((p : ℝ) + β - 1)) :=
      Real.rpow_nonneg (by linarith) _
    positivity
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hB0 : 0 ≤ ((p : ℝ) + 1) ^ p := by positivity
  have hC'0 : 0 ≤ ((p : ℝ) + 1) ^ p * (4 + 3 * c) := by positivity
  refine ⟨C₁ + ((p : ℝ) + 1) ^ p * (4 + 3 * c), by linarith, ?_⟩
  intro d hd L Δ ε ν hL hΔ hε hν x₀
  subst hν
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = L ^ (1 / ((p : ℝ) + β - 1)) * Δ *
      ε ^ (-((p : ℝ) + β) / ((p : ℝ) + β - 1)) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hK]
    positivity
  -- the last step shared by all the clauses
  have hfin : ∀ (n Dq Y C' : ℝ), 0 ≤ Dq → 0 ≤ Y →
      C' ≤ C₁ + ((p : ℝ) + 1) ^ p * (4 + 3 * c) → n ≤ C' * (Dq + Y * K) →
      n ≤ (C₁ + ((p : ℝ) + 1) ^ p * (4 + 3 * c)) *
        (Dq + Y * L ^ (1 / ((p : ℝ) + β - 1)) * Δ *
          ε ^ (-((p : ℝ) + β) / ((p : ℝ) + β - 1))) := by
    intro n Dq Y C' hDq hY hC' h
    have e : Y * L ^ (1 / ((p : ℝ) + β - 1)) * Δ *
        ε ^ (-((p : ℝ) + β) / ((p : ℝ) + β - 1)) = Y * K := by
      rw [hK]
      ring
    rw [e]
    have hX : 0 ≤ Dq + Y * K := by positivity
    exact h.trans (mul_le_mul_of_nonneg_right hC' hX)
  simp only [Real.rpow_eq_pow]
  obtain h1 | hp2 : p = 1 ∨ 2 ≤ p := by omega
  · -- `p = 1`: the two bounds coincide with those of Theorem 5.1
    have h := h51 d hd L Δ ε ((p : ℝ) + β) hL hΔ hε rfl x₀
    simp only [Real.rpow_eq_pow] at h
    obtain ⟨c1, c2, c3, c4⟩ := h
    have hexp1 : (p : ℝ) - 1 + β / ((p : ℝ) + β - 1) = 1 := by
      rw [h1, Nat.cast_one, sub_self, zero_add, add_sub_cancel_left, div_self hβ0.ne']
    have hexp2 : (p : ℝ) - 2 + β / ((p : ℝ) + β - 1) = 0 := by
      rw [h1, Nat.cast_one, add_sub_cancel_left, div_self hβ0.ne']
      norm_num
    have hpow1 : (d : ℝ) ^ ((p : ℝ) - 1 + β / ((p : ℝ) + β - 1)) = (d : ℝ) ^ p := by
      rw [hexp1, Real.rpow_one, h1, pow_one]
    have hpow2 : (d : ℝ) ^ ((p : ℝ) - 2 + β / ((p : ℝ) + β - 1)) = (d : ℝ) ^ (p - 1) := by
      rw [hexp2, Real.rpow_zero, h1]
      norm_num
    have hconv : ∀ (n X : ℝ), 0 ≤ X →
        n ≤ C₁ * X * (1 + L ^ (1 / ((p : ℝ) + β - 1)) * Δ *
          ε ^ (-((p : ℝ) + β) / ((p : ℝ) + β - 1))) →
        n ≤ (C₁ + ((p : ℝ) + 1) ^ p * (4 + 3 * c)) *
          (X + X * L ^ (1 / ((p : ℝ) + β - 1)) * Δ *
            ε ^ (-((p : ℝ) + β) / ((p : ℝ) + β - 1))) := by
      intro n X hX h
      refine hfin n X X C₁ hX hX (by linarith) ?_
      have e : C₁ * X * (1 + L ^ (1 / ((p : ℝ) + β - 1)) * Δ *
          ε ^ (-((p : ℝ) + β) / ((p : ℝ) + β - 1))) = C₁ * (X + X * K) := by
        rw [hK]
        ring
      rw [← e]
      exact h
    refine ⟨?_, ?_, ?_, ?_⟩
    · obtain ⟨A, hA1, hA2⟩ := c1
      refine ⟨A, ?_, hA2⟩
      rw [hpow1]
      exact hconv _ _ (by positivity) hA1
    · obtain ⟨A, hA1, hA2⟩ := c2
      refine ⟨A, ?_, hA2⟩
      rw [hpow2]
      exact hconv _ _ (by positivity) hA1
    · obtain ⟨A, hA1, hA2⟩ := c3
      refine ⟨A, ?_, fun f hf hgap hx₀ => (hA2 f hf hgap hx₀).2⟩
      rw [hpow1]
      exact hconv _ _ (by positivity) hA1
    · obtain ⟨A, hA1, hA2⟩ := c4
      refine ⟨A, ?_, fun f hf hgap hx₀ => (hA2 f hf hgap hx₀).2⟩
      rw [hpow2]
      exact hconv _ _ (by positivity) hA1
  · -- `p ≥ 2`: the lazy scheme with refresh period `d`
    obtain ⟨W, hW⟩ : ∃ W : ℝ, W = (d : ℝ) ^ (β / ((p : ℝ) + β - 1)) := ⟨_, rfl⟩
    have hW0 : 0 ≤ W := by
      rw [hW]
      positivity
    have hτconv : ∀ τ : ℝ, τ ≤ 1 + 8 / 5 *
        (8 * ((gradConst p β + gradConst (p - 1) 1) * (d : ℝ) ^ β)) ^
          (1 / ((p : ℝ) + β - 1)) *
        (L ^ (1 / ((p : ℝ) + β - 1)) * Δ * ε ^ (-((p : ℝ) + β) / ((p : ℝ) + β - 1))) →
        τ ≤ 1 + c * W * K := by
      intro τ h
      have e : (8 * ((gradConst p β + gradConst (p - 1) 1) * (d : ℝ) ^ β)) ^
          (1 / ((p : ℝ) + β - 1)) =
          (8 * (gradConst p β + gradConst (p - 1) 1)) ^ (1 / ((p : ℝ) + β - 1)) * W := by
        rw [← mul_assoc, Real.mul_rpow (by linarith) (Real.rpow_nonneg hd0.le _),
          ← Real.rpow_mul hd0.le, hW]
        congr 2
        ring
      rw [e] at h
      have e2 : 1 + c * W * K = 1 + 8 / 5 *
          ((8 * (gradConst p β + gradConst (p - 1) 1)) ^ (1 / ((p : ℝ) + β - 1)) * W) *
          (L ^ (1 / ((p : ℝ) + β - 1)) * Δ * ε ^ (-((p : ℝ) + β) / ((p : ℝ) + β - 1))) := by
        rw [hc, hK]
        ring
      rw [e2]
      exact h
    have hDA : (d : ℝ) * (d : ℝ) ^ (p - 1) = (d : ℝ) ^ p := by
      rw [← pow_succ', Nat.sub_add_cancel hp]
    have hAW : (d : ℝ) ^ (p - 1) * W = (d : ℝ) ^ ((p : ℝ) - 1 + β / ((p : ℝ) + β - 1)) := by
      have e : (p : ℝ) - 1 = ((p - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hp, Nat.cast_one]
      rw [hW, Real.rpow_add hd0, e, Real.rpow_natCast]
    have hDA' : (d : ℝ) * (d : ℝ) ^ (p - 2) = (d : ℝ) ^ (p - 1) := by
      rw [← pow_succ', show p - 2 + 1 = p - 1 by omega]
    have hAW' : (d : ℝ) ^ (p - 2) * W = (d : ℝ) ^ ((p : ℝ) - 2 + β / ((p : ℝ) + β - 1)) := by
      have e : (p : ℝ) - 2 = ((p - 2 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hp2]
        norm_num
      rw [hW, Real.rpow_add hd0, e, Real.rpow_natCast]
    -- the count with function values
    have hcountV : ∀ (n τ : ℝ), 0 ≤ τ → τ ≤ 1 + c * W * K →
        n ≤ (τ / (d : ℝ) + 1) * (((d + p).choose p : ℕ) : ℝ) +
          τ * ((((d + (p - 1)).choose (p - 1) + (d + (p - 1)).choose (p - 1) : ℕ)) : ℝ) →
        n ≤ (C₁ + ((p : ℝ) + 1) ^ p * (4 + 3 * c)) *
          ((d : ℝ) ^ p + (d : ℝ) ^ ((p : ℝ) - 1 + β / ((p : ℝ) + β - 1)) *
            L ^ (1 / ((p : ℝ) + β - 1)) * Δ * ε ^ (-((p : ℝ) + β) / ((p : ℝ) + β - 1))) := by
      intro n τ hτ0 hτ hn
      have hNt : (((d + p).choose p : ℕ) : ℝ) ≤
          ((p : ℝ) + 1) ^ p * ((d : ℝ) * (d : ℝ) ^ (p - 1)) := by
        rw [hDA]
        exact choose_value_le p hd
      have hNl : ((((d + (p - 1)).choose (p - 1) + (d + (p - 1)).choose (p - 1) : ℕ)) : ℝ) ≤
          2 * ((p : ℝ) + 1) ^ p * (d : ℝ) ^ (p - 1) := by
        rw [Nat.cast_add]
        have h := choose_low_value_le p hd
        linarith
      have h := count_bound hd1 (by positivity) hW0 hB0 hc0 hK0 hτ0 hτ hNt hNl hn
      rw [hDA, hAW] at h
      exact hfin _ _ _ _ (by positivity) (by positivity) (by linarith) h
    -- the count with gradients
    have hcountG : ∀ (n τ : ℝ), 0 ≤ τ → τ ≤ 1 + c * W * K →
        n ≤ (τ / (d : ℝ) + 1) * (((d + p - 1).choose (p - 1) : ℕ) : ℝ) +
          τ * ((((d + (p - 1) - 1).choose (p - 1 - 1) +
            (d + (p - 1) - 1).choose (p - 1 - 1) : ℕ)) : ℝ) →
        n ≤ (C₁ + ((p : ℝ) + 1) ^ p * (4 + 3 * c)) *
          ((d : ℝ) ^ (p - 1) + (d : ℝ) ^ ((p : ℝ) - 2 + β / ((p : ℝ) + β - 1)) *
            L ^ (1 / ((p : ℝ) + β - 1)) * Δ * ε ^ (-((p : ℝ) + β) / ((p : ℝ) + β - 1))) := by
      intro n τ hτ0 hτ hn
      have hNt : (((d + p - 1).choose (p - 1) : ℕ) : ℝ) ≤
          ((p : ℝ) + 1) ^ p * ((d : ℝ) * (d : ℝ) ^ (p - 2)) := by
        rw [hDA']
        exact choose_grad_le p hd
      have hNl : ((((d + (p - 1) - 1).choose (p - 1 - 1) +
          (d + (p - 1) - 1).choose (p - 1 - 1) : ℕ)) : ℝ) ≤
          2 * ((p : ℝ) + 1) ^ p * (d : ℝ) ^ (p - 2) := by
        rw [Nat.cast_add]
        have h := choose_low_grad_le hp2 hd
        linarith
      have h := count_bound hd1 (by positivity) hW0 hB0 hc0 hK0 hτ0 hτ hNt hNl hn
      rw [hDA', hAW'] at h
      exact hfin _ _ _ _ (by positivity) (by positivity) (by linarith) h
    refine ⟨?_, ?_, ?_, ?_⟩
    · obtain ⟨A, τ, hτ0, hτ, hA1, hA2⟩ := lazy_clause (R := ℝ) (Ntop := (d + p).choose p)
        (Nl := (d + (p - 1)).choose (p - 1)) isClosed_univ convex_univ hp2 hβ0 hL hΔ hε hG1
        (le_trans zero_le_one hG2) (fun f => f) (fun f z => ‖gradient f z‖ ≤ ε)
        (fun f _ s v => rfl)
        (fun x r hr => by
          obtain ⟨nodes, model, h⟩ := ball_value_package hp hβ0 hβ1 x hr
          exact ⟨nodes, model, fun f hf => h L f hL hf⟩)
        (fun x r hr => low_value_package hp2 x hr)
        (fun f _ r x _ P z hP hgrad hz hmin hlt => good_univ hε hP hgrad hz hmin hlt) d hd x₀
      refine ⟨A, hcountV _ τ hτ0 (hτconv τ hτ) hA1, fun f hf _ hgap => ?_⟩
      obtain ⟨-, hg, h0⟩ := hA2 f hf (Set.mem_univ _) (fun y _ => hgap y)
      exact ⟨hg, h0⟩
    · obtain ⟨A, τ, hτ0, hτ, hA1, hA2⟩ := lazy_clause (R := EuclideanSpace ℝ (Fin d))
        (Ntop := (d + p - 1).choose (p - 1)) (Nl := (d + (p - 1) - 1).choose (p - 1 - 1))
        isClosed_univ convex_univ hp2 hβ0 hL hΔ hε hG1 (le_trans zero_le_one hG2)
        (fun f => gradient f) (fun f z => ‖gradient f z‖ ≤ ε)
        (fun f hf s v =>
          gradient_diff ((contDiff_one_of_class hp hf).differentiable one_ne_zero) s v)
        (fun x r hr => by
          obtain ⟨nodes, model, h⟩ := ball_grad_package hp hβ0 hβ1 x hr
          exact ⟨nodes, model, fun f hf => h L f hL hf⟩)
        (fun x r hr => low_grad_package hp2 x hr)
        (fun f _ r x _ P z hP hgrad hz hmin hlt => good_univ hε hP hgrad hz hmin hlt) d hd x₀
      refine ⟨A, hcountG _ τ hτ0 (hτconv τ hτ) hA1, fun f hf _ hgap => ?_⟩
      obtain ⟨-, hg, h0⟩ := hA2 f hf (Set.mem_univ _) (fun y _ => hgap y)
      exact ⟨hg, h0⟩
    · obtain ⟨A, τ, hτ0, hτ, hA1, hA2⟩ := lazy_clause (R := ℝ) (Ntop := (d + p).choose p)
        (Nl := (d + (p - 1)).choose (p - 1)) isClosed_cube convex_cube hp2 hβ0 hL hΔ hε hG1
        (le_trans zero_le_one hG2) (fun f => f)
        (fun f z => ∀ γ : ℝ, 0 < γ → ‖projGrad f γ z‖ ≤ ε)
        (fun f _ s v => rfl)
        (fun x r hr => by
          obtain ⟨nodes, model, h⟩ := ball_value_package hp hβ0 hβ1 x hr
          exact ⟨nodes, model, fun f hf => h L f hL hf⟩)
        (fun x r hr => low_value_package hp2 x hr)
        (fun f _ r x _ P z hP hgrad hz hmin hlt γ hγ =>
          good_cube hε hP hgrad hz hmin hlt γ hγ) d hd x₀
      exact ⟨A, hcountV _ τ hτ0 (hτconv τ hτ) hA1, fun f hf hgap hx₀ => hA2 f hf hx₀ hgap⟩
    · obtain ⟨A, τ, hτ0, hτ, hA1, hA2⟩ := lazy_clause (R := EuclideanSpace ℝ (Fin d))
        (Ntop := (d + p - 1).choose (p - 1)) (Nl := (d + (p - 1) - 1).choose (p - 1 - 1))
        isClosed_cube convex_cube hp2 hβ0 hL hΔ hε hG1 (le_trans zero_le_one hG2)
        (fun f => gradient f) (fun f z => ∀ γ : ℝ, 0 < γ → ‖projGrad f γ z‖ ≤ ε)
        (fun f hf s v =>
          gradient_diff ((contDiff_one_of_class hp hf).differentiable one_ne_zero) s v)
        (fun x r hr => by
          obtain ⟨nodes, model, h⟩ := ball_grad_package hp hβ0 hβ1 x hr
          exact ⟨nodes, model, fun f hf => h L f hL hf⟩)
        (fun x r hr => low_grad_package hp2 x hr)
        (fun f _ r x _ P z hP hgrad hz hmin hlt γ hγ =>
          good_cube hε hP hgrad hz hmin hlt γ hγ) d hd x₀
      exact ⟨A, hcountG _ τ hτ0 (hτconv τ hτ) hA1, fun f hf hgap hx₀ => hA2 f hf hx₀ hgap⟩

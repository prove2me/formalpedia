-- Prove2me | solution 1 for HOTrap.Supplement.theorem_5_1
-- status  : ACCEPTED   (prove)
-- author  : @Huanjian Zhou
-- created : 2026-12-08T10:02:30.144833+00:00
-- url     : https://prove2.me/submissions/2b87ac29-0b90-4a62-85f2-a0f3effc4a1b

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

/-!
# Theorem 5.1 (trapping or descent)

Zhou–Sugiyama–Suzuki, *Finding Stationary Points under Higher-Order Smoothness: Trapping Algorithms
and First-Order Lower Bounds*, arXiv:2610.02791, Theorem 5.1.

At a pivot `x` the algorithm reconstructs a polynomial model `P` on the cap
`Q = X ∩ B(x, r)` from one batch of values (Proposition A.5) or gradients (Corollary A.8), with
`‖∇P − ∇f‖ ≤ ε/8` on `Q`, and takes a minimizer `z` of `P(y) − P(x) + (3ε/4)‖y − x‖` over `Q`.
If `‖z − x‖ < r`, the first-order condition of Lemma 3.9 makes `z` an `ε`-stationary point (an
`ε`-KKT point on the cube). Otherwise `‖z − x‖ = r` and `f(z) ≤ f(x) − (5/8) ε r`, and the
pivot moves to `z`. A gap `Δ` allows fewer than `8Δ/(5εr) + 1` moves.

The file has four parts: the first-order lemmas of Lemma 3.9 (`HOTrap.ModelStationarity`), strict
batched algorithms driven by a state machine, the one-round analysis and the reconstruction
packages, and the choice of `r` and of the number of rounds.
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

namespace HOTrap.TrapDescent

open HOTrap HOTrap.Supplement

variable {d : ℕ} {R : Type*} [Inhabited R] {σ : Type*}

/-! ### Batched algorithms driven by a state machine -/

/-- The state of the machine, recomputed from a response transcript: round `r` reads the block
of `N` responses starting at position `r * N`. -/
noncomputable def stateOf (N : ℕ) (init : σ) (next : σ → (Fin N → R) → σ) : ℕ → List R → σ
  | 0, _ => init
  | r + 1, lst =>
      next (stateOf N init next r (lst.take (r * N)))
        (fun i => (lst.drop (r * N)).getD (i : ℕ) default)

/-- The strict batched algorithm with `T` rounds of `N` queries each: in every round it queries
the nodes of the current state, and at the end it returns the output of the final state. -/
noncomputable def machineAlg (T N : ℕ) (init : σ)
    (nodes : σ → Fin N → EuclideanSpace ℝ (Fin d)) (next : σ → (Fin N → R) → σ)
    (out : σ → EuclideanSpace ℝ (Fin d)) : StrictBatchAlg d R Unit where
  rounds := T
  batch := fun _ => N
  query := fun r _ lst i => nodes (stateOf N init next r lst) i
  output := fun _ lst => out (stateOf N init next T lst)

/-- The trajectory of the machine under an oracle. -/
noncomputable def traj (N : ℕ) (init : σ) (nodes : σ → Fin N → EuclideanSpace ℝ (Fin d))
    (next : σ → (Fin N → R) → σ) (oracle : EuclideanSpace ℝ (Fin d) → R) : ℕ → σ
  | 0 => init
  | r + 1 =>
      next (traj N init nodes next oracle r)
        (fun i => oracle (nodes (traj N init nodes next oracle r) i))

theorem answers_spec (T N : ℕ) (init : σ) (nodes : σ → Fin N → EuclideanSpace ℝ (Fin d))
    (next : σ → (Fin N → R) → σ) (out : σ → EuclideanSpace ℝ (Fin d))
    (oracle : EuclideanSpace ℝ (Fin d) → R) (r : ℕ) :
    ((machineAlg T N init nodes next out).answers oracle () r).length = r * N ∧
      stateOf N init next r ((machineAlg T N init nodes next out).answers oracle () r) =
        traj N init nodes next oracle r := by
  induction r with
  | zero => exact ⟨by simp [StrictBatchAlg.answers], rfl⟩
  | succ r ih =>
    obtain ⟨hlen, hst⟩ := ih
    have hans : (machineAlg T N init nodes next out).answers oracle () (r + 1) =
        (machineAlg T N init nodes next out).answers oracle () r ++
          List.ofFn (fun i : Fin N => oracle (nodes (traj N init nodes next oracle r) i)) := by
      show (machineAlg T N init nodes next out).answers oracle () r ++
          List.ofFn (fun i : Fin N => oracle (nodes (stateOf N init next r
            ((machineAlg T N init nodes next out).answers oracle () r)) i)) = _
      rw [hst]
    refine ⟨?_, ?_⟩
    · rw [hans, List.length_append, hlen, List.length_ofFn]
      ring
    · show next (stateOf N init next r
          (((machineAlg T N init nodes next out).answers oracle () (r + 1)).take (r * N)))
          (fun i : Fin N => (((machineAlg T N init nodes next out).answers oracle ()
            (r + 1)).drop (r * N)).getD (i : ℕ) default) =
        next (traj N init nodes next oracle r)
          (fun i => oracle (nodes (traj N init nodes next oracle r) i))
      rw [hans, List.take_left' hlen, List.drop_left' hlen, hst]
      congr 1
      funext i
      simp [List.getD_eq_getElem?_getD]

theorem run_eq (T N : ℕ) (init : σ) (nodes : σ → Fin N → EuclideanSpace ℝ (Fin d))
    (next : σ → (Fin N → R) → σ) (out : σ → EuclideanSpace ℝ (Fin d))
    (oracle : EuclideanSpace ℝ (Fin d) → R) :
    (machineAlg T N init nodes next out).run oracle () =
      out (traj N init nodes next oracle T) := by
  show out (stateOf N init next T ((machineAlg T N init nodes next out).answers oracle () T)) = _
  rw [(answers_spec T N init nodes next out oracle T).2]

theorem query_eq (T N : ℕ) (init : σ) (nodes : σ → Fin N → EuclideanSpace ℝ (Fin d))
    (next : σ → (Fin N → R) → σ) (out : σ → EuclideanSpace ℝ (Fin d))
    (oracle : EuclideanSpace ℝ (Fin d) → R) (r : ℕ) (i : Fin N) :
    (machineAlg T N init nodes next out).query r ()
        ((machineAlg T N init nodes next out).answers oracle () r) i =
      nodes (traj N init nodes next oracle r) i := by
  show nodes (stateOf N init next r
    ((machineAlg T N init nodes next out).answers oracle () r)) i = _
  rw [(answers_spec T N init nodes next out oracle r).2]

theorem numQueries_eq (T N : ℕ) (init : σ) (nodes : σ → Fin N → EuclideanSpace ℝ (Fin d))
    (next : σ → (Fin N → R) → σ) (out : σ → EuclideanSpace ℝ (Fin d)) :
    (machineAlg T N init nodes next out).numQueries = T * N := by
  simp [StrictBatchAlg.numQueries, machineAlg]

/-! ### The abstract descent loop -/

/-- The transition of the descent machine: a state is a pivot with a flag; a flagged state is
kept, an unflagged one is replaced by the result of one step. -/
noncomputable def descNext {N : ℕ}
    (step : EuclideanSpace ℝ (Fin d) → (Fin N → R) → EuclideanSpace ℝ (Fin d) × Bool)
    (s : EuclideanSpace ℝ (Fin d) × Bool) (data : Fin N → R) :
    EuclideanSpace ℝ (Fin d) × Bool :=
  if s.2 = true then s else step s.1 data

omit [Inhabited R] in
/-- Invariant of the descent loop: the pivot stays in the domain; a flagged pivot is good; an
unflagged pivot after `r` rounds has decreased the objective by `r η`. -/
theorem descent_invariant {N : ℕ} (nodes : EuclideanSpace ℝ (Fin d) → Fin N → EuclideanSpace ℝ (Fin d))
    (step : EuclideanSpace ℝ (Fin d) → (Fin N → R) → EuclideanSpace ℝ (Fin d) × Bool)
    (oracle : EuclideanSpace ℝ (Fin d) → R) (dom : Set (EuclideanSpace ℝ (Fin d)))
    (good : EuclideanSpace ℝ (Fin d) → Prop) (f : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (hx₀ : x₀ ∈ dom)
    (hstep : ∀ x ∈ dom, (step x (fun i => oracle (nodes x i))).1 ∈ dom ∧
      ((step x (fun i => oracle (nodes x i))).2 = true →
        good (step x (fun i => oracle (nodes x i))).1) ∧
      ((step x (fun i => oracle (nodes x i))).2 = false →
        f (step x (fun i => oracle (nodes x i))).1 ≤ f x - η))
    (r : ℕ) :
    (traj N (x₀, false) (fun s => nodes s.1) (descNext step) oracle r).1 ∈ dom ∧
      ((traj N (x₀, false) (fun s => nodes s.1) (descNext step) oracle r).2 = true →
        good (traj N (x₀, false) (fun s => nodes s.1) (descNext step) oracle r).1) ∧
      ((traj N (x₀, false) (fun s => nodes s.1) (descNext step) oracle r).2 = false →
        f (traj N (x₀, false) (fun s => nodes s.1) (descNext step) oracle r).1 ≤
          f x₀ - r * η) := by
  induction r with
  | zero =>
    refine ⟨hx₀, fun h => ?_, fun _ => ?_⟩
    · exact absurd h (by simp [traj])
    · simp [traj]
  | succ r ih =>
    obtain ⟨hdom, hgood, hdesc⟩ := ih
    have hrec : traj N (x₀, false) (fun s => nodes s.1) (descNext step) oracle (r + 1) =
        descNext step (traj N (x₀, false) (fun s => nodes s.1) (descNext step) oracle r)
          (fun i => oracle (nodes
            (traj N (x₀, false) (fun s => nodes s.1) (descNext step) oracle r).1 i)) := rfl
    rw [hrec]
    generalize traj N (x₀, false) (fun s => nodes s.1) (descNext step) oracle r = s at *
    by_cases hflag : s.2 = true
    · have hk : descNext step s (fun i => oracle (nodes s.1 i)) = s := by
        unfold descNext
        rw [if_pos hflag]
      rw [hk]
      refine ⟨hdom, hgood, fun h => ?_⟩
      rw [hflag] at h
      exact absurd h (by simp)
    · have hk : descNext step s (fun i => oracle (nodes s.1 i)) =
          step s.1 (fun i => oracle (nodes s.1 i)) := by
        unfold descNext
        rw [if_neg hflag]
      rw [hk]
      obtain ⟨h1, h2, h3⟩ := hstep s.1 hdom
      refine ⟨h1, h2, fun h => ?_⟩
      have h4 := h3 h
      have h5 := hdesc (by simpa using hflag)
      push_cast
      linarith

omit [Inhabited R] in
/-- If the total possible decrease `T η` exceeds the gap `Δ`, the final pivot is flagged, hence
good. -/
theorem descent_final {N : ℕ} (nodes : EuclideanSpace ℝ (Fin d) → Fin N → EuclideanSpace ℝ (Fin d))
    (step : EuclideanSpace ℝ (Fin d) → (Fin N → R) → EuclideanSpace ℝ (Fin d) × Bool)
    (oracle : EuclideanSpace ℝ (Fin d) → R) (dom : Set (EuclideanSpace ℝ (Fin d)))
    (good : EuclideanSpace ℝ (Fin d) → Prop) (f : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (hx₀ : x₀ ∈ dom)
    (hstep : ∀ x ∈ dom, (step x (fun i => oracle (nodes x i))).1 ∈ dom ∧
      ((step x (fun i => oracle (nodes x i))).2 = true →
        good (step x (fun i => oracle (nodes x i))).1) ∧
      ((step x (fun i => oracle (nodes x i))).2 = false →
        f (step x (fun i => oracle (nodes x i))).1 ≤ f x - η))
    (T : ℕ) (Δ : ℝ) (hgap : ∀ y ∈ dom, f x₀ - f y ≤ Δ) (hT : Δ < T * η) :
    good (traj N (x₀, false) (fun s => nodes s.1) (descNext step) oracle T).1 := by
  obtain ⟨hdom, hgood, hdesc⟩ :=
    descent_invariant nodes step oracle dom good f η x₀ hx₀ hstep T
  by_cases hflag : (traj N (x₀, false) (fun s => nodes s.1) (descNext step) oracle T).2 = true
  · exact hgood hflag
  · have h1 := hdesc (by simpa using hflag)
    have h2 := hgap _ hdom
    linarith

end HOTrap.TrapDescent

namespace HOTrap.TrapDescent

open Set Metric HOTrap HOTrap.Supplement HOTrap.ModelStationarity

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

/-- One step of the method at the pivot `x`: build the model from the responses, minimize the
penalized model over the cap `dom ∩ B(x, r)`, and flag the minimizer when it is not on the
sphere. -/
noncomputable def stepOf {R : Type*} {N : ℕ} (dom : Set (EuclideanSpace ℝ (Fin d)))
    (model : EuclideanSpace ℝ (Fin d) → (Fin N → R) → EuclideanSpace ℝ (Fin d) → ℝ) (ε r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (data : Fin N → R) : EuclideanSpace ℝ (Fin d) × Bool :=
  (pick (dom ∩ closedBall x r) (penalizedModel (model x data) x ε) x,
    decide (‖pick (dom ∩ closedBall x r) (penalizedModel (model x data) x ε) x - x‖ < r))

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

/-! ### Interior points of the caps -/

theorem univ_inner (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    (interior ((univ : Set (EuclideanSpace ℝ (Fin d))) ∩ closedBall x r)).Nonempty :=
  ⟨x, mem_interior.mpr ⟨ball x r, fun y hy => ⟨mem_univ y, ball_subset_closedBall hy⟩,
    isOpen_ball, mem_ball_self hr⟩⟩

theorem cube_inner {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ GeomDRSub.cube d) {r : ℝ}
    (hr : 0 < r) : (interior (GeomDRSub.cube d ∩ closedBall x r)).Nonempty := by
  obtain ⟨m, hm⟩ : ∃ m : EuclideanSpace ℝ (Fin d), ∀ i, m i = 1 / 2 :=
    ⟨WithLp.toLp 2 (fun _ => (1 / 2 : ℝ)), fun i => rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = min 1 (r / (2 * (‖m - x‖ + 1))) := ⟨_, rfl⟩
  have hpos : 0 < ‖m - x‖ + 1 := by positivity
  have ht0 : 0 < t := by
    rw [ht]
    exact lt_min one_pos (by positivity)
  have ht1 : t ≤ 1 := by
    rw [ht]
    exact min_le_left _ _
  have htr : t * ‖m - x‖ < r := by
    have h1 : t ≤ r / (2 * (‖m - x‖ + 1)) := by
      rw [ht]
      exact min_le_right _ _
    have h2 : r / (2 * (‖m - x‖ + 1)) * ‖m - x‖ < r := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg (m - x)]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) h2
  refine ⟨x + t • (m - x), mem_interior.mpr
    ⟨{y : EuclideanSpace ℝ (Fin d) | ∀ i, 0 < y i ∧ y i < 1} ∩ ball x r, ?_, ?_, ?_⟩⟩
  · intro y hy
    exact ⟨fun i => ⟨(hy.1 i).1.le, (hy.1 i).2.le⟩, ball_subset_closedBall hy.2⟩
  · refine IsOpen.inter ?_ isOpen_ball
    have h : {y : EuclideanSpace ℝ (Fin d) | ∀ i, 0 < y i ∧ y i < 1} = ⋂ i : Fin d,
        ({y : EuclideanSpace ℝ (Fin d) | 0 < y i} ∩
          {y : EuclideanSpace ℝ (Fin d) | y i < 1}) := by
      ext y
      constructor
      · intro hy
        exact mem_iInter.mpr fun i => hy i
      · intro hy i
        exact mem_iInter.mp hy i
    rw [h]
    exact isOpen_iInter_of_finite fun i =>
      (isOpen_lt continuous_const
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous).inter
      (isOpen_lt (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous
        continuous_const)
  · refine ⟨fun i => ?_, ?_⟩
    · have e : (x + t • (m - x)) i = x i + t * (1 / 2 - x i) := by simp [hm i]
      rw [e]
      obtain ⟨h0, h1⟩ := hx i
      have h2 := mul_nonneg (sub_nonneg.mpr ht1) h0
      have h3 := mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr h1)
      constructor <;> nlinarith
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht0]
      exact htr

/-! ### The guarantee of the loop -/

/-- **The descent loop.** Suppose that at every pivot of the domain the model built from the
oracle responses has gradient error at most `ε/8` on the cap, and that a minimizer of the
penalized model strictly inside the ball is good. If `T` moves would decrease the objective by
more than the gap `Δ`, then after `T` rounds the algorithm returns a good point of the domain, and
all its queries lie in the domain. -/
theorem loop_guarantee {R : Type*} [Inhabited R] {N : ℕ}
    {dom : Set (EuclideanSpace ℝ (Fin d))} (hdomc : IsClosed dom) (hdomv : Convex ℝ dom)
    {ε r Δ : ℝ} (hr : 0 < r)
    (nodes : EuclideanSpace ℝ (Fin d) → Fin N → EuclideanSpace ℝ (Fin d))
    (model : EuclideanSpace ℝ (Fin d) → (Fin N → R) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (oracle : EuclideanSpace ℝ (Fin d) → R)
    (good : EuclideanSpace ℝ (Fin d) → Prop)
    (hpack : ∀ x ∈ dom, (∀ i, nodes x i ∈ dom) ∧ CkNear (dom ∩ closedBall x r) 1 f ∧
      CkNear (dom ∩ closedBall x r) 1 (model x fun i => oracle (nodes x i)) ∧
      ∀ y ∈ dom ∩ closedBall x r,
        ‖gradient (model x fun i => oracle (nodes x i)) y - gradient f y‖ ≤ ε / 8)
    (hgood : ∀ x ∈ dom, ∀ (P : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)),
      CkNear (dom ∩ closedBall x r) 1 P →
      (∀ y ∈ dom ∩ closedBall x r, ‖gradient P y - gradient f y‖ ≤ ε / 8) →
      z ∈ dom ∩ closedBall x r →
      (∀ y ∈ dom ∩ closedBall x r, penalizedModel P x ε z ≤ penalizedModel P x ε y) →
      ‖z - x‖ < r → good z)
    (x₀ : EuclideanSpace ℝ (Fin d)) (hx₀ : x₀ ∈ dom) (hgap : ∀ y ∈ dom, f x₀ - f y ≤ Δ)
    (T : ℕ) (hT : Δ < T * (5 * ε / 8 * r)) :
    (∀ r' : ℕ, ∀ i : Fin N,
      (machineAlg T N (x₀, false) (fun s => nodes s.1) (descNext (stepOf dom model ε r))
        (fun s => s.1)).query r' ()
        ((machineAlg T N (x₀, false) (fun s => nodes s.1) (descNext (stepOf dom model ε r))
          (fun s => s.1)).answers oracle () r') i ∈ dom) ∧
      (machineAlg T N (x₀, false) (fun s => nodes s.1) (descNext (stepOf dom model ε r))
        (fun s => s.1)).run oracle () ∈ dom ∧
      good ((machineAlg T N (x₀, false) (fun s => nodes s.1) (descNext (stepOf dom model ε r))
        (fun s => s.1)).run oracle ()) := by
  have hstep : ∀ x ∈ dom,
      (stepOf dom model ε r x (fun i => oracle (nodes x i))).1 ∈ dom ∧
      ((stepOf dom model ε r x (fun i => oracle (nodes x i))).2 = true →
        good (stepOf dom model ε r x (fun i => oracle (nodes x i))).1) ∧
      ((stepOf dom model ε r x (fun i => oracle (nodes x i))).2 = false →
        f (stepOf dom model ε r x (fun i => oracle (nodes x i))).1 ≤ f x - 5 * ε / 8 * r) := by
    intro x hx
    obtain ⟨-, hf, hP, hgrad⟩ := hpack x hx
    obtain ⟨hz, hmin, hdesc⟩ := round_core hdomc hdomv hx hr hf hP hgrad
    refine ⟨hz.1, fun hflag => ?_, fun hflag => ?_⟩
    · exact hgood x hx _ _ hP hgrad hz hmin (of_decide_eq_true hflag)
    · exact hdesc (of_decide_eq_false hflag)
  refine ⟨fun r' i => ?_, ?_, ?_⟩
  · rw [query_eq]
    exact (hpack _ (descent_invariant nodes (stepOf dom model ε r) oracle dom good f
      (5 * ε / 8 * r) x₀ hx₀ hstep r').1).1 i
  · rw [run_eq]
    exact (descent_invariant nodes (stepOf dom model ε r) oracle dom good f
      (5 * ε / 8 * r) x₀ hx₀ hstep T).1
  · rw [run_eq]
    exact descent_final nodes (stepOf dom model ε r) oracle dom good f (5 * ε / 8 * r) x₀ hx₀
      hstep T Δ hgap hT

end HOTrap.TrapDescent

namespace HOTrap.TrapDescent

open Set Metric HOTrap HOTrap.Supplement HOTrap.ModelStationarity

variable {d : ℕ}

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

/-- A centre in the interior of the cap and the exact radius of the cap about it. -/
theorem cap_data {dom : Set (EuclideanSpace ℝ (Fin d))} (hdomc : IsClosed dom)
    {x : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hin : (interior (dom ∩ closedBall x r)).Nonempty) :
    ∃ (c : EuclideanSpace ℝ (Fin d)) (ρ : ℝ), c ∈ interior (dom ∩ closedBall x r) ∧
      IsGreatest ((fun y => ‖y - c‖) '' (dom ∩ closedBall x r)) ρ ∧ 0 ≤ ρ ∧ ρ ≤ 2 * r := by
  obtain ⟨c, hc⟩ := hin
  have hcS : c ∈ dom ∩ closedBall x r := interior_subset hc
  have hSc : IsCompact (dom ∩ closedBall x r) := (isCompact_closedBall x r).inter_left hdomc
  have hcont : Continuous fun y : EuclideanSpace ℝ (Fin d) => ‖y - c‖ := by fun_prop
  obtain ⟨ρ, hρ⟩ := (hSc.image hcont).exists_isGreatest ⟨_, mem_image_of_mem _ hcS⟩
  obtain ⟨y, hy, hyρ⟩ := hρ.1
  refine ⟨c, ρ, hc, hρ, ?_, ?_⟩
  · rw [← hyρ]
    exact norm_nonneg _
  · rw [← hyρ]
    have h1 : dist y x ≤ r := hy.2
    have h2 : dist c x ≤ r := hcS.2
    have h3 : ‖y - c‖ ≤ dist y x + dist x c := by
      rw [← dist_eq_norm]
      exact dist_triangle y x c
    rw [dist_comm x c] at h3
    linarith

/-! ### The model built from function values -/

/-- **Value package.** At a pivot of the domain there are `binom(d+p, p)` nodes in the cap and a
reconstruction map from the values at these nodes, such that for every objective of the class
the model is smooth and its gradient error on the cap is at most `ε/8`. -/
theorem value_package {p : ℕ} (hp : 1 ≤ p) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {dom : Set (EuclideanSpace ℝ (Fin d))} (hdomc : IsClosed dom) (hdomv : Convex ℝ dom)
    (hinner : ∀ x ∈ dom, ∀ r : ℝ, 0 < r → (interior (dom ∩ closedBall x r)).Nonempty)
    {L ε r : ℝ} (hL : 0 ≤ L) (hr : 0 < r)
    (hacc : gradConst p β * L * (2 * r) ^ ((p : ℝ) + β - 1) ≤ ε / 8)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∃ (nodes : Fin ((d + p).choose p) → EuclideanSpace ℝ (Fin d))
      (model : (Fin ((d + p).choose p) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ),
      x ∈ dom → (∀ i, nodes i ∈ dom) ∧
        ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, HolderClass p β L f →
          CkNear (dom ∩ closedBall x r) 1 (model fun i => f (nodes i)) ∧
          ∀ y ∈ dom ∩ closedBall x r,
            ‖gradient (model fun i => f (nodes i)) y - gradient f y‖ ≤ ε / 8 := by
  by_cases hx : x ∈ dom
  swap
  · exact ⟨fun _ => x, fun _ _ => 0, fun h => absurd h hx⟩
  obtain ⟨c, ρ, hc, hρ, hρ0, hρr⟩ := cap_data hdomc (hinner x hx r hr)
  have hSc : IsCompact (dom ∩ closedBall x r) := (isCompact_closedBall x r).inter_left hdomc
  have hSv : Convex ℝ (dom ∩ closedBall x r) := hdomv.inter (convex_closedBall x r)
  obtain ⟨X, ℓ, hXS, hcard, -, hℓ, hcX, hrec⟩ :=
    (HOTrap.proposition_A_5.{0} hp β hβ0 hβ1 _ hSc hSv c hc ρ hρ).1
  obtain ⟨e⟩ : Nonempty (X ≃ Fin ((d + p).choose p)) := ⟨X.equivFinOfCardEq hcard⟩
  refine ⟨fun i => ((e.symm i : X) : EuclideanSpace ℝ (Fin d)),
    fun data => interpolant ℓ (fun v => data (e v)),
    fun _ => ⟨fun i => (hXS (e.symm i).2).1, fun f hf => ?_⟩⟩
  simp only [Equiv.symm_apply_apply]
  obtain ⟨Λ₀, Λ₁, hΛ₀, hΛ₁⟩ := exists_stability_bounds hSc (fun v => hℓ.1 v)
  obtain ⟨-, -, -, hder⟩ := hrec ℝ f (fun v : X => f v) L 0 Λ₀ Λ₁ hL le_rfl
    (holderNear_of_class hf _) (fun v => by simp) hΛ₀ hΛ₁
  have hPsm : ContDiff ℝ 1 (interpolant ℓ (fun v : X => f v)) := by
    show ContDiff ℝ 1 (fun y => ∑ i, ℓ i y • f i)
    exact ContDiff.sum fun i _ => (contDiff_of_mem_polyLE 1 (hℓ.1 i)).smul contDiff_const
  refine ⟨ckNear_of_contDiff hPsm _, fun y hy => ?_⟩
  have hfd : DifferentiableAt ℝ f y :=
    ((contDiff_one_of_class hp hf).differentiable one_ne_zero).differentiableAt
  rw [norm_gradient_sub, ← fderiv_fun_sub (hPsm.differentiable one_ne_zero).differentiableAt hfd]
  refine (hder y hy).trans ?_
  have hcast : (((p - 1 : ℕ) : ℝ) + β) = (p : ℝ) + β - 1 := by
    rw [Nat.cast_sub hp, Nat.cast_one]
    ring
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hpow : ρ ^ ((p : ℝ) + β - 1) ≤ (2 * r) ^ ((p : ℝ) + β - 1) :=
    Real.rpow_le_rpow hρ0 hρr (by linarith)
  have ha1 := taylorConst_nonneg (p - 1) hβ0
  have ha2 := taylorConst_nonneg (p - 2) hβ0
  have hA : 3 / 2 * taylorConst (p - 1) β ≤ gradConst p β := by
    unfold gradConst
    linarith
  have hG : 0 ≤ gradConst p β := le_trans zero_le_one (one_le_gradConst p hβ0)
  have h1 : 3 / 2 * taylorConst (p - 1) β * L * ρ ^ ((p : ℝ) + β - 1) ≤
      gradConst p β * L * (2 * r) ^ ((p : ℝ) + β - 1) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hA hL) hpow (Real.rpow_nonneg hρ0 _)
      (mul_nonneg hG hL)
  rw [hcast, mul_zero, add_zero]
  exact h1.trans hacc

/-! ### The model built from gradients -/

/-- **Gradient package.** The same with `binom(d+p-1, p-1)` gradient queries. -/
theorem grad_package {p : ℕ} (hp : 1 ≤ p) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {dom : Set (EuclideanSpace ℝ (Fin d))} (hdomc : IsClosed dom) (hdomv : Convex ℝ dom)
    (hinner : ∀ x ∈ dom, ∀ r : ℝ, 0 < r → (interior (dom ∩ closedBall x r)).Nonempty)
    {L ε r : ℝ} (hL : 0 ≤ L) (hr : 0 < r)
    (hacc : gradConst p β * L * (2 * r) ^ ((p : ℝ) + β - 1) ≤ ε / 8)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∃ (nodes : Fin ((d + p - 1).choose (p - 1)) → EuclideanSpace ℝ (Fin d))
      (model : (Fin ((d + p - 1).choose (p - 1)) → EuclideanSpace ℝ (Fin d)) →
        EuclideanSpace ℝ (Fin d) → ℝ),
      x ∈ dom → (∀ i, nodes i ∈ dom) ∧
        ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, HolderClass p β L f →
          CkNear (dom ∩ closedBall x r) 1 (model fun i => gradient f (nodes i)) ∧
          ∀ y ∈ dom ∩ closedBall x r,
            ‖gradient (model fun i => gradient f (nodes i)) y - gradient f y‖ ≤ ε / 8 := by
  by_cases hx : x ∈ dom
  swap
  · exact ⟨fun _ => x, fun _ _ => 0, fun h => absurd h hx⟩
  obtain ⟨c, ρ, hc, hρ, hρ0, hρr⟩ := cap_data hdomc (hinner x hx r hr)
  have hSc : IsCompact (dom ∩ closedBall x r) := (isCompact_closedBall x r).inter_left hdomc
  have hSv : Convex ℝ (dom ∩ closedBall x r) := hdomv.inter (convex_closedBall x r)
  obtain ⟨X, ℓ, hcX, hXS, hcard, -, hℓ, -, hmain⟩ :=
    HOTrap.corollary_A_8 hp β hβ0 hβ1 _ hSc hSv c hc ρ hρ ((p : ℝ) + β) rfl
  obtain ⟨e⟩ : Nonempty (X ≃ Fin ((d + p - 1).choose (p - 1))) := ⟨X.equivFinOfCardEq hcard⟩
  refine ⟨fun i => ((e.symm i : X) : EuclideanSpace ℝ (Fin d)),
    fun data => lineIntegralModel (interpolant ℓ (fun v => data (e v))) c,
    fun _ => ⟨fun i => (hXS (e.symm i).2).1, fun f hf => ?_⟩⟩
  simp only [Equiv.symm_apply_apply]
  obtain ⟨hmem, -, -, h2, h1, -⟩ := hmain f L 0 (fun v : X => gradient f v) hL le_rfl
    (holderNear_of_class hf _) (fun v => by simp)
  have hPsm : ContDiff ℝ 1
      (lineIntegralModel (interpolant ℓ (fun v : X => gradient f v)) c) :=
    contDiff_of_mem_polyLE 1 hmem
  refine ⟨ckNear_of_contDiff hPsm _, fun y hy => ?_⟩
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hpow : ρ ^ ((p : ℝ) + β - 1) ≤ (2 * r) ^ ((p : ℝ) + β - 1) :=
    Real.rpow_le_rpow hρ0 hρr (by linarith)
  have ha1 := taylorConst_nonneg (p - 1) hβ0
  have ha2 := taylorConst_nonneg (p - 2) hβ0
  have hG : 0 ≤ gradConst p β := le_trans zero_le_one (one_le_gradConst p hβ0)
  have hρpow : 0 ≤ ρ ^ ((p : ℝ) + β - 1) := Real.rpow_nonneg hρ0 _
  refine le_trans ?_ hacc
  obtain h1p | hp2 : p = 1 ∨ 2 ≤ p := by omega
  · have hb := (h1 h1p).2.1 y hy
    have hpe : (p : ℝ) + β - 1 = β := by
      rw [h1p]
      push_cast
      ring
    rw [hpe] at hpow hρpow ⊢
    have hA : (1 : ℝ) ≤ gradConst p β := one_le_gradConst p hβ0
    have h3 : L * ρ ^ β ≤ gradConst p β * L * (2 * r) ^ β := by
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
        ρ ^ ((p : ℝ) + β - 1) ≤ gradConst p β * L * (2 * r) ^ ((p : ℝ) + β - 1) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hA hL) hpow hρpow (mul_nonneg hG hL)
    rw [mul_zero, add_zero] at hb
    exact hb.trans h3

end HOTrap.TrapDescent

namespace HOTrap.TrapDescent

open Set Metric HOTrap HOTrap.Supplement HOTrap.ModelStationarity

variable {d : ℕ}

/-! ### Radius and number of rounds -/

/-- The radius `r` and the number of rounds `T`: the reconstruction on a cap of radius `r` is
accurate, `T` moves would exhaust the gap, and `T` is at most the announced bound. -/
theorem params (p : ℕ) (hp : 1 ≤ p) (β : ℝ) (hβ0 : 0 < β) (L Δ ε : ℝ) (hL : 0 ≤ L)
    (hΔ : 0 ≤ Δ) (hε : 0 < ε) :
    ∃ (r : ℝ) (T : ℕ), 0 < r ∧
      gradConst p β * L * (2 * r) ^ ((p : ℝ) + β - 1) ≤ ε / 8 ∧
      Δ < T * (5 * ε / 8 * r) ∧
      (T : ℝ) ≤ 1 + 16 / 5 * (8 * gradConst p β) ^ (1 / ((p : ℝ) + β - 1)) *
        (L ^ (1 / ((p : ℝ) + β - 1)) * Δ *
          ε ^ (-((p : ℝ) + β) / ((p : ℝ) + β - 1))) := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = (p : ℝ) + β - 1 := ⟨_, rfl⟩
  rw [← hμ]
  have hμ0 : 0 < μ := by
    rw [hμ]
    linarith
  have hG1 : 1 ≤ gradConst p β := one_le_gradConst p hβ0
  have hG : 0 < gradConst p β := lt_of_lt_of_le one_pos hG1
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
  · obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 8 * gradConst p β * L / ε := ⟨_, rfl⟩
    have hX0 : 0 < X := by
      rw [hX]
      positivity
    have hXθ : 0 < X ^ (1 / μ) := Real.rpow_pos_of_pos hX0 _
    have hXne : X ^ (1 / μ) ≠ 0 := hXθ.ne'
    have hεθ : 0 < ε ^ (1 / μ) := Real.rpow_pos_of_pos hε _
    have hεne : ε ^ (1 / μ) ≠ 0 := hεθ.ne'
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 1 / 2 * (X ^ (1 / μ))⁻¹ := ⟨_, rfl⟩
    have hr0 : 0 < r := by
      rw [hr]
      positivity
    refine ⟨r, ⌊8 * Δ / (5 * ε * r)⌋₊ + 1, hr0, ?_, ?_, ?_⟩
    · have h2r : 2 * r = (X ^ (1 / μ))⁻¹ := by
        rw [hr]
        ring
      rw [h2r, Real.inv_rpow hXθ.le, ← Real.rpow_mul hX0.le, one_div_mul_cancel hμ0.ne',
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
      have hXpow : X ^ (1 / μ) =
          (8 * gradConst p β) ^ (1 / μ) * L ^ (1 / μ) / ε ^ (1 / μ) := by
        rw [hX, Real.div_rpow (by positivity) hε.le, Real.mul_rpow (by positivity) hL]
      have hεpow : ε ^ (-((p : ℝ) + β) / μ) = ε⁻¹ * (ε ^ (1 / μ))⁻¹ := by
        have h : -((p : ℝ) + β) / μ = -1 + -(1 / μ) := by
          rw [hμ]
          have h0 : (p : ℝ) + β - 1 ≠ 0 := by
            rw [← hμ]
            exact hμ0.ne'
          field_simp
          ring
        rw [h, Real.rpow_add hε, Real.rpow_neg hε.le, Real.rpow_neg hε.le, Real.rpow_one]
      have key : 8 * Δ / (5 * ε * r) = 16 / 5 * (8 * gradConst p β) ^ (1 / μ) *
          (L ^ (1 / μ) * Δ * ε ^ (-((p : ℝ) + β) / μ)) := by
        rw [hεpow, hr, hXpow]
        field_simp
        ring
      push_cast
      rw [← key]
      linarith

/-! ### The number of nodes -/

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

/-! ### One clause of the theorem -/

/-- **Trapping or descent, one oracle and one domain.** Given the reconstruction package and the
fact that interior minimizers are good, there is a strict batched algorithm with `N` queries per
round whose number of queries is at most `N (1 + C₂ K)`, which stays in the domain and returns a
good point; for `Δ = 0` it makes no query and returns `x₀`. -/
theorem clause {R : Type*} [Inhabited R] {N : ℕ} {dom : Set (EuclideanSpace ℝ (Fin d))}
    (hdomc : IsClosed dom) (hdomv : Convex ℝ dom) {p : ℕ} (hp : 1 ≤ p) {β : ℝ} (hβ0 : 0 < β)
    {L Δ ε : ℝ} (hL : 0 ≤ L) (hΔ : 0 ≤ Δ) (hε : 0 < ε)
    (orc : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → R)
    (good : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → Prop)
    (hpack : ∀ r : ℝ, 0 < r → gradConst p β * L * (2 * r) ^ ((p : ℝ) + β - 1) ≤ ε / 8 →
      ∀ x : EuclideanSpace ℝ (Fin d),
        ∃ (nodes : Fin N → EuclideanSpace ℝ (Fin d))
          (model : (Fin N → R) → EuclideanSpace ℝ (Fin d) → ℝ),
          x ∈ dom → (∀ i, nodes i ∈ dom) ∧
            ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, HolderClass p β L f →
              CkNear (dom ∩ closedBall x r) 1 (model fun i => orc f (nodes i)) ∧
              ∀ y ∈ dom ∩ closedBall x r,
                ‖gradient (model fun i => orc f (nodes i)) y - gradient f y‖ ≤ ε / 8)
    (hgood : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, HolderClass p β L f → ∀ r : ℝ, ∀ x ∈ dom,
      ∀ (P : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)),
        CkNear (dom ∩ closedBall x r) 1 P →
        (∀ y ∈ dom ∩ closedBall x r, ‖gradient P y - gradient f y‖ ≤ ε / 8) →
        z ∈ dom ∩ closedBall x r →
        (∀ y ∈ dom ∩ closedBall x r, penalizedModel P x ε z ≤ penalizedModel P x ε y) →
        ‖z - x‖ < r → good f z)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ A : StrictBatchAlg d R Unit,
      (A.numQueries : ℝ) ≤ N * (1 + 16 / 5 * (8 * gradConst p β) ^ (1 / ((p : ℝ) + β - 1)) *
        (L ^ (1 / ((p : ℝ) + β - 1)) * Δ * ε ^ (-((p : ℝ) + β) / ((p : ℝ) + β - 1)))) ∧
      ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, HolderClass p β L f → x₀ ∈ dom →
        (∀ y ∈ dom, f x₀ - f y ≤ Δ) →
        (∀ r' < A.rounds, ∀ i, A.query r' () (A.answers (orc f) () r') i ∈ dom) ∧
        A.run (orc f) () ∈ dom ∧ good f (A.run (orc f) ()) ∧
        (Δ = 0 → A.numQueries = 0 ∧ A.run (orc f) () = x₀) := by
  have hG : 0 < gradConst p β := lt_of_lt_of_le one_pos (one_le_gradConst p hβ0)
  have hKnn : 0 ≤ 16 / 5 * (8 * gradConst p β) ^ (1 / ((p : ℝ) + β - 1)) *
      (L ^ (1 / ((p : ℝ) + β - 1)) * Δ * ε ^ (-((p : ℝ) + β) / ((p : ℝ) + β - 1))) := by
    positivity
  by_cases hΔ0 : Δ = 0
  · refine ⟨⟨0, fun _ => 0, fun _ _ _ _ => x₀, fun _ _ => x₀⟩, ?_, fun f hf hx₀ hgap =>
      ⟨fun r' hr' => absurd hr' (Nat.not_lt_zero r'), hx₀, ?_, fun _ => ⟨?_, rfl⟩⟩⟩
    · have h0 : (StrictBatchAlg.numQueries
          (⟨0, fun _ => 0, fun _ _ _ _ => x₀, fun _ _ => x₀⟩ : StrictBatchAlg d R Unit)) = 0 := by
        simp [StrictBatchAlg.numQueries]
      rw [h0, Nat.cast_zero]
      positivity
    · refine hgood f hf 1 x₀ hx₀ f x₀ (ckNear_of_contDiff (contDiff_one_of_class hp hf) _)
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
  · obtain ⟨r, T, hr, hacc, hT, hTle⟩ := params p hp β hβ0 L Δ ε hL hΔ hε
    choose nodes model hpk using hpack r hr hacc
    refine ⟨machineAlg T N (x₀, false) (fun s => nodes s.1)
      (descNext (stepOf dom model ε r)) (fun s => s.1), ?_, fun f hf hx₀ hgap => ?_⟩
    · rw [numQueries_eq]
      push_cast
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hTle (Nat.cast_nonneg N)
    · obtain ⟨hq, hdom, hg⟩ := loop_guarantee hdomc hdomv hr nodes model f (orc f) (good f)
        (fun x hx => ⟨(hpk x hx).1, ckNear_of_contDiff (contDiff_one_of_class hp hf) _,
          ((hpk x hx).2 f hf).1, ((hpk x hx).2 f hf).2⟩)
        (fun x hx P z hP hgrad hz hmin hlt => hgood f hf r x hx P z hP hgrad hz hmin hlt)
        x₀ hx₀ hgap T hT
      exact ⟨fun r' _ i => hq r' i, hdom, hg, fun h => absurd h hΔ0⟩

end HOTrap.TrapDescent

open HOTrap HOTrap.Supplement HOTrap.TrapDescent

theorem solution (p : ℕ) (hp : 1 ≤ p) (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (d : ℕ) (hd : 1 ≤ d) (L Δ ε ν : ℝ), 0 ≤ L → 0 ≤ Δ → 0 < ε →
        ν = (p : ℝ) + β →
        ∀ x₀ : EuclideanSpace ℝ (Fin d),
          (∃ A : StrictBatchAlg d ℝ Unit,
            (A.numQueries : ℝ) ≤
              C * (d : ℝ) ^ p *
                (1 + Real.rpow L (1 / (ν - 1)) * Δ * Real.rpow ε (-ν / (ν - 1))) ∧
            ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, HOTrap.HolderClass p β L f →
              (∀ x, 0 ≤ f x) → (∀ y, f x₀ - f y ≤ Δ) →
              ‖gradient f (A.run f ())‖ ≤ ε ∧
                (Δ = 0 → A.numQueries = 0 ∧ A.run f () = x₀)) ∧
          (∃ A : StrictBatchAlg d (EuclideanSpace ℝ (Fin d)) Unit,
            (A.numQueries : ℝ) ≤
              C * (d : ℝ) ^ (p - 1) *
                (1 + Real.rpow L (1 / (ν - 1)) * Δ * Real.rpow ε (-ν / (ν - 1))) ∧
            ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, HOTrap.HolderClass p β L f →
              (∀ x, 0 ≤ f x) → (∀ y, f x₀ - f y ≤ Δ) →
              ‖gradient f (A.run (gradient f) ())‖ ≤ ε ∧
                (Δ = 0 → A.numQueries = 0 ∧ A.run (gradient f) () = x₀)) ∧
          (∃ A : StrictBatchAlg d ℝ Unit,
            (A.numQueries : ℝ) ≤
              C * (d : ℝ) ^ p *
                (1 + Real.rpow L (1 / (ν - 1)) * Δ * Real.rpow ε (-ν / (ν - 1))) ∧
            ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, HOTrap.HolderClass p β L f →
              (∀ y ∈ GeomDRSub.cube d, f x₀ - f y ≤ Δ) →
              x₀ ∈ GeomDRSub.cube d →
              (∀ r < A.rounds, ∀ i,
                A.query r () (A.answers f () r) i ∈ GeomDRSub.cube d) ∧
              A.run f () ∈ GeomDRSub.cube d ∧
              (∀ γ : ℝ, 0 < γ → ‖HOTrap.projGrad f γ (A.run f ())‖ ≤ ε) ∧
              (Δ = 0 → A.numQueries = 0 ∧ A.run f () = x₀)) ∧
          (∃ A : StrictBatchAlg d (EuclideanSpace ℝ (Fin d)) Unit,
            (A.numQueries : ℝ) ≤
              C * (d : ℝ) ^ (p - 1) *
                (1 + Real.rpow L (1 / (ν - 1)) * Δ * Real.rpow ε (-ν / (ν - 1))) ∧
            ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, HOTrap.HolderClass p β L f →
              (∀ y ∈ GeomDRSub.cube d, f x₀ - f y ≤ Δ) →
              x₀ ∈ GeomDRSub.cube d →
              (∀ r < A.rounds, ∀ i,
                A.query r () (A.answers (gradient f) () r) i ∈ GeomDRSub.cube d) ∧
              A.run (gradient f) () ∈ GeomDRSub.cube d ∧
              (∀ γ : ℝ, 0 < γ →
                ‖HOTrap.projGrad f γ (A.run (gradient f) ())‖ ≤ ε) ∧
              (Δ = 0 → A.numQueries = 0 ∧ A.run (gradient f) () = x₀)) := by
  have hG : 0 < gradConst p β := lt_of_lt_of_le one_pos (one_le_gradConst p hβ0)
  have hC₂ : 0 ≤ 16 / 5 * (8 * gradConst p β) ^ (1 / ((p : ℝ) + β - 1)) := by positivity
  refine ⟨((p : ℝ) + 1) ^ p * (1 + 16 / 5 * (8 * gradConst p β) ^ (1 / ((p : ℝ) + β - 1))),
    by positivity, ?_⟩
  intro d hd L Δ ε ν hL hΔ hε hν x₀
  subst hν
  simp only [Real.rpow_eq_pow]
  have hK : 0 ≤ L ^ (1 / ((p : ℝ) + β - 1)) * Δ *
      ε ^ (-((p : ℝ) + β) / ((p : ℝ) + β - 1)) := by positivity
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  -- the count bound shared by the four clauses
  have hcount : ∀ (N : ℕ) (q : ℕ) (n : ℝ), (N : ℝ) ≤ ((p : ℝ) + 1) ^ p * (d : ℝ) ^ q →
      n ≤ N * (1 + 16 / 5 * (8 * gradConst p β) ^ (1 / ((p : ℝ) + β - 1)) *
        (L ^ (1 / ((p : ℝ) + β - 1)) * Δ * ε ^ (-((p : ℝ) + β) / ((p : ℝ) + β - 1)))) →
      n ≤ ((p : ℝ) + 1) ^ p * (1 + 16 / 5 * (8 * gradConst p β) ^ (1 / ((p : ℝ) + β - 1))) *
        (d : ℝ) ^ q * (1 + L ^ (1 / ((p : ℝ) + β - 1)) * Δ *
          ε ^ (-((p : ℝ) + β) / ((p : ℝ) + β - 1))) := by
    intro N q n hN hn
    refine hn.trans ?_
    have h1 : 1 + 16 / 5 * (8 * gradConst p β) ^ (1 / ((p : ℝ) + β - 1)) *
        (L ^ (1 / ((p : ℝ) + β - 1)) * Δ * ε ^ (-((p : ℝ) + β) / ((p : ℝ) + β - 1))) ≤
        (1 + 16 / 5 * (8 * gradConst p β) ^ (1 / ((p : ℝ) + β - 1))) *
        (1 + L ^ (1 / ((p : ℝ) + β - 1)) * Δ *
          ε ^ (-((p : ℝ) + β) / ((p : ℝ) + β - 1))) := by
      nlinarith
    calc (N : ℝ) * (1 + 16 / 5 * (8 * gradConst p β) ^ (1 / ((p : ℝ) + β - 1)) *
          (L ^ (1 / ((p : ℝ) + β - 1)) * Δ * ε ^ (-((p : ℝ) + β) / ((p : ℝ) + β - 1))))
        ≤ (((p : ℝ) + 1) ^ p * (d : ℝ) ^ q) *
          ((1 + 16 / 5 * (8 * gradConst p β) ^ (1 / ((p : ℝ) + β - 1))) *
          (1 + L ^ (1 / ((p : ℝ) + β - 1)) * Δ *
            ε ^ (-((p : ℝ) + β) / ((p : ℝ) + β - 1)))) :=
          mul_le_mul hN h1 (by positivity) (by positivity)
      _ = _ := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨A, hA1, hA2⟩ := clause (R := ℝ) (N := (d + p).choose p) isClosed_univ convex_univ
      hp hβ0 hL hΔ hε (fun f => f) (fun f z => ‖gradient f z‖ ≤ ε)
      (fun r hr hacc x => value_package hp hβ0 hβ1 isClosed_univ convex_univ
        (fun x _ r hr => univ_inner x hr) hL hr hacc x)
      (fun f _ r x _ P z hP hgrad hz hmin hlt => good_univ hε hP hgrad hz hmin hlt) x₀
    refine ⟨A, hcount _ p _ (choose_value_le p hd) hA1, fun f hf _ hgap => ?_⟩
    obtain ⟨-, -, hg, h0⟩ := hA2 f hf (Set.mem_univ _) (fun y _ => hgap y)
    exact ⟨hg, h0⟩
  · obtain ⟨A, hA1, hA2⟩ := clause (R := EuclideanSpace ℝ (Fin d))
      (N := (d + p - 1).choose (p - 1)) isClosed_univ convex_univ
      hp hβ0 hL hΔ hε (fun f => gradient f) (fun f z => ‖gradient f z‖ ≤ ε)
      (fun r hr hacc x => grad_package hp hβ0 hβ1 isClosed_univ convex_univ
        (fun x _ r hr => univ_inner x hr) hL hr hacc x)
      (fun f _ r x _ P z hP hgrad hz hmin hlt => good_univ hε hP hgrad hz hmin hlt) x₀
    refine ⟨A, hcount _ (p - 1) _ (choose_grad_le p hd) hA1, fun f hf _ hgap => ?_⟩
    obtain ⟨-, -, hg, h0⟩ := hA2 f hf (Set.mem_univ _) (fun y _ => hgap y)
    exact ⟨hg, h0⟩
  · obtain ⟨A, hA1, hA2⟩ := clause (R := ℝ) (N := (d + p).choose p) isClosed_cube convex_cube
      hp hβ0 hL hΔ hε (fun f => f) (fun f z => ∀ γ : ℝ, 0 < γ → ‖projGrad f γ z‖ ≤ ε)
      (fun r hr hacc x => value_package hp hβ0 hβ1 isClosed_cube convex_cube
        (fun x hx r hr => cube_inner hx hr) hL hr hacc x)
      (fun f _ r x _ P z hP hgrad hz hmin hlt γ hγ =>
        good_cube hε hP hgrad hz hmin hlt γ hγ) x₀
    exact ⟨A, hcount _ p _ (choose_value_le p hd) hA1, fun f hf hgap hx₀ => hA2 f hf hx₀ hgap⟩
  · obtain ⟨A, hA1, hA2⟩ := clause (R := EuclideanSpace ℝ (Fin d))
      (N := (d + p - 1).choose (p - 1)) isClosed_cube convex_cube
      hp hβ0 hL hΔ hε (fun f => gradient f)
      (fun f z => ∀ γ : ℝ, 0 < γ → ‖projGrad f γ z‖ ≤ ε)
      (fun r hr hacc x => grad_package hp hβ0 hβ1 isClosed_cube convex_cube
        (fun x hx r hr => cube_inner hx hr) hL hr hacc x)
      (fun f _ r x _ P z hP hgrad hz hmin hlt γ hγ =>
        good_cube hε hP hgrad hz hmin hlt γ hγ) x₀
    exact ⟨A, hcount _ (p - 1) _ (choose_grad_le p hd) hA1,
      fun f hf hgap hx₀ => hA2 f hf hx₀ hgap⟩

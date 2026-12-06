-- Prove2me | solution 1 for OneStepProx.oneStep_bound
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T18:18:28.626824+00:00
-- url     : https://prove2.me/submissions/a5bff256-1ad8-4205-ab08-996ee4112e43

import Mathlib
import Definitions.hex_97.hex_19.Def_OneStepProx_scaledSqNorm
import Definitions.hex_6f.hex_6c.Def_OneStepProx_IsProperConvex
import Definitions.hex_a0.hex_62.Def_OneStepProx_scaledProx
import Definitions.hex_f5.hex_ca.Def_OneStepProx_eigenRatioSqrt

open scoped RealInnerProductSpace
open scoped Matrix.Norms.L2Operator

open OneStepProx in
/-- First-order optimality at a scaled-prox point, from minimality along `p + t(w - p)`. -/
lemma OneStepProx_scaledProx_optimality {d : ℕ} {C : Matrix (Fin d) (Fin d) ℝ} (hC : C.PosDef)
    {D : Set (EuclideanSpace ℝ (Fin d))} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : IsProperConvex D h) {θ p w : EuclideanSpace ℝ (Fin d)}
    (hp : p ∈ scaledProx C D h θ) (hw : w ∈ D) :
    0 ≤ h w - h p + ⟪w - p, Matrix.toEuclideanLin C (p - θ)⟫ := by
  set A := Matrix.toEuclideanLin C
  have hpos : A.IsPositive := Matrix.isPositive_toEuclideanLin_iff.mpr hC.posSemidef
  have hsym : ∀ x y, ⟪x, A y⟫ = ⟪A x, y⟫ := fun x y => (hpos.1 x y).symm
  obtain ⟨hpD, hmin⟩ := hp
  set a := h w - h p + ⟪w - p, A (p - θ)⟫
  set b := ⟪w - p, A (w - p)⟫
  have key : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 ≤ a + t / 2 * b := by
    intro t ht0 ht1
    have hmem : p + t • (w - p) ∈ D := by
      have := hh.2.1 hpD hw (by linarith : (0:ℝ) ≤ 1 - t) ht0.le (by ring)
      convert this using 1
      rw [smul_sub, sub_smul, one_smul]; abel
    have hconv : h (p + t • (w - p)) ≤ (1 - t) * h p + t * h w := by
      have := hh.2.2 hpD hw (by linarith : (0:ℝ) ≤ 1 - t) ht0.le (by ring)
      have e : (1 - t) • p + t • w = p + t • (w - p) := by
        rw [smul_sub, sub_smul, one_smul]; abel
      rw [e] at this; simpa [smul_eq_mul] using this
    have hm := hmin _ hmem
    have hexp : scaledSqNorm C (p + t • (w - p) - θ)
        = scaledSqNorm C (p - θ) + 2 * t * ⟪w - p, A (p - θ)⟫ + t ^ 2 * b := by
      unfold scaledSqNorm
      have e : p + t • (w - p) - θ = (p - θ) + t • (w - p) := by abel
      rw [e, map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        hsym (w - p) (p - θ), real_inner_comm (A (w - p)) (p - θ)]
      simp only [conj_trivial, b]; ring
    rw [hexp] at hm
    have h2 : 0 ≤ t * (a + t / 2 * b) := by simp only [a]; nlinarith
    exact (mul_nonneg_iff_of_pos_left ht0).mp h2
  by_contra hneg
  push Not at hneg
  have hb : 0 ≤ b := by simpa [b, real_inner_comm] using hpos.2 (w - p)
  set t := min 1 (-a / (b + 1)) with htdef
  have ht0 : 0 < t := lt_min one_pos (div_pos (by linarith) (by linarith))
  have ht1 : t ≤ 1 := min_le_left _ _
  have htb : t * (b + 1) ≤ -a := by
    have := min_le_right 1 (-a / (b + 1))
    rw [← htdef] at this
    calc t * (b + 1) ≤ -a / (b + 1) * (b + 1) := by gcongr
      _ = -a := div_mul_cancel₀ _ (by linarith)
  have := key t ht0 ht1
  nlinarith

open OneStepProx in
theorem OneStepProx_scaledProx_firmlyNonexpansive {d : ℕ} {C : Matrix (Fin d) (Fin d) ℝ} (hC : C.PosDef)
    {D : Set (EuclideanSpace ℝ (Fin d))} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : IsProperConvex D h) {θ₁ θ₂ p₁ p₂ : EuclideanSpace ℝ (Fin d)}
    (hp₁ : p₁ ∈ scaledProx C D h θ₁) (hp₂ : p₂ ∈ scaledProx C D h θ₂) :
    0 ≤ ⟪p₁ - p₂, Matrix.toEuclideanLin C ((θ₁ - p₁) - (θ₂ - p₂))⟫ ∧
      scaledSqNorm C (p₁ - p₂) ≤ scaledSqNorm C (θ₁ - θ₂) := by
  set A := Matrix.toEuclideanLin C
  have hpos : A.IsPositive := Matrix.isPositive_toEuclideanLin_iff.mpr hC.posSemidef
  have hsym : ∀ x y, ⟪x, A y⟫ = ⟪A x, y⟫ := fun x y => (hpos.1 x y).symm
  have o1 := OneStepProx_scaledProx_optimality hC hh hp₁ hp₂.1
  have o2 := OneStepProx_scaledProx_optimality hC hh hp₂ hp₁.1
  have first : 0 ≤ ⟪p₁ - p₂, A ((θ₁ - p₁) - (θ₂ - p₂))⟫ := by
    have e1 : ⟪p₂ - p₁, A (p₁ - θ₁)⟫ = ⟪p₁ - p₂, A (θ₁ - p₁)⟫ := by
      rw [← neg_sub p₁ p₂, ← neg_sub θ₁ p₁, map_neg, inner_neg_left, inner_neg_right, neg_neg]
    rw [map_sub, inner_sub_right, ← e1]
    have e2 : ⟪p₁ - p₂, A (p₂ - θ₂)⟫ = -⟪p₁ - p₂, A (θ₂ - p₂)⟫ := by
      rw [← neg_sub θ₂ p₂, map_neg, inner_neg_right]
    linarith
  refine ⟨first, ?_⟩
  set u := p₁ - p₂
  set v := θ₁ - θ₂
  have hvu : (θ₁ - p₁) - (θ₂ - p₂) = v - u := by simp only [u, v]; abel
  rw [hvu] at first
  have hq : 0 ≤ ⟪v - u, A (v - u)⟫ := by
    simpa [real_inner_comm] using hpos.2 (v - u)
  unfold scaledSqNorm
  have ev : v = u + (v - u) := by abel
  have : ⟪v, A v⟫ = ⟪u, A u⟫ + 2 * ⟪u, A (v - u)⟫ + ⟪v - u, A (v - u)⟫ := by
    conv_lhs => rw [ev]
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, hsym (v - u) u,
      real_inner_comm (A (v - u)) u]
    ring
  change ⟪u, A u⟫ ≤ ⟪v, A v⟫
  linarith

open OneStepProx in
/-- Rayleigh bounds: `λmin ‖x‖² ≤ ⟪x, Cx⟫ ≤ λmax ‖x‖²` for a symmetric `C`. -/
lemma OneStepProx_rayleigh {d : ℕ} {C : Matrix (Fin d) (Fin d) ℝ} (hA : C.IsHermitian)
    (x : EuclideanSpace ℝ (Fin d)) :
    sInf (spectrum ℝ C) * ‖x‖ ^ 2 ≤ ⟪x, Matrix.toEuclideanLin C x⟫ ∧
      ⟪x, Matrix.toEuclideanLin C x⟫ ≤ sSup (spectrum ℝ C) * ‖x‖ ^ 2 := by
  set b := hA.eigenvectorBasis
  have hb : ∀ i, Matrix.toEuclideanLin C (b i) = hA.eigenvalues i • b i := by
    intro i
    ext j
    have := congrFun (hA.mulVec_eigenvectorBasis i) j
    simpa [Matrix.toLpLin_apply] using this
  have hsym : ∀ y z, ⟪y, Matrix.toEuclideanLin C z⟫ = ⟪Matrix.toEuclideanLin C y, z⟫ := by
    intro y z
    exact ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hA) y z).symm
  have hq : ⟪x, Matrix.toEuclideanLin C x⟫ = ∑ i, hA.eigenvalues i * ⟪b i, x⟫ ^ 2 := by
    rw [← b.sum_inner_mul_inner x (Matrix.toEuclideanLin C x)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsym, hb, inner_smul_left, real_inner_comm x (b i)]
    simp; ring
  have hn : ‖x‖ ^ 2 = ∑ i, ⟪b i, x⟫ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner x x]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm x (b i)]; ring
  have hfin := C.finite_real_spectrum
  have hlo : ∀ i, sInf (spectrum ℝ C) ≤ hA.eigenvalues i := fun i =>
    csInf_le hfin.bddBelow (hA.eigenvalues_mem_spectrum_real i)
  have hhi : ∀ i, hA.eigenvalues i ≤ sSup (spectrum ℝ C) := fun i =>
    le_csSup hfin.bddAbove (hA.eigenvalues_mem_spectrum_real i)
  rw [hq, hn, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hlo i) (sq_nonneg _),
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hhi i) (sq_nonneg _)⟩

open OneStepProx in
theorem OneStepProx_scaledProx_lipschitz {d : ℕ} {C : Matrix (Fin d) (Fin d) ℝ} (hC : C.PosDef)
    {D : Set (EuclideanSpace ℝ (Fin d))} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : IsProperConvex D h) {θ₁ θ₂ p₁ p₂ : EuclideanSpace ℝ (Fin d)}
    (hp₁ : p₁ ∈ scaledProx C D h θ₁) (hp₂ : p₂ ∈ scaledProx C D h θ₂) :
    ‖p₁ - p₂‖ ≤ eigenRatioSqrt C * ‖θ₁ - θ₂‖ := by
  rcases isEmpty_or_nonempty (Fin d) with hd | hd
  · rw [Subsingleton.elim (p₁ - p₂) 0, norm_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hfn := (OneStepProx_scaledProx_firmlyNonexpansive hC hh hp₁ hp₂).2
  unfold scaledSqNorm at hfn
  set m := sInf (spectrum ℝ C)
  set M := sSup (spectrum ℝ C)
  have hA := hC.isHermitian
  have hfin := C.finite_real_spectrum
  have hne : (spectrum ℝ C).Nonempty :=
    ⟨_, hA.eigenvalues_mem_spectrum_real (Classical.arbitrary _)⟩
  have hm : 0 < m := by
    have hmem : m ∈ spectrum ℝ C := hne.csInf_mem hfin
    rw [hA.spectrum_real_eq_range_eigenvalues] at hmem
    obtain ⟨i, hi⟩ := hmem
    rw [← hi]; exact hC.eigenvalues_pos i
  have hmM : m ≤ M := csInf_le_csSup hne hfin.bddBelow hfin.bddAbove
  have hu := (OneStepProx_rayleigh hA (p₁ - p₂)).1
  have hv := (OneStepProx_rayleigh hA (θ₁ - θ₂)).2
  have key : ‖p₁ - p₂‖ ^ 2 ≤ M / m * ‖θ₁ - θ₂‖ ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hm]; nlinarith
  unfold eigenRatioSqrt
  rw [← Real.sqrt_sq (norm_nonneg (p₁ - p₂)), ← Real.sqrt_sq (norm_nonneg (θ₁ - θ₂)),
    ← Real.sqrt_mul (div_nonneg (hm.le.trans hmM) hm.le)]
  exact Real.sqrt_le_sqrt key

/-- `‖A x‖ ≤ ‖A‖ ‖x‖` for the spectral norm. -/
lemma OneStepProx_opNorm_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ‖Matrix.toEuclideanLin A x‖ ≤ ‖A‖ * ‖x‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM, ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
  exact ContinuousLinearMap.le_opNorm _ _

open OneStepProx in
theorem solution {d : ℕ} {C H : Matrix (Fin d) (Fin d) ℝ} (hC : C.PosDef)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : IsProperConvex D h)
    {a b pa pb : EuclideanSpace ℝ (Fin d)}
    (hga : DifferentiableAt ℝ g a) (hgb : DifferentiableAt ℝ g b)
    (hpa : pa ∈ scaledProx C D h (a - Matrix.toEuclideanLin C⁻¹ (gradient g a)))
    (hpb : pb ∈ scaledProx C D h (b - Matrix.toEuclideanLin C⁻¹ (gradient g b))) :
    ‖pa - pb‖ ≤ eigenRatioSqrt C * ‖1 - C⁻¹ * H‖ * ‖a - b‖
      + eigenRatioSqrt C * ‖C⁻¹‖ *
        ‖gradient g a - gradient g b - Matrix.toEuclideanLin H (a - b)‖ := by
  have hL := OneStepProx_scaledProx_lipschitz hC hh hpa hpb
  have hK : 0 ≤ eigenRatioSqrt C := Real.sqrt_nonneg _
  set r := gradient g a - gradient g b - Matrix.toEuclideanLin H (a - b)
  have he : a - Matrix.toEuclideanLin C⁻¹ (gradient g a)
      - (b - Matrix.toEuclideanLin C⁻¹ (gradient g b))
      = Matrix.toEuclideanLin (1 - C⁻¹ * H) (a - b) - Matrix.toEuclideanLin C⁻¹ r := by
    simp only [r, map_sub, Matrix.toLpLin_one, Matrix.toLpLin_mul_same, LinearMap.id_apply,
      LinearMap.sub_apply, LinearMap.comp_apply]
    abel
  rw [he] at hL
  have h1 := OneStepProx_opNorm_apply (1 - C⁻¹ * H) (a - b)
  have h2 := OneStepProx_opNorm_apply C⁻¹ r
  calc ‖pa - pb‖ ≤ eigenRatioSqrt C * ‖Matrix.toEuclideanLin (1 - C⁻¹ * H) (a - b)
        - Matrix.toEuclideanLin C⁻¹ r‖ := hL
    _ ≤ eigenRatioSqrt C * (‖1 - C⁻¹ * H‖ * ‖a - b‖ + ‖C⁻¹‖ * ‖r‖) := by
        gcongr
        exact (norm_sub_le _ _).trans (add_le_add h1 h2)
    _ = _ := by ring

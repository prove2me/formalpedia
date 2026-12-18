-- Prove2me | solution 1 for NLTMGauged.corollary_22
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:47:09.763968+00:00
-- url     : https://prove2.me/submissions/c95cf25a-20dc-4186-8e21-68395ed61864

import Mathlib
import Definitions.hex_4f.hex_67.Def_NLTMGauged_Qudit

open Matrix
open scoped ComplexOrder

namespace NLTMGauged.Aux22

open NLTMGauged

/-- A self-adjoint operator that is diagonal with nonnegative entries in an orthonormal basis has a
nonnegative quadratic form. -/
theorem re_inner_nonneg_of_eigenbasis {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
    (hA : ∀ x z, inner ℂ (A x) z = inner ℂ x (A z))
    (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (μ : ι → ℝ)
    (hb : ∀ j, A (b j) = (μ j : ℂ) • b j) (hμ : ∀ j, 0 ≤ μ j) (y : EuclideanSpace ℂ ι) :
    0 ≤ (inner ℂ y (A y)).re := by
  rw [← b.sum_inner_mul_inner y (A y)]
  have h : ∀ j, inner ℂ (b j) (A y) = (μ j : ℂ) * inner ℂ (b j) y := by
    intro j
    rw [← hA (b j) y, hb j, inner_smul_left, Complex.conj_ofReal]
  rw [Complex.re_sum]
  apply Finset.sum_nonneg
  intro j _
  rw [h j]
  have hz : inner ℂ y (b j) = (starRingEnd ℂ) (inner ℂ (b j) y) := (inner_conj_symm y (b j)).symm
  rw [hz]
  have : (starRingEnd ℂ) (inner ℂ (b j) y) * ((μ j : ℂ) * inner ℂ (b j) y) =
      ((μ j * Complex.normSq (inner ℂ (b j) y) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, ← Complex.mul_conj]
    ring
  rw [this, Complex.ofReal_re]
  exact mul_nonneg (hμ j) (Complex.normSq_nonneg _)

theorem part1 (ι : Type) [Fintype ι] [DecidableEq ι] (H P : Matrix ι ι ℂ) (E : ℝ) (e : ℕ)
    (hH : H.PosSemidef) (hint : ∀ (μ : ℂ) (φ : ι → ℂ), φ ≠ 0 → H *ᵥ φ = μ • φ → ∃ z : ℤ, μ = z)
    (hP : IsOrthProj P) (hP0 : P ≠ 0) (hPHP : P * H * P = (E : ℂ) • P) :
    opNorm (P * (1 - specProj H (Set.Icc 0 e)) * P) ≤ E / (e + 1) := by
  classical
  set T := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) with hT
  set S : Set ℝ := Set.Icc 0 (e : ℝ) with hS
  set W : Submodule ℂ (ι → ℂ) := ⨆ μ ∈ S, Module.End.eigenspace (Matrix.toLin' H) (μ : ℂ) with hW
  set L : (ι → ℂ) →ₗ[ℂ] EuclideanSpace ℂ ι :=
    (WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm.toLinearMap with hL
  set K : Submodule ℂ (EuclideanSpace ℂ ι) := W.map L with hK
  set q := K.starProjection with hq
  have hspec : T (specProj H S) = q := by
    simp only [specProj, projOnto]
    exact StarAlgEquiv.apply_symm_apply _ _
  set p := T P with hp
  set h := T H with hh
  have he1 : (0 : ℝ) < (e : ℝ) + 1 := by positivity
  -- basic algebraic facts
  have hHherm : H.IsHermitian := hH.1
  have hpstar : star p = p := by
    rw [hp, ← map_star, Matrix.star_eq_conjTranspose, hP.2.eq]
  have hpp : p * p = p := by rw [hp, ← map_mul, hP.1]
  have hhstar : star h = h := by
    rw [hh, ← map_star, Matrix.star_eq_conjTranspose, hHherm.eq]
  have hqstar : star q = q := isSelfAdjoint_starProjection K
  have hqq : q * q = q := K.isIdempotentElem_starProjection
  have hphp : p * h * p = (E : ℂ) • p := by rw [hp, hh, ← map_mul, ← map_mul, hPHP, map_smul]
  set r := 1 - q with hr
  have hrstar : star r = r := by rw [hr, star_sub, star_one, hqstar]
  have hrr : r * r = r := by
    rw [hr, sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, hqq]
    abel
  have hopn : opNorm (P * (1 - specProj H S) * P) = ‖p * r * p‖ := by
    show ‖T (P * (1 - specProj H S) * P)‖ = ‖p * r * p‖
    rw [map_mul, map_mul, map_sub, map_one, hspec]
  -- self-adjointness as inner product identities
  have hpsym : ∀ x y, inner ℂ (p x) y = inner ℂ x (p y) :=
    (show IsSelfAdjoint p from hpstar).isSymmetric
  have hhsym : ∀ x y, inner ℂ (h x) y = inner ℂ x (h y) :=
    (show IsSelfAdjoint h from hhstar).isSymmetric
  have hrsym : ∀ x y, inner ℂ (r x) y = inner ℂ x (r y) :=
    (show IsSelfAdjoint r from hrstar).isSymmetric
  -- the eigenbasis of `H`
  set b := hHherm.eigenvectorBasis with hb
  set lam := hHherm.eigenvalues with hlam
  have hlam0 : ∀ j, 0 ≤ lam j := fun j => hH.eigenvalues_nonneg j
  have hbH : ∀ j, H *ᵥ (b j).ofLp = (lam j : ℂ) • (b j).ofLp := by
    intro j
    have := hHherm.mulVec_eigenvectorBasis j
    rw [this]
    ext i
    simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    rfl
  have hhb : ∀ j, h (b j) = (lam j : ℂ) • b j := by
    intro j
    apply (WithLp.linearEquiv 2 ℂ (ι → ℂ)).injective
    show (h (b j)).ofLp = ((lam j : ℂ) • b j).ofLp
    rw [hh, Matrix.ofLp_toEuclideanCLM, hbH j, WithLp.ofLp_smul]
  have hbne : ∀ j, (b j).ofLp ≠ 0 := by
    intro j h0
    have : b j = 0 := by
      apply (WithLp.linearEquiv 2 ℂ (ι → ℂ)).injective
      show (b j).ofLp = (0 : EuclideanSpace ℂ ι).ofLp
      rw [h0]; rfl
    have hn := b.orthonormal.1 j
    rw [this, norm_zero] at hn
    exact zero_ne_one hn
  have hlamint : ∀ j, ∃ z : ℤ, lam j = z := by
    intro j
    obtain ⟨z, hz⟩ := hint (lam j : ℂ) (b j).ofLp (hbne j) (hbH j)
    refine ⟨z, ?_⟩
    have := congrArg Complex.re hz
    simpa using this
  -- the projector `q` on the eigenbasis
  have hqb_in : ∀ j, lam j ∈ S → q (b j) = b j := by
    intro j hj
    rw [hq, Submodule.starProjection_eq_self_iff, hK, Submodule.mem_map]
    refine ⟨(b j).ofLp, ?_, ?_⟩
    · have hmem : (b j).ofLp ∈ Module.End.eigenspace (Matrix.toLin' H) (lam j : ℂ) := by
        rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, hbH j]
      exact (le_iSup₂ (f := fun (μ : ℝ) (_ : μ ∈ S) =>
        Module.End.eigenspace (Matrix.toLin' H) (μ : ℂ)) (lam j) hj) hmem
    · rfl
  have hqb_out : ∀ j, lam j ∉ S → q (b j) = 0 := by
    intro j hj
    rw [hq, Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal']
    -- the linear functional `y ↦ ⟪b j, L y⟫` vanishes on `W`
    set f : (ι → ℂ) →ₗ[ℂ] ℂ := (innerSL ℂ (b j)).toLinearMap.comp L with hf
    have hWf : W ≤ LinearMap.ker f := by
      apply iSup₂_le
      intro μ hμ y hy
      rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hy
      rw [LinearMap.mem_ker, hf, LinearMap.comp_apply]
      simp only [ContinuousLinearMap.coe_coe, innerSL_apply_apply]
      have hLy : h (L y) = (μ : ℂ) • L y := by
        apply (WithLp.linearEquiv 2 ℂ (ι → ℂ)).injective
        show (h (L y)).ofLp = ((μ : ℂ) • L y).ofLp
        rw [hh, Matrix.ofLp_toEuclideanCLM, WithLp.ofLp_smul]
        exact hy
      have h1 := hhsym (b j) (L y)
      rw [hhb j, hLy, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h1
      have hne : (lam j : ℂ) - μ ≠ 0 := by
        intro h0
        apply hj
        have : lam j = μ := by exact_mod_cast sub_eq_zero.mp h0
        rw [this]; exact hμ
      have h2 : ((lam j : ℂ) - μ) * inner ℂ (b j) (L y) = 0 := by rw [sub_mul, h1, sub_self]
      exact (mul_eq_zero.mp h2).resolve_left hne
    intro u hu
    rw [hK, Submodule.mem_map] at hu
    obtain ⟨y, hy, rfl⟩ := hu
    have := hWf hy
    rw [LinearMap.mem_ker, hf, LinearMap.comp_apply] at this
    simpa using this
  -- the key operator inequality `(e+1) (1 - q) ≤ H`
  have hKI : ∀ y, ((e : ℝ) + 1) * (inner ℂ y (r y)).re ≤ (inner ℂ y (h y)).re := by
    intro y
    set A := h - (((e : ℝ) + 1 : ℝ) : ℂ) • r with hA
    have hAsa : ∀ x z, inner ℂ (A x) z = inner ℂ x (A z) := by
      intro x z
      rw [hA]
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, inner_sub_left,
        inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal, hhsym, hrsym]
    set μ : ι → ℝ := fun j => lam j - if lam j ∈ S then 0 else ((e : ℝ) + 1) with hμ
    have hAb : ∀ j, A (b j) = (μ j : ℂ) • b j := by
      intro j
      rw [hA, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, hhb j, hr,
        ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply]
      by_cases hj : lam j ∈ S
      · rw [hqb_in j hj, sub_self, smul_zero, sub_zero, hμ]
        simp [hj]
      · rw [hqb_out j hj, sub_zero, hμ]
        simp only [hj, if_false]
        rw [← sub_smul]
        congr 1
        push_cast
        ring
    have hμ0 : ∀ j, 0 ≤ μ j := by
      intro j
      rw [hμ]
      by_cases hj : lam j ∈ S
      · simp [hj, hlam0 j]
      · simp only [hj, if_false]
        obtain ⟨z, hz⟩ := hlamint j
        have hz0 : (0 : ℝ) ≤ z := hz ▸ hlam0 j
        have hze : ¬ ((z : ℝ) ≤ e) := by
          intro hle
          apply hj
          rw [hS, hz]
          exact ⟨hz0, hle⟩
        push_neg at hze
        have hz' : (e : ℤ) < z := by exact_mod_cast hze
        have hz'' : (e : ℤ) + 1 ≤ z := hz'
        have : ((e : ℝ) + 1) ≤ (z : ℝ) := by exact_mod_cast hz''
        rw [hz]
        linarith
    have := re_inner_nonneg_of_eigenbasis A hAsa b μ hAb hμ0 y
    rw [hA, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, inner_sub_right,
      inner_smul_right, Complex.sub_re, Complex.re_ofReal_mul] at this
    linarith
  -- norms of `r y` and `p x`
  have hrnorm : ∀ y, ‖r y‖ ^ 2 = (inner ℂ y (r y)).re := by
    intro y
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hrsym, ← ContinuousLinearMap.mul_apply, hrr]
    rfl
  have hpnorm : ∀ x, ‖p x‖ ^ 2 = (inner ℂ x (p x)).re := by
    intro x
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hpsym, ← ContinuousLinearMap.mul_apply, hpp]
    rfl
  have hpx_le : ∀ x, ‖p x‖ ≤ ‖x‖ := by
    intro x
    have h1 : ‖p x‖ ^ 2 ≤ ‖x‖ * ‖p x‖ := by
      rw [hpnorm]
      exact (Complex.re_le_norm _).trans (norm_inner_le_norm x (p x))
    by_cases h0 : ‖p x‖ = 0
    · rw [h0]; exact norm_nonneg _
    · have hpos : 0 < ‖p x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      nlinarith
  -- the quadratic form of `H` on the range of `P`
  have hHp : ∀ x, (inner ℂ (p x) (h (p x))).re = E * ‖p x‖ ^ 2 := by
    intro x
    have h1 : inner ℂ (p x) (h (p x)) = inner ℂ x ((p * h * p) x) := by
      rw [hpsym]; rfl
    rw [h1, hphp, ContinuousLinearMap.smul_apply, inner_smul_right, Complex.re_ofReal_mul, hpnorm]
  have hE0 : 0 ≤ E := by
    have hp0 : p ≠ 0 := by
      intro h0
      apply hP0
      have h1 : T P = T 0 := by rw [map_zero, ← hp]; exact h0
      exact T.injective h1
    obtain ⟨x, hx⟩ : ∃ x, p x ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact hp0 (ContinuousLinearMap.ext hcon)
    have h1 := hKI (p x)
    rw [← hrnorm, hHp] at h1
    have h2 : 0 < ‖p x‖ ^ 2 := by
      have : 0 < ‖p x‖ := norm_pos_iff.mpr hx
      positivity
    have h3 : 0 ≤ ((e : ℝ) + 1) * ‖r (p x)‖ ^ 2 := by positivity
    nlinarith
  have hBx : ∀ x, ‖(r * p) x‖ ≤ Real.sqrt (E / (e + 1)) * ‖x‖ := by
    intro x
    have h1 := hKI (p x)
    rw [← hrnorm, hHp] at h1
    have h2 : ‖r (p x)‖ ^ 2 ≤ E / (e + 1) * ‖x‖ ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ he1]
      have h3 := hpx_le x
      have h4 : ‖p x‖ ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
      nlinarith
    rw [ContinuousLinearMap.mul_apply]
    rw [← Real.sqrt_sq (norm_nonneg (r (p x))), ← Real.sqrt_sq (norm_nonneg x),
      ← Real.sqrt_mul (div_nonneg hE0 he1.le)]
    exact Real.sqrt_le_sqrt h2
  have hBnorm : ‖r * p‖ ≤ Real.sqrt (E / (e + 1)) :=
    ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) hBx
  have hstar : star (r * p) * (r * p) = p * r * p := by
    rw [star_mul, hpstar, hrstar, ← mul_assoc, mul_assoc p r r, hrr]
  have hfin := mul_le_mul hBnorm hBnorm (norm_nonneg _) (Real.sqrt_nonneg _)
  rw [Real.mul_self_sqrt (div_nonneg hE0 he1.le)] at hfin
  rw [hopn]
  calc ‖p * r * p‖ = ‖star (r * p) * (r * p)‖ := by rw [hstar]
    _ = ‖r * p‖ * ‖r * p‖ := CStarRing.norm_star_mul_self
    _ ≤ E / (e + 1) := hfin

end NLTMGauged.Aux22

open NLTMGauged NLTMGauged.Aux22 in
theorem solution :
    (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (H P : Matrix ι ι ℂ) (E : ℝ) (e : ℕ),
      H.PosSemidef → (∀ (μ : ℂ) (φ : ι → ℂ), φ ≠ 0 → H *ᵥ φ = μ • φ → ∃ z : ℤ, μ = z) →
      IsOrthProj P → P ≠ 0 → P * H * P = (E : ℂ) • P →
      opNorm (P * (1 - specProj H (Set.Icc 0 e)) * P) ≤ E / (e + 1)) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (d : V → ℕ) (H P : Op d) (E : ℝ)
      (ψ₀ : Config d → ℂ) (e : ℕ), IsStabilizerState ψ₀ →
      H.PosSemidef → (∀ (μ : ℂ) (φ : Config d → ℂ), φ ≠ 0 → H *ᵥ φ = μ • φ → ∃ z : ℤ, μ = z) →
      IsOrthProj P → P ≠ 0 → P * H * P = (E : ℂ) • P → E ≤ expect H ψ₀ →
      opNorm (P * (1 - specProj H (Set.Icc 0 e)) * P) ≤ expect H ψ₀ / (e + 1)) := by
  refine ⟨fun ι _ _ H P E e hH hint hP hP0 hPHP => part1 ι H P E e hH hint hP hP0 hPHP, ?_⟩
  intro V _ _ d H P E ψ₀ e _ hH hint hP hP0 hPHP hE
  have h1 := part1 (Config d) H P E e hH hint hP hP0 hPHP
  have he : (0 : ℝ) < (e : ℝ) + 1 := by positivity
  exact h1.trans (div_le_div_of_nonneg_right hE he.le)

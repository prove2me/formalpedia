-- Prove2me | solution 1 for NovyPQZK.Main.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T20:34:57.842423+00:00
-- url     : https://prove2.me/submissions/4570e60c-21ca-4c5c-b57d-5c3c9db140bc

import Mathlib
import Definitions.hex_b7.hex_34.Def_NovyPQZK_Main_Fidelity
import Definitions.hex_94.hex_ac.Def_NovyPQZK_Main_WatRefl

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

namespace L3Aux
open NovyPQZK.Main

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma spec (A : Matrix ι ι ℂ) (h : A.IsHermitian) :
    A = (h.eigenvectorUnitary : Matrix ι ι ℂ) * diagonal (fun i => ((h.eigenvalues i : ℝ) : ℂ)) *
      star (h.eigenvectorUnitary : Matrix ι ι ℂ) := by
  conv_lhs => rw [h.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply]
  rfl

lemma UU (A : Matrix ι ι ℂ) (h : A.IsHermitian) :
    star (h.eigenvectorUnitary : Matrix ι ι ℂ) * (h.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
  Unitary.star_mul_self_of_mem h.eigenvectorUnitary.2

lemma sqrt_eq (A : Matrix ι ι ℂ) (h : A.IsHermitian) :
    psdSqrt A = (h.eigenvectorUnitary : Matrix ι ι ℂ) *
      diagonal (fun i => ((Real.sqrt (h.eigenvalues i) : ℝ) : ℂ)) *
      star (h.eigenvectorUnitary : Matrix ι ι ℂ) := by
  simp only [psdSqrt, dif_pos h]

lemma conj_diag_mul (A : Matrix ι ι ℂ) (h : A.IsHermitian) (d e : ι → ℂ) :
    ((h.eigenvectorUnitary : Matrix ι ι ℂ) * diagonal d * star (h.eigenvectorUnitary : Matrix ι ι ℂ)) *
      ((h.eigenvectorUnitary : Matrix ι ι ℂ) * diagonal e * star (h.eigenvectorUnitary : Matrix ι ι ℂ)) =
      (h.eigenvectorUnitary : Matrix ι ι ℂ) * diagonal (d * e) * star (h.eigenvectorUnitary : Matrix ι ι ℂ) := by
  have := UU A h
  calc _ = (h.eigenvectorUnitary : Matrix ι ι ℂ) * diagonal d *
        (star (h.eigenvectorUnitary : Matrix ι ι ℂ) * (h.eigenvectorUnitary : Matrix ι ι ℂ)) *
        diagonal e * star (h.eigenvectorUnitary : Matrix ι ι ℂ) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [this, Matrix.mul_one, Matrix.mul_assoc _ (diagonal d), diagonal_mul_diagonal]; rfl

lemma trace_conj (A : Matrix ι ι ℂ) (h : A.IsHermitian) (d : ι → ℂ) :
    ((h.eigenvectorUnitary : Matrix ι ι ℂ) * diagonal d * star (h.eigenvectorUnitary : Matrix ι ι ℂ)).trace
      = ∑ i, d i := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, UU A h, Matrix.one_mul, trace_diagonal]

lemma sqrt_herm (A : Matrix ι ι ℂ) : (psdSqrt A)ᴴ = psdSqrt A := by
  by_cases h : A.IsHermitian
  · rw [sqrt_eq A h]
    simp only [conjTranspose_mul, diagonal_conjTranspose, Matrix.mul_assoc]
    rw [show (star (h.eigenvectorUnitary : Matrix ι ι ℂ))ᴴ = (h.eigenvectorUnitary : Matrix ι ι ℂ) from
      star_star _]
    have hs : (star fun i => ((Real.sqrt (h.eigenvalues i) : ℝ) : ℂ)) =
        fun i => ((Real.sqrt (h.eigenvalues i) : ℝ) : ℂ) := by
      funext i; simp [Complex.conj_ofReal]
    rw [hs]; rfl
  · simp [psdSqrt, dif_neg h]

lemma sqrt_sq (A : Matrix ι ι ℂ) (h : A.PosSemidef) : psdSqrt A * psdSqrt A = A := by
  have hh := h.isHermitian
  rw [sqrt_eq A hh, conj_diag_mul A hh]
  conv_rhs => rw [spec A hh]
  have hs : ((fun i => ((Real.sqrt (hh.eigenvalues i) : ℝ) : ℂ)) *
      fun i => ((Real.sqrt (hh.eigenvalues i) : ℝ) : ℂ)) = fun i => ((hh.eigenvalues i : ℝ) : ℂ) := by
    funext i
    simp only [Pi.mul_apply]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (h.eigenvalues_nonneg i)]
  rw [hs]

lemma trace_sqrt (A : Matrix ι ι ℂ) (h : A.IsHermitian) :
    (psdSqrt A).trace = ∑ i, ((Real.sqrt (h.eigenvalues i) : ℝ) : ℂ) := by
  rw [sqrt_eq A h, trace_conj A h]

/-- Nonnegative reals with `(∑ λ)² = ∑ λ²` have at most one nonzero entry. -/
lemma sum_sqrt (l : ι → ℝ) (hl : ∀ i, 0 ≤ l i) (h2 : (∑ i, l i) ^ 2 = ∑ i, l i ^ 2) :
    (∑ i, Real.sqrt (l i)) ^ 2 = ∑ i, l i := by
  have hoff : ∀ i j, i ≠ j → l i * l j = 0 := by
    have hsum : ∑ i, ∑ j, (if i = j then 0 else l i * l j) = 0 := by
      have e1 : (∑ i, l i) ^ 2 = ∑ i, ∑ j, l i * l j := by
        rw [sq, Finset.sum_mul_sum]
      have e2 : ∑ i, ∑ j, l i * l j =
          ∑ i, l i ^ 2 + ∑ i, ∑ j, (if i = j then 0 else l i * l j) := by
        have : ∀ i, ∑ j, l i * l j = l i ^ 2 + ∑ j, (if i = j then 0 else l i * l j) := by
          intro i
          have hs : ∀ j, l i * l j = (if i = j then l i ^ 2 else 0) + (if i = j then 0 else l i * l j) := by
            intro j; split_ifs with hij
            · subst hij; ring
            · ring
          rw [Finset.sum_congr rfl fun j _ => hs j, Finset.sum_add_distrib, Finset.sum_ite_eq]
          simp
        rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib]
      linarith
    intro i j hij
    have hnn : ∀ i j, 0 ≤ (if i = j then 0 else l i * l j) := by
      intro i j; split_ifs
      · exact le_rfl
      · exact mul_nonneg (hl i) (hl j)
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => hnn i j)).1
      hsum i (Finset.mem_univ i)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn i j)).1 h1 j (Finset.mem_univ j)
    simpa [if_neg hij] using h2
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  rw [Real.mul_self_sqrt (hl i), add_eq_left]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [← Real.sqrt_mul (hl i), hoff i j (Finset.ne_of_mem_erase hj).symm, Real.sqrt_zero]

lemma pure_eq (u : ι → ℂ) : pureDM u = vecMulVec u (star u) := by
  ext i j; simp [pureDM, vecMulVec]

lemma ip_self (x : ι → ℂ) : star x ⬝ᵥ x = ((∑ i, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, RCLike.conj_mul]
  push_cast; rfl

/-- `tr √(|u⟩⟨u|) = ‖u‖`. -/
lemma trace_sqrt_pure (u : ι → ℂ) :
    (psdSqrt (pureDM u)).trace.re = Real.sqrt (∑ i, ‖u i‖ ^ 2) := by
  have hp : (pureDM u).PosSemidef := by rw [pure_eq]; exact posSemidef_vecMulVec_self_star u
  have hh := hp.isHermitian
  rw [trace_sqrt _ hh]
  have hl := hp.eigenvalues_nonneg
  -- l = hh.eigenvalues
  have ht : ((∑ i, hh.eigenvalues i : ℝ) : ℂ) = ((∑ i, ‖u i‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine (hh.trace_eq_sum_eigenvalues).symm.trans ?_
    have e := ip_self u
    push_cast at e
    rw [← e]
    simp [trace, pureDM, dotProduct, mul_comm]
  have ht' : ∑ i, hh.eigenvalues i = ∑ i, ‖u i‖ ^ 2 := Complex.ofReal_injective ht
  have hsq : (∑ i, hh.eigenvalues i) ^ 2 = ∑ i, hh.eigenvalues i ^ 2 := by
    have e1 : (pureDM u * pureDM u).trace = ((∑ i, hh.eigenvalues i ^ 2 : ℝ) : ℂ) := by
      refine (congrArg (fun M => (M * M).trace) (spec _ hh)).trans ?_
      rw [conj_diag_mul _ hh, trace_conj _ hh]
      push_cast; simp [sq]
    have e2 : (pureDM u * pureDM u).trace = ((∑ i, ‖u i‖ ^ 2 : ℝ) : ℂ) ^ 2 := by
      rw [← ip_self, sq, pure_eq, vecMulVec_mul, trace]
      simp only [diag, vecMulVec_apply, Finset.sum_mul, Finset.mul_sum, vecMul, dotProduct,
        Pi.star_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [ht']
    exact_mod_cast (e2.symm.trans e1)
  have := sum_sqrt hh.eigenvalues hl hsq
  rw [← Complex.ofReal_sum, Complex.ofReal_re, ← ht']
  rw [← this, Real.sqrt_sq (Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _)]

lemma conj_pure (M : Matrix ι ι ℂ) (S : ι → ℂ) : M * pureDM S * Mᴴ = pureDM (M *ᵥ S) := by
  rw [pure_eq, pure_eq, mul_vecMulVec, vecMulVec_mul, star_mulVec]

/-- Fidelity with a pure state: `F(ρ, |S⟩⟨S|)² = ⟨S|ρ|S⟩`. -/
lemma fid_pure (ρ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) (S : ι → ℂ) :
    fidelity ρ (pureDM S) ^ 2 = (star S ⬝ᵥ ρ *ᵥ S).re := by
  unfold fidelity
  have e : psdSqrt ρ * pureDM S * psdSqrt ρ = pureDM (psdSqrt ρ *ᵥ S) := by
    conv_lhs => rw [← sqrt_herm ρ]
    · rw [← conj_pure, sqrt_herm]
  rw [e, trace_sqrt_pure, Real.sq_sqrt (Finset.sum_nonneg fun i _ => by positivity)]
  rw [← Complex.ofReal_re (∑ i, _), ← ip_self, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
    sqrt_herm, sqrt_sq ρ hρ]

lemma adj (M : Matrix ι ι ℂ) (x y : ι → ℂ) : star x ⬝ᵥ (M *ᵥ y) = star (Mᴴ *ᵥ x) ⬝ᵥ y := by
  rw [star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec]

lemma adj' (M : Matrix ι ι ℂ) (x y : ι → ℂ) : star (M *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (Mᴴ *ᵥ y) := by
  rw [adj, conjTranspose_conjTranspose]

lemma pure_mulVec (a S : ι → ℂ) : pureDM a *ᵥ S = (star a ⬝ᵥ S) • a := by
  ext i
  simp only [pureDM, mulVec, dotProduct, of_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Pi.star_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma ip_star (x y : ι → ℂ) : star (star x ⬝ᵥ y) = star y ⬝ᵥ x := by
  simp only [dotProduct, star_sum, Pi.star_apply, star_mul', star_star]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma quad_pure (a S : ι → ℂ) : (star S ⬝ᵥ (pureDM a *ᵥ S)).re = ‖star a ⬝ᵥ S‖ ^ 2 := by
  rw [pure_mulVec, dotProduct_smul, smul_eq_mul, ← ip_star a S, RCLike.star_def, mul_comm,
    RCLike.conj_mul]
  norm_cast

theorem main (Δ₁ Δ₀ Γ : Matrix ι ι ℂ) (hΔ : IsTwoOutcomeMeas Δ₁ Δ₀) (hΓ : IsProjector Γ)
    (ψ : ι → ℂ) (hΓψ : Γ.mulVec ψ = ψ) (hpos : 0 < ∑ i, ‖(Δ₁.mulVec ψ) i‖ ^ 2) :
    fidelity (watRefl Γ Δ₁ Δ₀ (pureDM ψ))
        (pureDM fun i => (Δ₁.mulVec ψ) i / ((Real.sqrt (∑ j, ‖(Δ₁.mulVec ψ) j‖ ^ 2) : ℝ) : ℂ)) ^ 2 ≥
      4 * ∑ i, ‖((1 - Γ).mulVec (Δ₁.mulVec ψ)) i‖ ^ 2 := by
  obtain ⟨⟨h1h, h11⟩, ⟨h0h, h00⟩, hsum⟩ := hΔ
  obtain ⟨hGh, hGG⟩ := hΓ
  have hΔ0 : Δ₀ = 1 - Δ₁ := by rw [← hsum]; abel
  set v1 := Δ₁ *ᵥ ψ with hv1
  set p := ∑ i, ‖v1 i‖ ^ 2 with hp
  set w := ∑ i, ‖((1 - Γ) *ᵥ v1) i‖ ^ 2 with hw
  set R : Matrix ι ι ℂ := 2 • Γ - 1 with hR
  have hRh : Rᴴ = R := by
    rw [hR, conjTranspose_sub, conjTranspose_one, conjTranspose_nsmul, hGh.eq]
  have hρ : watRefl Γ Δ₁ Δ₀ (pureDM ψ) = pureDM v1 + pureDM ((R * Δ₀) *ᵥ ψ) := by
    rw [hv1, ← conj_pure Δ₁, ← conj_pure (R * Δ₀), conjTranspose_mul, hRh, h1h.eq, h0h.eq]
    simp only [watRefl, Matrix.mul_assoc, hR]
  have hρpsd : (watRefl Γ Δ₁ Δ₀ (pureDM ψ)).PosSemidef := by
    rw [hρ, pure_eq, pure_eq]
    exact (posSemidef_vecMulVec_self_star _).add (posSemidef_vecMulVec_self_star _)
  -- inner products
  have ip11 : star v1 ⬝ᵥ v1 = (p : ℂ) := ip_self v1
  have ipw : star ((1 - Γ) *ᵥ v1) ⬝ᵥ ((1 - Γ) *ᵥ v1) = (w : ℂ) := ip_self _
  have hG1 : (1 - Γ)ᴴ * (1 - Γ) = 1 - Γ := by
    rw [conjTranspose_sub, conjTranspose_one, hGh.eq, sub_mul, mul_sub, mul_sub, hGG]
    simp
  have hD1 : Δ₁ᴴ * Δ₁ = Δ₁ := by rw [h1h.eq, h11]
  have ipw' : (w : ℂ) = star v1 ⬝ᵥ v1 - star v1 ⬝ᵥ (Γ *ᵥ v1) := by
    rw [← ipw, adj', mulVec_mulVec, hG1, sub_mulVec, one_mulVec, dotProduct_sub]
  have ipψ1 : star ψ ⬝ᵥ v1 = star v1 ⬝ᵥ v1 := by
    rw [hv1, adj', mulVec_mulVec, hD1]
  have ipG : star ψ ⬝ᵥ (Γ *ᵥ v1) = star v1 ⬝ᵥ v1 := by rw [adj, hGh.eq, hΓψ, ipψ1]
  have ipD : ∀ x, star ψ ⬝ᵥ (Δ₁ *ᵥ x) = star v1 ⬝ᵥ x := by intro x; rw [adj, h1h.eq]
  have ipw0 : star ((R * Δ₀) *ᵥ ψ) ⬝ᵥ v1 = 2 * (w : ℂ) := by
    rw [adj', conjTranspose_mul, hRh, h0h.eq, hΔ0, ← mulVec_mulVec, sub_mulVec, one_mulVec,
      dotProduct_sub, ipD, hR, sub_mulVec, one_mulVec, smul_mulVec, dotProduct_sub,
      dotProduct_sub, dotProduct_smul, dotProduct_smul, ipG, ipψ1, ipw']
    simp only [nsmul_eq_mul]
    push_cast
    ring
  -- the fidelity
  have hsq : 0 < Real.sqrt p := Real.sqrt_pos.2 hpos
  set c : ℂ := ((Real.sqrt p : ℝ) : ℂ) with hc
  have hS : (fun i => v1 i / c) = (c⁻¹) • v1 := by
    funext i; simp [div_eq_inv_mul]
  rw [hS, fid_pure _ hρpsd, hρ, add_mulVec, dotProduct_add, Complex.add_re, quad_pure, quad_pure,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, ip11, ipw0]
  have hw0 : 0 ≤ w := Finset.sum_nonneg fun i _ => by positivity
  rw [norm_mul, norm_mul, norm_inv, hc, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hsq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw0, Complex.norm_two]
  rw [mul_pow, mul_pow, mul_pow, inv_pow, Real.sq_sqrt hpos.le, ge_iff_le, ← sub_nonneg]
  have : p⁻¹ * p ^ 2 + p⁻¹ * (2 ^ 2 * w ^ 2) - 4 * w = (p - 2 * w) ^ 2 / p := by
    field_simp
    ring
  rw [this]
  positivity

end L3Aux

open NovyPQZK.Main in
theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] (Δ₁ Δ₀ Γ : Matrix ι ι ℂ)
    (hΔ : IsTwoOutcomeMeas Δ₁ Δ₀) (hΓ : IsProjector Γ) (ψ : ι → ℂ)
    (hψ : ∑ i, ‖ψ i‖ ^ 2 = 1) (hΓψ : Γ.mulVec ψ = ψ)
    (hpos : 0 < ∑ i, ‖(Δ₁.mulVec ψ) i‖ ^ 2) :
    fidelity (watRefl Γ Δ₁ Δ₀ (pureDM ψ))
        (pureDM fun i => (Δ₁.mulVec ψ) i / ((Real.sqrt (∑ j, ‖(Δ₁.mulVec ψ) j‖ ^ 2) : ℝ) : ℂ)) ^ 2 ≥
      4 * ∑ i, ‖((1 - Γ).mulVec (Δ₁.mulVec ψ)) i‖ ^ 2 :=
  L3Aux.main Δ₁ Δ₀ Γ hΔ hΓ ψ hΓψ hpos

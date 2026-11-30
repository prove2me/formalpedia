-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.density_spike_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:02:07.254364+00:00
-- url     : https://prove2.me/submissions/887a3ddb-9ad4-41a6-b036-722d132a69a3

import Mathlib
import Theorems.hex_26.hex_ca.Thm_QuantumOnePCA369_PauliPCA_top_eigvec_complement_rayleigh
import Theorems.hex_be.hex_e5.Thm_QuantumOnePCA369_PauliPCA_hermitian_opnorm_le_of_rayleigh
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace QuantumOnePCA369.PauliPCA.SDaux
open QuantumOnePCA369.PauliPCA
theorem decomp {n : Type} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ) (hρ : ρ.IsHermitian)
    (hpsd : ρ.PosSemidef) (h1 : 1 < Fintype.card n) (ψ : n → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1)
    (heig : ρ *ᵥ ψ = (hρ.eigenvalues₀ ⟨0, by omega⟩ : ℂ) • ψ)
    (hgap : hρ.eigenvalues₀ ⟨1, h1⟩ < hρ.eigenvalues₀ ⟨0, by omega⟩) :
    (ρ - (hρ.eigenvalues₀ ⟨0, by omega⟩ : ℂ) • vecMulVec ψ (star ψ)).PosSemidef ∧
      star ψ ⬝ᵥ ((ρ - (hρ.eigenvalues₀ ⟨0, by omega⟩ : ℂ) • vecMulVec ψ (star ψ)) *ᵥ ψ) = 0 ∧
      ‖ρ - (hρ.eigenvalues₀ ⟨0, by omega⟩ : ℂ) • vecMulVec ψ (star ψ)‖ ≤
        hρ.eigenvalues₀ ⟨1, h1⟩ := by
  have h0 : 0 < Fintype.card n := by omega
  have : Nonempty n := Fintype.card_pos_iff.1 h0
  set l0 := hρ.eigenvalues₀ ⟨0, by omega⟩
  set l1 := hρ.eigenvalues₀ ⟨1, h1⟩
  set ν := ρ - (l0 : ℂ) • vecMulVec ψ (star ψ) with hνdef
  have hψ0 : ψ ≠ 0 := by rintro rfl; simp at hψ
  have hνψ : ν *ᵥ ψ = 0 := by
    simp only [ν, sub_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, hψ, one_smul, heig,
      sub_self]
  have hvv : (vecMulVec ψ (star ψ)).IsHermitian := (posSemidef_vecMulVec_self_star ψ).isHermitian
  have hνH : ν.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [hνdef, conjTranspose_sub, conjTranspose_smul, hρ.eq, hvv.eq]
    simp
  have hl1 : 0 ≤ l1 := by
    have h := hpsd.eigenvalues_nonneg ((Fintype.equivOfCardEq (Fintype.card_fin _)) ⟨1, h1⟩)
    simpa [Matrix.IsHermitian.eigenvalues] using h
  have key : ∀ x : n → ℂ, star x ⬝ᵥ (ν *ᵥ x) =
      star (x - (star ψ ⬝ᵥ x) • ψ) ⬝ᵥ (ρ *ᵥ (x - (star ψ ⬝ᵥ x) • ψ)) ∧
      star ψ ⬝ᵥ (x - (star ψ ⬝ᵥ x) • ψ) = 0 ∧
      ((star (x - (star ψ ⬝ᵥ x) • ψ)) ⬝ᵥ (x - (star ψ ⬝ᵥ x) • ψ)).re ≤ (star x ⬝ᵥ x).re := by
    intro x
    set c := star ψ ⬝ᵥ x
    set y := x - c • ψ with hydef
    have hy : star ψ ⬝ᵥ y = 0 := by
      rw [hydef, dotProduct_sub, dotProduct_smul, hψ, smul_eq_mul, mul_one, sub_self]
    have hyψ : star y ⬝ᵥ ψ = 0 := by
      have : star (star ψ ⬝ᵥ y) = star y ⬝ᵥ ψ := by rw [star_dotProduct, star_star]
      rw [← this, hy, star_zero]
    have hxy : x = y + c • ψ := by rw [hydef, sub_add_cancel]
    have hνx : ν *ᵥ x = ν *ᵥ y := by
      rw [hxy, mulVec_add, mulVec_smul, hνψ, smul_zero, add_zero]
    have hψνy : star ψ ⬝ᵥ (ν *ᵥ y) = 0 := by
      rw [dotProduct_mulVec]
      have : star ψ ᵥ* ν = star (ν *ᵥ ψ) := by rw [star_mulVec, hνH.eq]
      rw [this, hνψ, star_zero, zero_dotProduct]
    refine ⟨?_, hy, ?_⟩
    · rw [hνx]
      conv_lhs => rw [hxy]
      rw [star_add, add_dotProduct, star_smul, smul_dotProduct, hψνy, smul_zero, add_zero]
      rw [hνdef, sub_mulVec, dotProduct_sub, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
        hy, zero_smul, smul_zero, dotProduct_zero, sub_zero]
    · conv_rhs => rw [hxy]
      rw [star_add, add_dotProduct, dotProduct_add, dotProduct_add, star_smul, smul_dotProduct,
        smul_dotProduct, dotProduct_smul, dotProduct_smul, hy, hyψ, hψ]
      simp only [smul_zero, add_zero, zero_add, smul_eq_mul, mul_one, mul_zero, Complex.add_re,
        Complex.zero_re]
      have : 0 ≤ (star c * c).re := by
        rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]; nlinarith [sq_nonneg c.re, sq_nonneg c.im]
      linarith
  have hpsdν : ν.PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg hνH fun x => ?_
    rw [(key x).1]
    exact hpsd.dotProduct_mulVec_nonneg _
  refine ⟨hpsdν, by rw [hνψ, dotProduct_zero], ?_⟩
  apply hermitian_opnorm_le_of_rayleigh ν hνH l1
  intro x
  obtain ⟨k1, k2, k3⟩ := key x
  have hnn : 0 ≤ (star x ⬝ᵥ (ν *ᵥ x)).re := (Complex.nonneg_iff.1 (hpsdν.dotProduct_mulVec_nonneg x)).1
  rw [abs_of_nonneg hnn, k1]
  have hc := top_eigvec_complement_rayleigh ρ hρ h1 ψ hψ0 heig hgap _ k2
  exact hc.trans (mul_le_mul_of_nonneg_left k3 hl1)
end QuantumOnePCA369.PauliPCA.SDaux
open Matrix in
open scoped Matrix.Norms.L2Operator ComplexOrder in
theorem solution :
    ∀ {n : Type} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ) (hρ : ρ.IsHermitian), ρ.PosSemidef → ∀ (h1 : 1 < Fintype.card n) (ψ : n → ℂ), star ψ ⬝ᵥ ψ = 1 → ρ *ᵥ ψ = (hρ.eigenvalues₀ ⟨0, by omega⟩ : ℂ) • ψ → hρ.eigenvalues₀ ⟨1, h1⟩ < hρ.eigenvalues₀ ⟨0, by omega⟩ → (ρ - (hρ.eigenvalues₀ ⟨0, by omega⟩ : ℂ) • vecMulVec ψ (star ψ)).PosSemidef ∧ star ψ ⬝ᵥ ((ρ - (hρ.eigenvalues₀ ⟨0, by omega⟩ : ℂ) • vecMulVec ψ (star ψ)) *ᵥ ψ) = 0 ∧ ‖ρ - (hρ.eigenvalues₀ ⟨0, by omega⟩ : ℂ) • vecMulVec ψ (star ψ)‖ ≤ hρ.eigenvalues₀ ⟨1, h1⟩ := by
  intro n _ _ ρ hρ hpsd h1 ψ hψ heig hgap
  exact QuantumOnePCA369.PauliPCA.SDaux.decomp ρ hρ hpsd h1 ψ hψ heig hgap

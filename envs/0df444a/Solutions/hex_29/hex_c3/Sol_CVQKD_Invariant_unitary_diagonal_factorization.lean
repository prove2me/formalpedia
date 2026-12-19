-- Prove2me | solution 1 for CVQKD.Invariant.unitary_diagonal_factorization
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:18:30.371801+00:00
-- url     : https://prove2.me/submissions/cd3d498e-4f73-4d4b-abeb-88a03afb9bca

import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_88.hex_ca.Def_CVQKD_Invariant_SecondQuantization

noncomputable section

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open CVQKD
open CVQKD.Invariant
open Matrix

theorem solution {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : IsUnit A) :
    ∃ (U V : ModeUnitary n) (s : Fin n → ℝ), (∀ i, 0 < s i) ∧
      A = (U : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal (fun i => (s i : ℂ)) * V := by
  have hQ : (Aᴴ * A).PosDef :=
    (posSemidef_conjTranspose_mul_self A).posDef_iff_isUnit.mpr (hA.star.mul hA)
  let W := hQ.isHermitian.eigenvectorUnitary
  let s : Fin n → ℝ := fun i => Real.sqrt (hQ.isHermitian.eigenvalues i)
  have hs (i : Fin n) : 0 < s i := Real.sqrt_pos.mpr (hQ.eigenvalues_pos i)
  let D : Matrix (Fin n) (Fin n) ℂ := diagonal (fun i => (s i : ℂ))
  let E : Matrix (Fin n) (Fin n) ℂ := diagonal (fun i => (s i : ℂ)⁻¹)
  have hED : E * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    simp only [inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hs _).ne'), Matrix.diagonal_one]
  have hE : Eᴴ = E := by
    simp [E, Matrix.diagonal_conjTranspose]
  have hdiag : (W : Matrix (Fin n) (Fin n) ℂ)ᴴ * (Aᴴ * A) * W =
      diagonal (fun i => (hQ.isHermitian.eigenvalues i : ℂ)) := by
    convert! hQ.isHermitian.conjStarAlgAut_star_eigenvectorUnitary using 1
    simp [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, W]
  have hEdiag : E * diagonal (fun i => (hQ.isHermitian.eigenvalues i : ℂ)) * E = 1 := by
    simp only [E, Matrix.diagonal_mul_diagonal]
    have h (i : Fin n) : (s i : ℂ)⁻¹ * (hQ.isHermitian.eigenvalues i : ℂ) * (s i : ℂ)⁻¹ = 1 := by
      have hsq : (s i : ℂ) ^ 2 = (hQ.isHermitian.eigenvalues i : ℂ) := by
        exact_mod_cast Real.sq_sqrt (hQ.eigenvalues_pos i).le
      rw [← hsq]
      field_simp [Complex.ofReal_ne_zero.mpr (hs i).ne']
    simp only [h, Matrix.diagonal_one]
  let U₀ : Matrix (Fin n) (Fin n) ℂ := A * W * E
  have hU : U₀ ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    change U₀ᴴ * U₀ = 1
    have hcalc : U₀ᴴ * U₀ = E * ((W : Matrix (Fin n) (Fin n) ℂ)ᴴ * (Aᴴ * A) * W) * E := by
      simp only [U₀, Matrix.conjTranspose_mul, hE, Matrix.mul_assoc]
    rw [hcalc, hdiag, hEdiag]
  refine ⟨⟨U₀, hU⟩, W⁻¹, s, hs, ?_⟩
  change A = (A * W * E) * D * (W : Matrix (Fin n) (Fin n) ℂ)ᴴ
  rw [Matrix.mul_assoc (A * (W : Matrix (Fin n) (Fin n) ℂ)) E D, hED, Matrix.mul_one, Matrix.mul_assoc]
  have hW : (W : Matrix (Fin n) (Fin n) ℂ) * (W : Matrix (Fin n) (Fin n) ℂ)ᴴ = 1 := W.property.2
  rw [hW, Matrix.mul_one]

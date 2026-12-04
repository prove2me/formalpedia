-- Prove2me | solution 1 for NetworkVolatility.Robust.lamMax_eq_norm_of_symm
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T20:13:54.017868+00:00
-- url     : https://prove2.me/submissions/2065676d-8cbc-44b5-8c72-f5b8e91e8b5b

import Mathlib
import Definitions.hex_b0.hex_44.Def_NetworkVolatility_Robust_Model

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NVLamMaxAux


lemma norm_eq_eigenvalues {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜)
    (hA : A.IsHermitian) : ‖A‖ = ‖hA.eigenvalues‖ := by
  conv_lhs => rw [hA.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply,
    CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hA.eigenvectorUnitary.2),
    CStarRing.norm_mem_unitary_mul _ hA.eigenvectorUnitary.2, l2_opNorm_diagonal]
  simp [Pi.norm_def, Function.comp_def]

lemma sSup_abs_range {n : ℕ} (e : Fin n → ℝ) : sSup ((fun μ : ℝ => |μ|) '' Set.range e) = ‖e‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Set.range_eq_empty, Set.image_empty, Real.sSup_empty]
    rw [Subsingleton.elim e 0, norm_zero]
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨i0, hi0⟩ := Finite.exists_max (fun i => |e i|)
    have hnorm : ‖e‖ = |e i0| := by
      refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i => ?_) ?_
      · rw [Real.norm_eq_abs]; exact hi0 i
      · simpa [Real.norm_eq_abs] using norm_le_pi_norm e i0
    rw [hnorm]
    refine IsGreatest.csSup_eq ⟨⟨e i0, ⟨i0, rfl⟩, rfl⟩, ?_⟩
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact hi0 i

end NVLamMaxAux

open NVLamMaxAux

theorem solution {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsSymm) :
    NetworkVolatility.Robust.lamMax M = ‖M‖ ∧ NetworkVolatility.Robust.specRadius M = ‖M‖ := by
  have hH : M.IsHermitian := by
    unfold Matrix.IsHermitian; rw [conjTranspose_eq_transpose_of_trivial]; exact hM
  set A : Matrix (Fin n) (Fin n) ℂ := M.map (algebraMap ℝ ℂ) with hAdef
  have hA : A.IsHermitian := by
    ext i j
    simp [hAdef, ← hH.apply i j]
  have hspec : spectrum ℝ A = spectrum ℝ M := by
    ext r
    simp only [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
    have : algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ) r - A =
        (algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) r - M).map (algebraMap ℝ ℂ) := by
      ext i j
      by_cases h : i = j
      · subst h; simp [hAdef, Matrix.algebraMap_matrix_apply]
      · simp [hAdef, Matrix.algebraMap_matrix_apply, h]
    rw [this, ← RingHom.mapMatrix_apply, ← RingHom.map_det, map_eq_zero_iff _ (algebraMap ℝ ℂ).injective]
  have hnorm := norm_eq_eigenvalues M hH
  refine ⟨?_, ?_⟩
  · unfold NetworkVolatility.Robust.lamMax
    rw [hH.spectrum_real_eq_range_eigenvalues, sSup_abs_range, hnorm]
  · unfold NetworkVolatility.Robust.specRadius
    rw [← hAdef, hA.spectrum_eq_image_range, Set.image_image]
    have h1 : (fun x : ℝ => ‖(RCLike.ofReal x : ℂ)‖) = fun x => |x| := by
      funext x; simp
    rw [h1]
    have h2 : Set.range hA.eigenvalues = Set.range hH.eigenvalues := by
      rw [← hA.spectrum_real_eq_range_eigenvalues, ← hH.spectrum_real_eq_range_eigenvalues, hspec]
    rw [h2, sSup_abs_range, hnorm]

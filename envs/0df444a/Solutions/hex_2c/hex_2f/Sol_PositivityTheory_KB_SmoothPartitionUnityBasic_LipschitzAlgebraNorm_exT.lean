-- Prove2me | solution 1 for PositivityTheory.KB.SmoothPartitionUnityBasic.LipschitzAlgebraNorm.exT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T23:44:19.582014+00:00
-- url     : https://prove2.me/submissions/7c0ec677-ad36-43b9-9bcd-aa3fc6fb6530

import Mathlib
import Definitions.hex_cd.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Hadam
import Definitions.hex_0a.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_DiagForm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexOrder
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SmoothPartitionUnityBasic PositivityTheory.KB.SmoothPartitionUnityBasic.LipschitzAlgebraNorm
namespace PositivityTheory.KB.SmoothPartitionUnityBasic.LipschitzAlgebraNorm
theorem _root_.solution {N : ℕ} (h : Matrix (Fin N) (Fin N) ℂ) (hh : h.PosDef) :
    ∃ T : Matrix (Fin N) (Fin N) ℂ, Tᴴ * h * T = 1 := by
  have hH := hh.1
  have key := hH.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_apply] at key
  simp only [Unitary.coe_star, star_star, Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose] at key
  have hpos := hh.eigenvalues_pos
  refine ⟨(hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) * diagonal (fun i => ((Real.sqrt (hH.eigenvalues i))⁻¹ : ℂ)), ?_⟩
  rw [conjTranspose_mul, diagonal_conjTranspose]
  have e : ∀ (D E V : Matrix (Fin N) (Fin N) ℂ), (D * Vᴴ * h * (V * E)) = D * (Vᴴ * h * V) * E := by
    intro D E V
    simp only [Matrix.mul_assoc]
  rw [e, key, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  have hi := hpos i
  have hs : (0:ℝ) < Real.sqrt (hH.eigenvalues i) := Real.sqrt_pos.mpr hi
  have hsq : Real.sqrt (hH.eigenvalues i) * Real.sqrt (hH.eigenvalues i) = hH.eigenvalues i := Real.mul_self_sqrt hi.le
  simp only [Pi.star_apply, Function.comp_apply, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hr : (Real.sqrt (hH.eigenvalues i))⁻¹ * hH.eigenvalues i * (Real.sqrt (hH.eigenvalues i))⁻¹ = 1 := by
    have hs2 : Real.sqrt (hH.eigenvalues i) ^ 2 = hH.eigenvalues i := Real.sq_sqrt hi.le
    field_simp
    linarith [hs2, hsq]
  have hc := congrArg (fun x : ℝ => (x : ℂ)) hr
  simpa using hc
end PositivityTheory.KB.SmoothPartitionUnityBasic.LipschitzAlgebraNorm

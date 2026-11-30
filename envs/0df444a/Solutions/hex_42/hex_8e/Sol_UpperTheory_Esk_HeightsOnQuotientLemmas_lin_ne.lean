-- Prove2me | solution 1 for UpperTheory.Esk.HeightsOnQuotientLemmas.lin_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:30:17.093144+00:00
-- url     : https://prove2.me/submissions/d932e09e-2f9e-4990-8427-3857f5f389c4

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_67.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_HeightsOnQuotientProof

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.HeightsOnQuotientLemmas
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)
namespace UpperTheory.Esk.HeightsOnQuotientLemmas
theorem _root_.solution (s : Fin 2 → F) (hs : s ≠ 0) (v : I) (z : P) : (D.σ v (s 0) : ℂ) * z.1 + (D.σ v (s 1) : ℂ) ≠ 0 := by
  intro h
  have h1 := congrArg Complex.im h
  have h2 := congrArg Complex.re h
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.zero_im, Complex.add_re, Complex.mul_re, sub_zero, Complex.zero_re] at h1 h2
  have a0 : D.σ v (s 0) = 0 := (mul_eq_zero.1 h1).resolve_right z.2
  rw [a0, zero_mul, zero_add] at h2
  apply hs
  funext i
  fin_cases i
  · exact (map_eq_zero (D.σ v)).1 a0
  · exact (map_eq_zero (D.σ v)).1 h2
end UpperTheory.Esk.HeightsOnQuotientLemmas

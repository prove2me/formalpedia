-- Prove2me | Definitions.hex_12.hex_94.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_DiagonalTermsContributionProof
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_DiagonalTermsContributionProof
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T11:23:15.083858+00:00
-- url     : https://prove2.me/theorems/12946316-e398-4a52-9fa9-83e306253e9d
-- title:
--   Diagonal Terms Contribution Proof
-- statement:
--   Definitions and structural lemmas for Diagonal Terms Contribution Proof, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/DiagonalTermsContributionProof.lean

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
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
namespace UpperTheory.Esk.DiagonalTermsContribution
open UpperTheory.Esk
def yco (g0 : GL (Fin 2) ℝ) (w : P) : {y : ℝ // y ≠ 0} := ⟨(g0⁻¹ • w).1.im, (g0⁻¹ • w).2⟩
def fpr (g0 : GL (Fin 2) ℝ) (w : P) : P := g0 • pt 0 (yco g0 w).1 (yco g0 w).2
def proj {I : Type} [DecidableEq I] (g0 : GL (Fin 2) ℝ) (v : I) (z : X I) : X I := Function.update z v (fpr g0 (z v))
def ptE (hc : Continuous fun p : ℝ × {y : ℝ // y ≠ 0} => pt p.1 p.2.1 p.2.2) : ℝ × {y : ℝ // y ≠ 0} ≃ᵐ P where
  toFun p := pt p.1 p.2.1 p.2.2
  invFun z := (z.1.re / z.1.im, ⟨z.1.im, z.2⟩)
  left_inv p := by
    rcases p with ⟨x, y, hy⟩
    refine Prod.ext ?_ (Subtype.ext ?_)
    · simp [pt]; field_simp
    · simp [pt]
  right_inv z := by
    apply Subtype.ext
    apply Complex.ext
    · simp [pt]; field_simp [z.2]
    · simp [pt]
  measurable_toFun := hc.measurable
  measurable_invFun := by
    refine Measurable.prodMk ?_ ?_
    · exact (Complex.measurable_re.comp measurable_subtype_coe).div (Complex.measurable_im.comp measurable_subtype_coe)
    · exact (Complex.measurable_im.comp measurable_subtype_coe).subtype_mk
def smulE (g : GL (Fin 2) ℝ) (h1 : Measurable fun w : P => g • w) (h2 : Measurable fun w : P => g⁻¹ • w) : P ≃ᵐ P where
  toFun w := g • w
  invFun w := g⁻¹ • w
  left_inv w := inv_smul_smul g w
  right_inv w := smul_inv_smul g w
  measurable_toFun := h1
  measurable_invFun := h2
end UpperTheory.Esk.DiagonalTermsContribution



-- Prove2me | Definitions.hex_3f.hex_73.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_DualNumberUnitMulDecomposition
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_DualNumberUnitMulDecomposition
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T13:37:31.516772+00:00
-- url     : https://prove2.me/theorems/3f738072-8365-44e0-bf16-51d210f2b328
-- title:
--   Dual Number Unit Mul Decomposition
-- statement:
--   Definitions and structural lemmas for Dual Number Unit Mul Decomposition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/DualNumberUnitMulDecomposition.lean

import Definitions.hex_88.hex_52.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ConjNeOne
import Definitions.hex_6f.hex_85.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_RadialIntegralUnitCircleEq
import Definitions.hex_da.hex_6e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ExistsFix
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
namespace UpperTheory.Esk.RadialIntegralLemmas
open UpperTheory.Esk
def smulEquiv (hc : ∀ g : GL (Fin 2) ℝ, Continuous (fun z : P => g • z)) (h : GL (Fin 2) ℝ) : P ≃ᵐ P where
  toEquiv := MulAction.toPerm h
  measurable_toFun := (hc h).measurable
  measurable_invFun := (hc h⁻¹).measurable
def dr : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero !![(1 : ℝ), 0; 0, -1] (by simp)
end UpperTheory.Esk.RadialIntegralLemmas



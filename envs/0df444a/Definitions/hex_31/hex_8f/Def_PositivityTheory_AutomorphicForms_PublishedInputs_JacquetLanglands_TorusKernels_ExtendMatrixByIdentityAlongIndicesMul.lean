-- Prove2me | Definitions.hex_31.hex_8f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ExtendMatrixByIdentityAlongIndicesMul
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ExtendMatrixByIdentityAlongIndicesMul
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T10:56:27.898891+00:00
-- url     : https://prove2.me/theorems/318fc084-0138-5b05-9534-f340687cde23
-- title:
--   Extend Matrix By Identity Along Indices Mul
-- statement:
--   Definitions and structural lemmas for Extend Matrix By Identity Along Indices Mul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/ExtendMatrixByIdentityAlongIndicesMul.lean

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Real
open scoped ENNReal NNReal ComplexConjugate
namespace UpperTheory.Esk.ReproducingFormulaLemmas
open UpperTheory.Esk
def mkP (t : ℂ) (h : t.im ≠ 0) : P := ⟨t, h⟩
end UpperTheory.Esk.ReproducingFormulaLemmas



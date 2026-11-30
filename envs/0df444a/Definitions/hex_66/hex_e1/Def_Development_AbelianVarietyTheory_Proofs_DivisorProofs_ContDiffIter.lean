-- Prove2me | Definitions.hex_66.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffIter
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffIter
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T14:27:26.18315+00:00
-- url     : https://prove2.me/theorems/66e10e3a-eb58-53d7-8201-6925f3bf8f68
-- title:
--   Cont Diff Iter
-- statement:
--   Definitions and structural lemmas for Cont Diff Iter, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffIter.lean

import Mathlib
import Definitions.hex_d9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TCoefMInMMul
import Definitions.hex_cd.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledKoszulTestFamilyHasDerivAtScaleStatement
import Definitions.hex_19.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmoothEventuallyZeroCutoffIntervalIntegralDeriStatement
import Definitions.hex_e7.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugationDerivCutoffPolynomialMemUnitarySpanStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.PsCo.Pc1 GlobalTheory.PsCo.Pc1.A
open scoped ContDiff
namespace GlobalTheory.PsCo.Pc1.Homot
noncomputable def scF (G : ℝ → ℝ) (j : ℕ) (s y : ℝ) : ℝ := s ^ j * iteratedDeriv (j + 1) G (s * y)
end GlobalTheory.PsCo.Pc1.Homot



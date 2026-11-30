-- Prove2me | Definitions.hex_23.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaHookBound
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaHookBound
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T11:00:55.59618+00:00
-- url     : https://prove2.me/theorems/23821a81-fda6-4dc7-9033-217384b019ee
-- title:
--   Kappa Hook Bound
-- statement:
--   Definitions and structural lemmas for Kappa Hook Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KappaHookBound.lean

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_2f.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaFormulaHookSchurStatement
import Definitions.hex_a5.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookTranslationInvariantStatement
import Definitions.hex_d8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookQuotientCoefficientBoundStatement
import Definitions.hex_da.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedDerivativeHomogeneousBoundStatement
import Definitions.hex_96.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeDerivativeRatioBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.DegreeFormula
namespace GlobalTheory.KapBound
end GlobalTheory.KapBound



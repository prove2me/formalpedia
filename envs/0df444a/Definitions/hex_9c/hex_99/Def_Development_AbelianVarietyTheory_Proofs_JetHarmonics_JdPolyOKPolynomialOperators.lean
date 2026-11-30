-- Prove2me | Definitions.hex_9c.hex_99.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_JdPolyOKPolynomialOperators
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_JdPolyOKPolynomialOperators
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T11:47:37.123372+00:00
-- url     : https://prove2.me/theorems/9c99e90f-2050-5cc9-af8c-07147c3166ef
-- title:
--   Jd Poly OKPolynomial Operators
-- statement:
--   Definitions and structural lemmas for Jd Poly OKPolynomial Operators, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/JdPolyOKPolynomialOperators.lean

import Mathlib
import Definitions.hex_d2.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_Jets_BasicLiftAll
import Definitions.hex_6b.hex_67.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentCorrectionU1_PolynomialBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
namespace GlobalTheory.HatNF
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U Formalism.FourierDecayAlt.P.BetaSesquilinearity PI.UnitaryCorollaryDerivatives
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section aux
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
end aux
end GlobalTheory.HatNF



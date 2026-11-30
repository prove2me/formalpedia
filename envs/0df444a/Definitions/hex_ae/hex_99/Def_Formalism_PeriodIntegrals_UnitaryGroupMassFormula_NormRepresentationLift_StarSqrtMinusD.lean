-- Prove2me | Definitions.hex_ae.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_StarSqrtMinusD
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_StarSqrtMinusD
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-30T16:40:39.093377+00:00
-- url     : https://prove2.me/theorems/ae9933d0-cdbb-5217-a9c2-7ab72729f7a7
-- title:
--   Star Sqrt Minus D
-- statement:
--   Definitions and structural lemmas for Star Sqrt Minus D, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NormRepresentationLift/StarSqrtMinusD.lean

import Mathlib
import Definitions.hex_24.hex_2e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_NormRepStepOfTrace
import Definitions.hex_04.hex_e9.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_DiscrB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate
namespace PI.NRL
open NumberField Formalism.BasicNotions Formalism.FrobeniusOrbits Polynomial
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end PI.NRL



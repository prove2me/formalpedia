-- Prove2me | Definitions.hex_2e.hex_34.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AlgebraicValuesFinite_FactorOne
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AlgebraicValuesFinite_FactorOne
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-24T21:44:14.725125+00:00
-- url     : https://prove2.me/theorems/2e346b65-f072-458e-9449-e700212ec9c4
-- title:
--   Factor One
-- statement:
--   Definitions and structural lemmas for Factor One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/AlgebraicValuesFinite/FactorOne.lean

import Definitions.hex_5b.hex_f6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AlgebraicValuesFinite_ClassSame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host Neutral.B1
namespace PI.AlgValsFin.W
variable {L : Type} [Field L] [NumberField L]
end PI.AlgValsFin.W



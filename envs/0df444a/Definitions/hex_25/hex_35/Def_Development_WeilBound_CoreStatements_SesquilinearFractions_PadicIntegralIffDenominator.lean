-- Prove2me | Definitions.hex_25.hex_35.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_PadicIntegralIffDenominator
-- name    : Development_WeilBound_CoreStatements_SesquilinearFractions_PadicIntegralIffDenominator
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T05:35:45.004251+00:00
-- url     : https://prove2.me/theorems/2535bb4c-227b-5c0a-b22e-449c42a825a5
-- title:
--   Padic Integral Iff Denominator
-- statement:
--   Definitions and structural lemmas for Padic Integral Iff Denominator, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/PadicIntegralIffDenominator.lean

import Definitions.hex_d3.hex_e5.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_ExistsUnitValueSkewHermitian
import Definitions.hex_0e.hex_a6.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_NIdeal
import Definitions.hex_77.hex_7e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FirstStatementF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl Polynomial
open scoped ComplexOrder
noncomputable section
namespace PositivityTheory.Xgf
namespace UI
variable {p : Nat.Primes}
end UI
end PositivityTheory.Xgf
end



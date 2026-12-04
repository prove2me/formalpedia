-- Prove2me | Definitions.hex_82.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IotaFacts
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IotaFacts
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T10:16:17.147455+00:00
-- url     : https://prove2.me/theorems/825faa30-e332-5562-b95f-d7aa33c19ccc
-- title:
--   Iota Facts
-- statement:
--   Definitions and structural lemmas for Iota Facts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/IotaFacts.lean

import Definitions.hex_47.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IotaSpec
import Definitions.hex_39.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IqBasic
import Definitions.hex_ee.hex_18.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocC
import Definitions.hex_32.hex_e2.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IofAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc Topology NumberField IsDedekindDomain
section SlopeTestRemainingChoices
variable {Ω : Type} [Field Ω] [CharZero Ω] {v : ℕ} [Fact v.Prime] (j : Ω →+* Om v)
variable [IsAlgClosure ℚ Ω]
end SlopeTestRemainingChoices



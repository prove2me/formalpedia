-- Prove2me | Definitions.hex_5c.hex_ea.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ExistsSecNeZero
-- name    : Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ExistsSecNeZero
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T21:05:42.656503+00:00
-- url     : https://prove2.me/theorems/5ceadce6-cd65-57e5-9500-58005dc5c73d
-- title:
--   Exists Sec Ne Zero
-- statement:
--   Definitions and structural lemmas for Exists Sec Ne Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/JetSurvey/ExistsSecNeZero.lean

import Mathlib
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_93.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TwistedPrincipalPolarisationSectionsBaseChange
import Definitions.hex_9e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HasTrivialKernelIff
import Definitions.hex_d6.hex_71.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulEllTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR
namespace GlobalTheory.TwistSpanExample
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R] (D : DegPre R) {k : ℕ}
end GlobalTheory.TwistSpanExample



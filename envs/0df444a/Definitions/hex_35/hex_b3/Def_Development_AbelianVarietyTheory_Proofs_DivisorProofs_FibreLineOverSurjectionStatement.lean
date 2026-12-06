-- Prove2me | Definitions.hex_35.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreLineOverSurjectionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreLineOverSurjectionStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T19:00:24.442758+00:00
-- url     : https://prove2.me/theorems/35b3bb0c-68a7-55c6-a0c8-8c08570a8a43
-- title:
--   Fibre Line Over Surjection Statement
-- statement:
--   Definitions and structural lemmas for Fibre Line Over Surjection Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreLineOverSurjectionStatement.lean

import Mathlib
import Definitions.hex_35.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreLineOverSurjection
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory



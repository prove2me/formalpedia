-- Prove2me | Definitions.hex_85.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RescaledUniformizationStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RescaledUniformizationStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T07:30:25.371168+00:00
-- url     : https://prove2.me/theorems/852f8967-3922-5b7f-94e8-9eb92984a7bf
-- title:
--   Rescaled Uniformization Statement
-- statement:
--   Definitions and structural lemmas for Rescaled Uniformization Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RescaledUniformizationStatement.lean

import Mathlib
import Definitions.hex_b8.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RescaledUniformization
import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (defCoord polydisc)
open scoped nonZeroDivisors
attribute [local instance] Over.cartesianMonoidalCategory



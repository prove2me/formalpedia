-- Prove2me | Definitions.hex_50.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppellHumbertDiagonalRealDualStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppellHumbertDiagonalRealDualStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T04:54:53.533974+00:00
-- url     : https://prove2.me/theorems/5098982e-b795-5e2e-a808-a57d8e89883c
-- title:
--   Appell Humbert Diagonal Real Dual Statement
-- statement:
--   Definitions and structural lemmas for Appell Humbert Diagonal Real Dual Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AppellHumbertDiagonalRealDualStatement.lean

import Mathlib
import Definitions.hex_c5.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppellHumbertDiagonalRealDual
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



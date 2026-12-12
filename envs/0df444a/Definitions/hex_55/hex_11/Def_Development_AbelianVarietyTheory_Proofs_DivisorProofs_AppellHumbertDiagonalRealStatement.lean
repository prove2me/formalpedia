-- Prove2me | Definitions.hex_55.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppellHumbertDiagonalRealStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppellHumbertDiagonalRealStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:08:19.72752+00:00
-- url     : https://prove2.me/theorems/55119b4e-e658-5df0-b9aa-aa8031eea70f
-- title:
--   Appell Humbert Diagonal Real Statement
-- statement:
--   Definitions and structural lemmas for Appell Humbert Diagonal Real Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AppellHumbertDiagonalRealStatement.lean

import Mathlib
import Definitions.hex_73.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppellHumbertDiagonalReal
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



-- Prove2me | Definitions.hex_1a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalAppellHumbertRealMultStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalAppellHumbertRealMultStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:44:19.712015+00:00
-- url     : https://prove2.me/theorems/1a8a2642-91f4-5b8f-a30c-292cb53e7763
-- title:
--   Diagonal Appell Humbert Real Mult Statement
-- statement:
--   Definitions and structural lemmas for Diagonal Appell Humbert Real Mult Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalAppellHumbertRealMultStatement.lean

import Mathlib
import Definitions.hex_e5.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalAppellHumbertRealMult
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



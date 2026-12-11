-- Prove2me | Definitions.hex_4a.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsoCancelPulledBundlesGermsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsoCancelPulledBundlesGermsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T19:05:41.49527+00:00
-- url     : https://prove2.me/theorems/4af03ae8-5eb4-5161-950d-da0065ca1b5c
-- title:
--   Exists Iso Cancel Pulled Bundles Germs Statement
-- statement:
--   Definitions and structural lemmas for Exists Iso Cancel Pulled Bundles Germs Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsoCancelPulledBundlesGermsStatement.lean

import Mathlib
import Definitions.hex_ae.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsoCancelPulledBundlesGerms
import Definitions.hex_9c.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifAlong
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_c8.hex_89.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.KeyEven
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open Classical



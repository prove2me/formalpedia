-- Prove2me | Definitions.hex_45.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecMapsSecPullOfPointwiseGermsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecMapsSecPullOfPointwiseGermsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:32:45.6401+00:00
-- url     : https://prove2.me/theorems/456b9455-8e3a-56f8-8a81-57b136bf24f6
-- title:
--   Sec Maps Sec Pull Of Pointwise Germs Statement
-- statement:
--   Definitions and structural lemmas for Sec Maps Sec Pull Of Pointwise Germs Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecMapsSecPullOfPointwiseGermsStatement.lean

import Mathlib
import Definitions.hex_7c.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecMapsSecPullOfPointwiseGerms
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



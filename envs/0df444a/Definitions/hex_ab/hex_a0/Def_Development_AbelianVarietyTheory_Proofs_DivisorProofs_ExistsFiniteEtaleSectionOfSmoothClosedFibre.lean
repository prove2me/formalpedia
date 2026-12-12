-- Prove2me | Definitions.hex_ab.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteEtaleSectionOfSmoothClosedFibre
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteEtaleSectionOfSmoothClosedFibre
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:07:54.456634+00:00
-- url     : https://prove2.me/theorems/aba04f92-4c7a-545e-83b5-0ed35b87fc0c
-- title:
--   Exists Finite Etale Section Of Smooth Closed Fibre
-- statement:
--   Definitions and structural lemmas for Exists Finite Etale Section Of Smooth Closed Fibre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteEtaleSectionOfSmoothClosedFibre.lean

import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_46.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSeparablePointSmoothLocalRingOpenStatement
import Definitions.hex_fb.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteEtaleLocalExtResidueFieldSeparableStatement
import Definitions.hex_59.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionWithRangeInOpenStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
namespace GlobalTheory.Mum
end GlobalTheory.Mum



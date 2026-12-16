-- Prove2me | Definitions.hex_2d.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameBundleNearClosedPointFiniteEtaleExt
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameBundleNearClosedPointFiniteEtaleExt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T04:03:04.733647+00:00
-- url     : https://prove2.me/theorems/2d6a7aa3-0369-595a-903c-488731a40aec
-- title:
--   Exists Frame Bundle Near Closed Point Finite Etale Ext
-- statement:
--   Definitions and structural lemmas for Exists Frame Bundle Near Closed Point Finite Etale Ext, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFrameBundleNearClosedPointFiniteEtaleExt.lean

import Mathlib
import Definitions.hex_2c.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameCarriedAlong
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_ab.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteEtaleSectionOfSmoothClosedFibre
import Definitions.hex_3c.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrpPullbackPointsLiftMulInv
import Definitions.hex_90.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeneratorDescendedBundleNearClosedPoint
import Definitions.hex_07.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCarriedFrameTheoremOfCubeStatement
import Definitions.hex_b4.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidifiedGaloisLinearisationCarriesRigidificatiStatement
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
noncomputable section
namespace GlobalTheory.Mum
end GlobalTheory.Mum



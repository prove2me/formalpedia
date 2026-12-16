-- Prove2me | Definitions.hex_87.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordinateExistenceOfPeriods
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordinateExistenceOfPeriods
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T04:33:50.365691+00:00
-- url     : https://prove2.me/theorems/87e8d5d7-1e91-5853-bc35-992be2cbe7e6
-- title:
--   Coordinate Existence Of Periods
-- statement:
--   Definitions and structural lemmas for Coordinate Existence Of Periods, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoordinateExistenceOfPeriods.lean

import Mathlib
import Definitions.hex_87.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_StepsNonvacuous
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDetGen
import Definitions.hex_62.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfFderivEqZero
import Definitions.hex_3c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsHolUnifReparam
import Definitions.hex_45.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeDeformationMultiplicationStatement
import Definitions.hex_fb.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetOmegaEqConstMulDetStatement
import Definitions.hex_21.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmTypeSeparatesEmbeddingsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.PeriodFamily
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (IsDefSum iterD defCoord polydisc)
open GlobalTheory.LatJet GlobalTheory.LatJet.An
open scoped Classical Topology
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.LatJet.An
namespace CoordProof
end CoordProof
end GlobalTheory.LatJet.An



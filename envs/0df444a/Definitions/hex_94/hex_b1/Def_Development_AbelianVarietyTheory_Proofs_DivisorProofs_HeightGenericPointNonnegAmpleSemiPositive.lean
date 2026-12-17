-- Prove2me | Definitions.hex_94.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightGenericPointNonnegAmpleSemiPositive
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightGenericPointNonnegAmpleSemiPositive
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T13:12:14.56566+00:00
-- url     : https://prove2.me/theorems/94b1ef23-7d48-588f-95f4-017ba7088ef3
-- title:
--   Height Generic Point Nonneg Ample Semi Positive
-- statement:
--   Definitions and structural lemmas for Height Generic Point Nonneg Ample Semi Positive, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightGenericPointNonnegAmpleSemiPositive.lean

import Mathlib
import Definitions.hex_2f.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmallFam
import Definitions.hex_10.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SmallSecTensTriv_0eb743cfefdcebfb
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_2f.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricDegreePosOfAmpleSemiPositiveStatement
import Definitions.hex_3b.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightAddMulGeometricDegreeNonnegOfSmallSectionStatement
import Definitions.hex_f4.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogCountRadiusOneLowerBoundAmpleSemiPosStatement
import Definitions.hex_2c.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepresentsBaseBundlesAndTrivial
import Definitions.hex_58.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallSectionsTwistedPowerEncardEqBall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.VolBr GlobalTheory.HSNef



-- Prove2me | Definitions.hex_fc.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BcMeasUniv
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BcMeasUniv
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T05:15:10.57172+00:00
-- url     : https://prove2.me/theorems/fc99e6b8-7b52-5da8-ad54-9257e604ad1d
-- title:
--   Bc Meas Univ
-- statement:
--   Definitions and structural lemmas for Bc Meas Univ, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BcMeasUniv.lean

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_09.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalInnerProductLift
import Definitions.hex_34.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedImmersionSurjectiveLine
import Definitions.hex_d2.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedFirstIsometricDualO1Statement
import Definitions.hex_26.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedSecondIsometricO1Statement
import Definitions.hex_e8.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianMatrixGreenValueStatement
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
open CategoryTheory AlgebraicGeometry TopologicalSpace MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.ProjSpace GlobalTheory.HermFrame GlobalTheory.ArInt
namespace GlobalTheory.TautFlag
end GlobalTheory.TautFlag



-- Prove2me | Definitions.hex_b9.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHarrisTaylorObjectOfPeriod
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHarrisTaylorObjectOfPeriod
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T20:57:02.00353+00:00
-- url     : https://prove2.me/theorems/b9c45a55-fc78-54ce-ad29-546c7328d024
-- title:
--   Exists Harris Taylor Object Of Period
-- statement:
--   Definitions and structural lemmas for Exists Harris Taylor Object Of Period, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHarrisTaylorObjectOfPeriod.lean

import Mathlib
import Definitions.hex_73.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Uniformised
import Definitions.hex_e0.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAbelianVarietyOfHalvedPeriodMapStatement
import Definitions.hex_76.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagFormTwoSmulAndKerStatement
import Definitions.hex_2b.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosatiAdjointIffBiextensionPullbacksIsomorphicStatement
import Definitions.hex_af.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BirigidifiedBundleKernelKilledOfComplexPointsStatement
import Definitions.hex_8f.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieConditionOfComplexExpIntertwinesActionStatement
import Definitions.hex_1b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimeToPTateSimilitudeComplexTorusStatement
import Definitions.hex_d2.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowEqOneOfPoincareKernelComplexStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix
open GlobalTheory.UPel.HT
namespace GlobalTheory.UPel.HT.Build
end GlobalTheory.UPel.HT.Build



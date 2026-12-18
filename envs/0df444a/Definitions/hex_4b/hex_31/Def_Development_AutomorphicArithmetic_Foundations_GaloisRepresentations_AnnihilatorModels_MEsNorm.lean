-- Prove2me | Definitions.hex_4b.hex_31.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_MEsNorm
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_MEsNorm
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T08:51:14.261995+00:00
-- url     : https://prove2.me/theorems/4b31daf7-93ed-5ebe-b661-842216e06f4c
-- title:
--   MEs Norm
-- statement:
--   Definitions and structural lemmas for MEs Norm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AnnihilatorModels/MEsNorm.lean

import Definitions.hex_65.hex_b1.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_FrobKill
import Definitions.hex_ff.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassifyingMapSymplecticLevelEquivariant
import Definitions.hex_19.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHarrisTaylorObjectPullbackBis
import Definitions.hex_c3.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScalarQuotientStatement
import Definitions.hex_ad.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagModelValueIndependent
import Definitions.hex_4f.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPotentialBlockDecomposition
import Definitions.hex_b9.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundlePartialBlockMap
import Definitions.hex_a4.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialFlagBundleMetricLine
import Definitions.hex_f0.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsReducedNormalModelGenericCorrespondence
import Definitions.hex_e5.hex_14.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_FiniteFlatCoverModelIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.ES



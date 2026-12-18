-- Prove2me | Definitions.hex_28.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyFlagPullback
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyFlagPullback
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T20:40:10.084864+00:00
-- url     : https://prove2.me/theorems/2843fc56-969f-5d2a-942a-abda10358b10
-- title:
--   Nonempty Flag Pullback
-- statement:
--   Definitions and structural lemmas for Nonempty Flag Pullback, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonemptyFlagPullback.lean

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_31.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairBundle
import Definitions.hex_b8.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagConcatenationExtension
import Definitions.hex_1a.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorBundleOverFieldHasFlag
import Definitions.hex_97.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShortExactVectorBundlesRankAdd
import Definitions.hex_8a.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppInjectiveOfFrames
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
open CategoryTheory Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.VB GlobalTheory.CovTest
namespace GlobalTheory.FlagTwoSteps
end GlobalTheory.FlagTwoSteps



-- Prove2me | Definitions.hex_a7.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FreeTraitHolds
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FreeTraitHolds
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-09T18:59:28.166397+00:00
-- url     : https://prove2.me/theorems/a79b8bbc-b427-5272-bc1c-947713849f0a
-- title:
--   Free Trait Holds
-- statement:
--   Definitions and structural lemmas for Free Trait Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FreeTraitHolds.lean

import Mathlib
import Definitions.hex_43.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HomExtNormalSt
import Definitions.hex_4d.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinOfIsPull
import Definitions.hex_b1.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SectionFramesMoveToCoverAndRingExtension
import Definitions.hex_cc.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGenOfFrames
import Definitions.hex_f8.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BasisGenericExtendsSectionsStatement
import Definitions.hex_48.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BasisLevelZeroSectionsStatement
import Definitions.hex_c3.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SectionBasisDomainRelationStatement
import Definitions.hex_47.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BasisLocalRingReductionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LN
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.TorRef
end GlobalTheory.TorRef
namespace GlobalTheory.TorRef
end GlobalTheory.TorRef



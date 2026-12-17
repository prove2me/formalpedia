-- Prove2me | Definitions.hex_b1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PresentationExtensionClosed
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PresentationExtensionClosed
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T19:33:40.926282+00:00
-- url     : https://prove2.me/theorems/b179f465-7bbb-59bc-b8cd-0a95a82e3fcb
-- title:
--   Presentation Extension Closed
-- statement:
--   Definitions and structural lemmas for Presentation Extension Closed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PresentationExtensionClosed.lean

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_c3.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroPresZeroMod
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFrameOfBijectiveStalk
import Definitions.hex_97.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShortExactVectorBundlesRankAdd
import Definitions.hex_40.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackPreservesLineBundleFlag
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.QCoh GlobalTheory.Vert GlobalTheory.MixedLocalChains GlobalTheory.FrobFilt
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FrobFilt.ExtPres
section Model
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {B : Vert.Model O}
end Model
end GlobalTheory.FrobFilt.ExtPres



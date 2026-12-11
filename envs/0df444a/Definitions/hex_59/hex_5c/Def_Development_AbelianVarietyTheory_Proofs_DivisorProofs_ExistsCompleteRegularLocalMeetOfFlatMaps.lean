-- Prove2me | Definitions.hex_59.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompleteRegularLocalMeetOfFlatMaps
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompleteRegularLocalMeetOfFlatMaps
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T06:08:18.239435+00:00
-- url     : https://prove2.me/theorems/595cef7c-0ef9-5f8b-ac6b-93d336e88ab3
-- title:
--   Exists Complete Regular Local Meet Of Flat Maps
-- statement:
--   Definitions and structural lemmas for Exists Complete Regular Local Meet Of Flat Maps, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompleteRegularLocalMeetOfFlatMaps.lean

import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_bb.hex_36.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsRegularOfSupportDimQuotientAddLengthLe
import Definitions.hex_79.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRegularCompletionFlatStatement
import Definitions.hex_e4.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRegularLocalExtensionWithSimpleRootStatement
import Definitions.hex_7d.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMonicSimpleRootGeneratorResidueStatement
import Definitions.hex_e7.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExtensionEtaleCompletionToCompleteLocalStatement
import Definitions.hex_1c.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomFlatOfCompFlatOfMapMaximalIdealStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
namespace GlobalTheory
end GlobalTheory



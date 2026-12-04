-- Prove2me | Definitions.hex_d6.hex_14.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOtherSplitPlaceWithDistinctRealPlace
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOtherSplitPlaceWithDistinctRealPlace
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T11:04:53.255809+00:00
-- url     : https://prove2.me/theorems/d614e4a7-d941-592c-bde3-b51353f520d7
-- title:
--   Exists Other Split Place With Distinct Real Place
-- statement:
--   Definitions and structural lemmas for Exists Other Split Place With Distinct Real Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsOtherSplitPlaceWithDistinctRealPlace.lean

import Mathlib
import Definitions.hex_42.hex_60.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EqOneOfMemLev
import Definitions.hex_b3.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrimeSplitCm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host
open GlobalTheory.HeckeUnrExt
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele (ideleMap ideleConj)
namespace GlobalTheory.OtherSplitPlace
end GlobalTheory.OtherSplitPlace



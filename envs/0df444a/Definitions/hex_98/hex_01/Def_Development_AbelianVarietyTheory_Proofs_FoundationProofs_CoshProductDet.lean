-- Prove2me | Definitions.hex_98.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoshProductDet
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoshProductDet
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T19:10:25.723145+00:00
-- url     : https://prove2.me/theorems/98012005-5865-5d10-a8b4-402dcb446930
-- title:
--   Cosh Product Det
-- statement:
--   Definitions and structural lemmas for Cosh Product Det, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CoshProductDet.lean

import Mathlib
import Definitions.hex_0f.hex_8b.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SingularValueFrame
import Definitions.hex_c4.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSvd
import Definitions.hex_33.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasDerivAtLogCosh
import Definitions.hex_52.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDerivedActionsTensorMembers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.RealRankSubgroupMembership
namespace GlobalTheory.DetExpP
end GlobalTheory.DetExpP



-- Prove2me | Definitions.hex_95.hex_cf.Def_Development_EtaleCohomology_KummerTheory_PlacePfVal
-- name    : Development_EtaleCohomology_KummerTheory_PlacePfVal
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T19:22:53.400235+00:00
-- url     : https://prove2.me/theorems/95cf47dc-fe19-5b48-ad22-9fcaeeee0cd2
-- title:
--   Place Pf Val
-- statement:
--   Definitions and structural lemmas for Place Pf Val, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/PlacePfVal.lean

import Definitions.hex_8a.hex_73.Def_Development_EtaleCohomology_KummerTheory_PlacePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.EtC Polynomial
namespace LateralTheory.KummerTheory.ValAICPf
variable {K : Type} [Field K] [IsAlgClosed K] (T : ValuationSubring K)
end LateralTheory.KummerTheory.ValAICPf



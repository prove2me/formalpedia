-- Prove2me | Definitions.hex_cd.hex_54.Def_Development_EtaleCohomology_KummerTheory_RedEpiPf
-- name    : Development_EtaleCohomology_KummerTheory_RedEpiPf
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T19:30:18.65255+00:00
-- url     : https://prove2.me/theorems/cd54a3c9-5ca7-58d5-bbf3-d2dcdf64bd41
-- title:
--   Red Epi Pf
-- statement:
--   Definitions and structural lemmas for Red Epi Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/RedEpiPf.lean

import Definitions.hex_2b.hex_b2.Def_Development_EtaleCohomology_KummerTheory_BockCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
namespace LateralTheory.KummerTheory.RedEpiPf
open LateralTheory.KummerTheory.BockCut
end LateralTheory.KummerTheory.RedEpiPf



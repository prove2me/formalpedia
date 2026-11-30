-- Prove2me | Definitions.hex_ab.hex_f3.Def_Development_EtaleCohomology_KummerTheory_RedKerPf
-- name    : Development_EtaleCohomology_KummerTheory_RedKerPf
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T19:29:01.715426+00:00
-- url     : https://prove2.me/theorems/abf3893d-0699-5b24-8c65-e44e7e84487c
-- title:
--   Red Ker Pf
-- statement:
--   Definitions and structural lemmas for Red Ker Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/RedKerPf.lean

import Definitions.hex_2b.hex_b2.Def_Development_EtaleCohomology_KummerTheory_BockCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
namespace LateralTheory.KummerTheory.RedKerPf
open LateralTheory.KummerTheory.BockCut
end LateralTheory.KummerTheory.RedKerPf



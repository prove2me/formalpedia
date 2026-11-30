-- Prove2me | Definitions.hex_6a.hex_06.Def_Development_EtaleCohomology_TateTwists_EtaleChapterCThree
-- name    : Development_EtaleCohomology_TateTwists_EtaleChapterCThree
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T19:12:36.384436+00:00
-- url     : https://prove2.me/theorems/6a06fd1e-6a88-5a17-9a8a-a9e9e179c309
-- title:
--   Etale Chapter CThree
-- statement:
--   Definitions and structural lemmas for Etale Chapter CThree, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleChapterCThree.lean

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
def LateralTheory.EtaleFoundations.EtaleChapterCThree : Prop :=
  GlobalTheory.EtC.C3



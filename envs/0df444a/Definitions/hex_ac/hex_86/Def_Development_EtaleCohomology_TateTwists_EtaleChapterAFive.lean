-- Prove2me | Definitions.hex_ac.hex_86.Def_Development_EtaleCohomology_TateTwists_EtaleChapterAFive
-- name    : Development_EtaleCohomology_TateTwists_EtaleChapterAFive
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T19:12:31.832209+00:00
-- url     : https://prove2.me/theorems/ac864058-ce4a-5136-8140-9ee1d701f315
-- title:
--   Etale Chapter AFive
-- statement:
--   Definitions and structural lemmas for Etale Chapter AFive, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleChapterAFive.lean

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
def LateralTheory.EtaleFoundations.EtaleChapterAFive : Prop :=
  GlobalTheory.EtC.A5



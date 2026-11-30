-- Prove2me | Definitions.hex_1f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HensIsLocalRingAndIsLocalHomOf
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HensIsLocalRingAndIsLocalHomOf
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T18:47:00.545792+00:00
-- url     : https://prove2.me/theorems/1f9c1ce1-50f9-5960-9c2b-346af38b04aa
-- title:
--   Hens Is Local Ring And Is Local Hom Of
-- statement:
--   Definitions and structural lemmas for Hens Is Local Ring And Is Local Hom Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HensIsLocalRingAndIsLocalHomOf.lean

import Mathlib
import Definitions.hex_f4.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstPreorder
import Definitions.hex_29.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointedEtaleNeighbourhoodLocalRingIsDirectedStatement
import Definitions.hex_ef.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleNbhdLocalRingTransitionMapIsLocalHomInjectiStatement
import Definitions.hex_71.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointedEtaleNbhdTransitionMapDirectedSystemStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
noncomputable section
namespace GlobalTheory.Henselisation
namespace LocalLimit
variable {R : Type} [CommRing R] [IsLocalRing R]
end LocalLimit
end GlobalTheory.Henselisation
end



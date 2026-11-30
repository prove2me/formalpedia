-- Prove2me | Definitions.hex_f0.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSpaceCoveringMap
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSpaceCoveringMap
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T10:32:01.945809+00:00
-- url     : https://prove2.me/theorems/f010926f-7b6e-4dd9-977d-f833e1f7219e
-- title:
--   Etale Space Covering Map
-- statement:
--   Definitions and structural lemmas for Etale Space Covering Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleSpaceCoveringMap.lean

import Mathlib
import Definitions.hex_8e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenGraph
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PrimLift
namespace GlobalTheory.PrimLift.SphericalEisensteinCover
variable {X : Type} [TopologicalSpace X] {P : Set X → (X → ℂ) → Prop}
end GlobalTheory.PrimLift.SphericalEisensteinCover



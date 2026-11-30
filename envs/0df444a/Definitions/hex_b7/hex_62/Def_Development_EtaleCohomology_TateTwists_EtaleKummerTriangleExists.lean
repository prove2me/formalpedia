-- Prove2me | Definitions.hex_b7.hex_62.Def_Development_EtaleCohomology_TateTwists_EtaleKummerTriangleExists
-- name    : Development_EtaleCohomology_TateTwists_EtaleKummerTriangleExists
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T19:38:38.469614+00:00
-- url     : https://prove2.me/theorems/b7625c1c-02e0-511d-a0ac-303300da5f22
-- title:
--   Etale Kummer Triangle Exists
-- statement:
--   Definitions and structural lemmas for Etale Kummer Triangle Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleKummerTriangleExists.lean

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
def LateralTheory.EtaleFoundations.EtaleKummerTriangleExists : Prop :=
  ∀ (q : ℕ) [NeZero q], IsKum q (kumT q)



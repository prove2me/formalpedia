-- Prove2me | Definitions.hex_c0.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JInvariantEqualSl2Orbit
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_JInvariantEqualSl2Orbit
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T11:37:25.563904+00:00
-- url     : https://prove2.me/theorems/c0cddb4b-72c9-402b-acc3-6de956d92374
-- title:
--   JInvariant Equal Sl2 Orbit
-- statement:
--   Definitions and structural lemmas for JInvariant Equal Sl2 Orbit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/JInvariantEqualSl2Orbit.lean

import Mathlib
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe
import Definitions.hex_22.hex_2c.Def_GroundTheory_GlobalFields_ComplexMultiplication_JInvariantHomothety
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Filter GlobalTheory.OddFrame
open ModularForm (E₄ E₆)
open scoped MatrixGroups ModularForm Manifold Topology
namespace GlobalTheory.JOrbit
open GroundTheory.Global.Elliptic
end GlobalTheory.JOrbit



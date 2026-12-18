-- Prove2me | Definitions.hex_39.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaExtensionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaExtensionStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T22:47:06.93273+00:00
-- url     : https://prove2.me/theorems/39e99d13-e807-583b-926c-c3c54572c723
-- title:
--   Omega Extension Statement
-- statement:
--   Definitions and structural lemmas for Omega Extension Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OmegaExtensionStatement.lean

import Mathlib
import Definitions.hex_b1.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutsSecOfIsLat
import Definitions.hex_b2.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorBundleMapDeterminedGeneric
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open GlobalTheory.Twist (resM)
set_option backward.isDefEq.respectTransparency false
namespace GlobalTheory.OmegaHT
end GlobalTheory.OmegaHT



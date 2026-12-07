-- Prove2me | Definitions.hex_a3.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightInvariantUnderSubgroup
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightInvariantUnderSubgroup
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T13:40:35.570552+00:00
-- url     : https://prove2.me/theorems/a32a89cd-b05b-51de-85a6-5be30ccb6a93
-- title:
--   Right Invariant Under Subgroup
-- statement:
--   Definitions and structural lemmas for Right Invariant Under Subgroup, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RightInvariantUnderSubgroup.lean

import Mathlib
import Definitions.hex_e1.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLiftMemLiftSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ThK.SplitInv
namespace GlobalTheory.ThK.SplitInv.TrivQuot
variable {H : Type} [Group H]
def rtL (k : H) : (H → ℂ) →ₗ[ℂ] (H → ℂ) := LinearMap.funLeft ℂ ℂ (fun g => g * k)
end GlobalTheory.ThK.SplitInv.TrivQuot



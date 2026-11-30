-- Prove2me | Definitions.hex_6e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormXLeOneOfNsmulEqZero
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormXLeOneOfNsmulEqZero
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T19:38:38.713601+00:00
-- url     : https://prove2.me/theorems/6e9a1553-7abe-5b4b-8cfa-bc3dc01ec727
-- title:
--   Norm XLe One Of Nsmul Eq Zero
-- statement:
--   Definitions and structural lemmas for Norm XLe One Of Nsmul Eq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormXLeOneOfNsmulEqZero.lean

import Mathlib
import Definitions.hex_89.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormAddOfLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.TorsionIntegral
open IsUltrametricDist WeierstrassCurve
variable {K : Type} [NormedField K] [IsUltrametricDist K]
noncomputable def param {W : Affine K} : W.Point → K
  | .zero => 0
  | .some x y _ => x / y
def Near {W : Affine K} (M : ℝ) : W.Point → Prop
  | .zero => True
  | .some x _ _ => M ≤ ‖x‖
end GlobalTheory.TorsionIntegral



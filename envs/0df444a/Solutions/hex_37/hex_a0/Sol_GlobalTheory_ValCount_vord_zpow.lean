-- Prove2me | solution 1 for GlobalTheory.ValCount.vord_zpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:42:50.018673+00:00
-- url     : https://prove2.me/submissions/73aea5a0-8588-4ad5-8eff-cbeb24cc5c16

import Mathlib
import Definitions.hex_93.hex_da.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ValCount
import Theorems.hex_44.hex_98.Thm_GlobalTheory_ValCount_coe_vres
import Theorems.hex_d2.hex_b8.Thm_GlobalTheory_ValCount_vord_eq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ValCount.coe_vres

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open IsLocalRing
open GlobalTheory GlobalTheory.ValCount
variable {K L : Type} [Field K] [Field L]
namespace GlobalTheory.ValCount
theorem _root_.solution (V : ValuationSubring L) (x : L) (n : ℤ) : vord V (x ^ n) = n * vord V x := by
  by_cases h : IsDiscreteValuationRing V
  · rw [vord_eq, vord_eq, map_zpow₀, WithZero.log_zpow, zsmul_eq_mul, Int.cast_id]
  · simp [vord, h]
end GlobalTheory.ValCount

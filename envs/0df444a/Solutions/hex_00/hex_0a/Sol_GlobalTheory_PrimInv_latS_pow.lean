-- Prove2me | solution 1 for GlobalTheory.PrimInv.latS_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:09:47.747698+00:00
-- url     : https://prove2.me/submissions/d32ee8d2-69c5-4144-ac12-d336153d6abd

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_6d.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationSubringNonunitsPowModEqZeroStatement
import Definitions.hex_30.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimitiveHahnSeriesInvertibleModPrimePow
import Theorems.hex_17.hex_e8.Thm_GlobalTheory_PrimInv_latS_mul
import Theorems.hex_56.hex_eb.Thm_GlobalTheory_PrimInv_latS_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.PrimInv
variable {Ω : Type} [Field Ω]
variable {L : ℕ}
namespace GlobalTheory.PrimInv
theorem _root_.solution {Y : HahnSeries ℚ Ω} (hY : LatS L Y) (k : ℕ) : LatS L (Y ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact latS_one
  | succ k ih => rw [pow_succ]; exact latS_mul ih hY
end GlobalTheory.PrimInv

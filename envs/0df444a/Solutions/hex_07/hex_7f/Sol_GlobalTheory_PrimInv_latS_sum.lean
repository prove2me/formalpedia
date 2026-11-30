-- Prove2me | solution 1 for GlobalTheory.PrimInv.latS_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:14:42.293729+00:00
-- url     : https://prove2.me/submissions/ba9abfe1-41b0-4d83-b299-935a486c5274

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_6d.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationSubringNonunitsPowModEqZeroStatement
import Definitions.hex_30.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimitiveHahnSeriesInvertibleModPrimePow
import Theorems.hex_c1.hex_61.Thm_GlobalTheory_PrimInv_latS_add
import Theorems.hex_58.hex_f3.Thm_GlobalTheory_PrimInv_latS_zero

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
theorem _root_.solution {s : Finset ℕ} {f : ℕ → HahnSeries ℚ Ω} (h : ∀ i, LatS L (f i)) : LatS L (∑ i ∈ s, f i) :=
  Finset.sum_induction _ (LatS L) (fun _ _ => latS_add) latS_zero (fun i _ => h i)
end GlobalTheory.PrimInv

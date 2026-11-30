-- Prove2me | solution 1 for GlobalTheory.PrimInv.intS_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:04:47.059566+00:00
-- url     : https://prove2.me/submissions/cbe00fab-3ec2-4808-a992-e781a4b7b9d4

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_6d.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationSubringNonunitsPowModEqZeroStatement
import Definitions.hex_30.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimitiveHahnSeriesInvertibleModPrimePow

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
variable {A : ValuationSubring Ω}
namespace GlobalTheory.PrimInv
theorem _root_.solution {s : Finset ℕ} {f : ℕ → HahnSeries ℚ Ω} (h : ∀ i, IntS A (f i)) : IntS A (∑ i ∈ s, f i) := by
  intro r
  rw [HahnSeries.coeff_sum]
  exact Finset.sum_induction _ (· ∈ A) (fun _ _ => add_mem) (zero_mem A) (fun i _ => h i r)
end GlobalTheory.PrimInv

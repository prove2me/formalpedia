-- Prove2me | solution 1 for GlobalTheory.LiftSizeCompare.hookProd_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:49:45.031378+00:00
-- url     : https://prove2.me/submissions/f0d396eb-21c4-47f9-ba97-94345d56d7ad

import Mathlib
import Definitions.hex_5b.hex_a3.Def_Formalism_SharpRestriction_Divisibility_PlaceRankTwoOne
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_5c.hex_8a.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_ThetaLift
import Definitions.hex_4e.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HookREqHookProd
import Theorems.hex_55.hex_74.Thm_GlobalTheory_LiftSizeCompare_row_hook

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions
open GlobalTheory GlobalTheory.LiftSizeCompare
open GlobalTheory.IndefiniteRowSideFullHecke.SchurTensorLattices
namespace GlobalTheory.LiftSizeCompare
theorem _root_.solution (n : ℕ) (ν : ℕ → ℕ) (hν : ∀ x y, x ≤ y → y < n → ν y ≤ ν x) :
    hookProd n ν * ∏ r ∈ Finset.range n, ∏ l ∈ Finset.Ioo r n, (ν r - ν l + (l - r)) =
      ∏ r ∈ Finset.range n, (ν r + n - 1 - r).factorial := by
  unfold hookProd
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r hr => ?_
  have hr' := Finset.mem_range.1 hr
  have e : r + 1 + (n - 1 - r) = n := by omega
  have h := row_hook ν r (n - 1 - r) (fun x y hxy hy => hν x y hxy (by omega))
  rw [e] at h
  rw [h]
  congr 1
  omega
end GlobalTheory.LiftSizeCompare

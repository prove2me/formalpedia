-- Prove2me | solution 1 for BKAR.Forest.allBranchesBoundaryExpansion_stable_of_activeEdges_card_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T09:43:23.175966+00:00
-- url     : https://prove2.me/submissions/27dad1e0-5f03-450c-96da-7c30cfe6ff1f

import Definitions.hex_63.hex_d9.Def_BKAR_CubePartition_Support
import Definitions.hex_25.hex_65.Def_BKAR_OrderedAssembly_LocalRecursion
import Definitions.hex_30.hex_3e.Def_BKAR_OrderedAssembly_AllBranches
import Theorems.hex_7b.hex_f8.Thm_BKAR_Forest_allBranchesBoundaryExpansion_zero
import Theorems.hex_f1.hex_ba.Thm_BKAR_Forest_allBranchesBoundaryExpansion_succ
import Theorems.hex_d3.hex_a8.Thm_BKAR_EdgePath_IsSimplePath_reverse
import Theorems.hex_d7.hex_5c.Thm_BKAR_Forest_ActiveExtension_activeEdges_card_lt
import Theorems.hex_53.hex_74.Thm_BKAR_Forest_EdgeExtension_activeEdges_card_lt


set_option autoImplicit false
noncomputable section
open BKAR
open BKAR.Forest
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace BKAR.Forest
theorem _root_.solution
    (choices : ActiveExtensionChoice V) :
    ∀ (n : Nat) (F : Forest V) (pref : List (Edge V))
      (prefixTs : List ℝ) (top : ℝ) (ρ : (Edge V → ℝ) → ℝ),
      F.activeEdges.card ≤ n →
      allBranchesBoundaryExpansion choices (n + 1) F pref prefixTs top ρ =
        allBranchesBoundaryExpansion choices n F pref prefixTs top ρ
  | 0, F, pref, prefixTs, top, ρ, hle => by
      have hcard : F.activeEdges.card = 0 :=
        Nat.eq_zero_of_le_zero hle
      have hF : F.activeEdges = ∅ :=
        Finset.card_eq_zero.mp hcard
      rw [allBranchesBoundaryExpansion_succ,
        allBranchesBoundaryExpansion_zero]
      have hattach : F.activeEdges.attach = ∅ := by
        rw [hF]
        rfl
      rw [hattach, Finset.sum_empty, add_zero]
  | n + 1, F, pref, prefixTs, top, ρ, hle => by
      rw [allBranchesBoundaryExpansion_succ,
        allBranchesBoundaryExpansion_succ]
      apply congrArg
        (fun r =>
          mixedPartialList pref.reverse ρ
            (F.standardInterp (F.paramsOfOrder pref prefixTs)) + r)
      apply Finset.sum_congr rfl
      intro e _
      apply intervalIntegral.integral_congr
      intro t _
      have hlt :
          (choices F e).forest.activeEdges.card < F.activeEdges.card :=
        (choices F e).activeEdges_card_lt
      have hchild_le : (choices F e).forest.activeEdges.card ≤ n :=
        Nat.lt_succ_iff.mp (hlt.trans_le hle)
      exact
        solution
          choices n (choices F e).forest (pref ++ [e.val])
          (prefixTs ++ [t]) t ρ hchild_le
end BKAR.Forest

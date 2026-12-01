-- Prove2me | solution 1 for Panoptic.empareja_a_lo_sumo_una
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:07:17.330283+00:00
-- url     : https://prove2.me/submissions/19b4ec9f-2652-4b85-8935-184d24d9fe1e

import Definitions.hex_43.hex_4f.Def_PanopticDuplicados
import Definitions.hex_6c.hex_c1.Def_PanopticTecho
import Theorems.hex_e2.hex_06.Thm_Panoptic_card_inter_gt_of_iou

set_option autoImplicit true
open Panoptic
open Finset
variable {α : Type*} [DecidableEq α]
namespace Panoptic
theorem _root_.solution (P A B : Finset α) (hAB : Disjoint A B)
    (hA : (1 : ℝ) / 2 < iou P A) (hB : (1 : ℝ) / 2 < iou P B) : False := by
  have hpa := card_inter_gt_of_iou P A hA
  have hpb := card_inter_gt_of_iou P B hB
  have hdis : Disjoint (P ∩ A) (P ∩ B) :=
    (hAB.mono inter_subset_right inter_subset_right)
  have hsub : (P ∩ A) ∪ (P ∩ B) ⊆ P := union_subset inter_subset_left inter_subset_left
  have hcard : ((P ∩ A).card : ℝ) + ((P ∩ B).card : ℝ) ≤ (P.card : ℝ) := by
    have : (P ∩ A).card + (P ∩ B).card = ((P ∩ A) ∪ (P ∩ B)).card :=
      (card_union_of_disjoint hdis).symm
    have h2 : ((P ∩ A) ∪ (P ∩ B)).card ≤ P.card := card_le_card hsub
    exact_mod_cast this ▸ h2
  linarith
end Panoptic

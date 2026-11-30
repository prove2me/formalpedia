-- Prove2me | solution 1 for PositivityTheory.KB.SimplicialChains.ibd_icmap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:30:57.096781+00:00
-- url     : https://prove2.me/submissions/31dd3f08-e495-49ae-995f-26bab81da016

import Mathlib
import Definitions.hex_bf.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_RationalSuccAbove_RatSuccAboveSucc
import Theorems.hex_d4.hex_8b.Thm_PositivityTheory_KB_SimplicialChains_eq_of_single
import Theorems.hex_ae.hex_8d.Thm_PositivityTheory_KB_SimplicialChains_icmap_single
import Theorems.hex_c5.hex_f1.Thm_PositivityTheory_KB_SimplicialChains_ibd_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SimplicialChains
variable {G : Type} [Group G]
namespace PositivityTheory.KB.SimplicialChains
theorem _root_.solution {H : Type} [Group H] (f : G →* H) (m : ℕ) (z : HC G (m + 1)) :
    ibd H m (icmap f (m + 1) z) = icmap f m (ibd G m z) := by
  refine eq_of_single (ibd H m ∘ₗ icmap f (m + 1)) (icmap f m ∘ₗ ibd G m) (fun x => ?_) z
  simp only [LinearMap.comp_apply, icmap_single, ibd_single, map_add, map_sum, map_smul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 2
  funext i
  simp only [Fin.contractNth]
  split_ifs <;> simp
end PositivityTheory.KB.SimplicialChains

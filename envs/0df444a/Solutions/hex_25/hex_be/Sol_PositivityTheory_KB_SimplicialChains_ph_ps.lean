-- Prove2me | solution 1 for PositivityTheory.KB.SimplicialChains.ph_ps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T23:59:48.161023+00:00
-- url     : https://prove2.me/submissions/0db05263-d950-468e-b790-d50da60c69ce

import Mathlib
import Definitions.hex_bf.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_RationalSuccAbove_RatSuccAboveSucc
import Theorems.hex_d4.hex_8b.Thm_PositivityTheory_KB_SimplicialChains_eq_of_single
import Theorems.hex_27.hex_02.Thm_PositivityTheory_KB_SimplicialChains_ph_single
import Theorems.hex_8b.hex_81.Thm_PositivityTheory_KB_SimplicialChains_ps_single
import Theorems.hex_c7.hex_b7.Thm_PositivityTheory_KB_SimplicialChains_rat_partialProd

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
theorem _root_.solution (n : ℕ) (z : HC G n) : ph n (ps n z) = z := by
  refine eq_of_single (ph n ∘ₗ ps n) LinearMap.id (fun t => ?_) z
  simp only [LinearMap.comp_apply, ps_single, ph_single, rat_partialProd, LinearMap.id_apply]
end PositivityTheory.KB.SimplicialChains

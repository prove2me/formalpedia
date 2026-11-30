-- Prove2me | solution 2 for PositivityTheory.KB.SimplicialChains.homotopy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:19:03.895592+00:00
-- url     : https://prove2.me/submissions/24ba38ac-9604-4ca4-8254-5cca496c62ee

import Mathlib
import Definitions.hex_bf.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_RationalSuccAbove_RatSuccAboveSucc
import Theorems.hex_f8.hex_66.Thm_PositivityTheory_KB_SimplicialChains_hD_spec
import Theorems.hex_25.hex_be.Thm_PositivityTheory_KB_SimplicialChains_ph_ps
import Theorems.hex_7d.hex_56.Thm_PositivityTheory_KB_SimplicialChains_ph_rho
import Theorems.hex_29.hex_68.Thm_PositivityTheory_KB_SimplicialChains_ibd_ph
import Theorems.hex_42.hex_46.Thm_PositivityTheory_KB_SimplicialChains_ph_hD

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
theorem _root_.solution (a : G) (m : ℕ) (z : HC G (m + 1)) :
    ibd G (m + 1) (hI a (m + 1) z) + hI a m (ibd G m z) =
      z - icmap (MulAut.conj a⁻¹).toMonoidHom (m + 1) z := by
  have hz : z = ph (m + 1) (ps (m + 1) z) := (ph_ps _ z).symm
  rw [hz, ← ph_hD, ibd_ph, ibd_ph, ← ph_hD, ← map_add, hD_spec, map_sub, ph_rho]
end PositivityTheory.KB.SimplicialChains

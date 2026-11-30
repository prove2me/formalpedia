-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.InvChr.ell_gbar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:49:34.226449+00:00
-- url     : https://prove2.me/submissions/68e510a2-bc7e-44c5-bae5-7198763b3b0d

import Definitions.hex_b1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvCharA
import Definitions.hex_b1.hex_cc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvCharB
import Theorems.hex_87.hex_f6.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvChr_not_isW_eI
import Theorems.hex_6f.hex_39.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvChr_gbar_apply_off
import Theorems.hex_79.hex_a5.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvChr_gbar_mulVec_off

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.InvChr
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}
variable {γ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ} (hE : IsUnit (embWb k r γ).det)
include hE
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.InvChr
theorem _root_.solution (z : Fin (2 * r + k + 1) → ℂ) (hz : cc γ z = z) (g : Mat k r) :
    ell k r z (gbar k r γ g) = conj (ell k r z g) := by
  unfold ell
  rw [map_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  split_ifs with h
  · exact gbar_apply_off hE g _ _ (not_isW_eI a) (not_isW_eI _)
  · exact gbar_mulVec_off hE g z hz _ (not_isW_eI a)
end ReciprocityTheory.ChartRestriction.DS.Mult1.InvChr

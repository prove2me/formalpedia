-- Prove2me | solution 1 for PositivityTheory.RgFd.one_le_lead_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T16:18:06.353168+00:00
-- url     : https://prove2.me/submissions/10cbbb23-23c0-42a8-8e09-994698ca7020

import Definitions.hex_ab.hex_62.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_HlamStable
import Definitions.hex_84.hex_da.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PhiFacts
import Definitions.hex_97.hex_15.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ExpInPPosDef
import Definitions.hex_1f.hex_82.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FiPmatEqFiOneSmulPmat
import Definitions.hex_5b.hex_65.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_PositiveDefiniteConjugates_DzSubMuNextNonneg
import Theorems.hex_5b.hex_d6.Thm_PositivityTheory_RgFd_exists_pmat
import Theorems.hex_17.hex_4e.Thm_ReciprocityTheory_ChartRestriction_DS_S7_exp_noncompactPart_posDef
import Theorems.hex_12.hex_63.Thm_ReciprocityTheory_ChartRestriction_DS_fi_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped ComplexOrder
open PositivityTheory PositivityTheory.RgFd
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
namespace PositivityTheory.RgFd
theorem _root_.solution {ε : Fin n → Bool} {X : Matrix (Fin n) (Fin n) ℂ} (hX : inP ε X) (i : ℕ) (hi : i ≤ n) :
    1 ≤ (lead i (NormedSpace.exp X)).re := by
  obtain ⟨z, hz⟩ := exists_pmat hX
  have h0 := ReciprocityTheory.ChartRestriction.DS.fi_nonneg z i
  rw [hz] at h0
  have hpos : 0 < (lead i (NormedSpace.exp X)).re := by
    have hsub := (ReciprocityTheory.ChartRestriction.DS.S7.exp_noncompactPart_posDef hX).submatrix (Fin.castLE_injective hi)
    show 0 < (if h : i ≤ n then ((NormedSpace.exp X).submatrix (Fin.castLE h) (Fin.castLE h)).det else 0).re
    rw [dif_pos hi]
    exact (Complex.pos_iff.1 hsub.det_pos).1
  exact (Real.log_nonneg_iff hpos).1 h0
end PositivityTheory.RgFd

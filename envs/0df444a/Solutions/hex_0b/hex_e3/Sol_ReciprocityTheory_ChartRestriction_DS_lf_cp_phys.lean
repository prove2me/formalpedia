-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.lf_cp_phys
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:28:51.745136+00:00
-- url     : https://prove2.me/submissions/98dfba93-84b4-4f72-9e32-c988a1e84c17

import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFockA
import Definitions.hex_15.hex_b7.Def_Formalism_RealPlaceAnalysis_StatementKT
import Definitions.hex_99.hex_73.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFockB
import Theorems.hex_1c.hex_57.Thm_ReciprocityTheory_ChartRestriction_DS_lf_mem_phys
import Theorems.hex_3d.hex_73.Thm_ReciprocityTheory_ChartRestriction_DS_lf_cp_basis_of_mem
import Theorems.hex_2e.hex_65.Thm_ReciprocityTheory_ChartRestriction_DS_lf_cp_cm_basis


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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution {ε : Fin n → Bool} {i a : Fin n} (hia : ε i = true ∧ ε a = false)
    {S : Finset (Fin (n * n))} (hS : S ⊆ lfPhysModes ε) :
    ∃ c : ℂ, ∃ U, U ⊆ lfPhysModes ε ∧ cpFock i a (fockBasis n S) = c • fockBasis n U := by
  by_cases hx : finProdFinEquiv (i, a) ∈ S
  · exact ⟨0, S, hS, by rw [zero_smul]; exact lf_cp_basis_of_mem (x := (i, a)) hx⟩
  · obtain ⟨σ, -, h1, -⟩ := lf_cp_cm_basis (x := (i, a)) hx
    exact ⟨σ, insert (finProdFinEquiv (i, a)) S, Finset.insert_subset ((lf_mem_phys ε i a).2 hia) hS, h1⟩
end ReciprocityTheory.ChartRestriction.DS

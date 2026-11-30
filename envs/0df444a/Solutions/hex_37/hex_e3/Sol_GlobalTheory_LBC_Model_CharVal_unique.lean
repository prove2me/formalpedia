-- Prove2me | solution 1 for GlobalTheory.LBC.Model.CharVal_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:07:41.103139+00:00
-- url     : https://prove2.me/submissions/366de48b-4ea2-4cc2-a1a8-807168aeb178

import Mathlib
import Definitions.hex_06.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsLevelProjLevelProj
import Definitions.hex_c7.hex_70.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOpenNormalisedSubgroupSubset
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_c7.hex_22.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsSmallStable
import Theorems.hex_69.hex_8d.Thm_GlobalTheory_LBC_Model_exists_small
import Theorems.hex_cd.hex_da.Thm_GlobalTheory_LBC_HasLevelTrace_unique
import Theorems.hex_39.hex_87.Thm_GlobalTheory_LBC_IsLevelProj_unique
import Theorems.hex_52.hex_17.Thm_GlobalTheory_LocGL_IsCosocle_unique
import Theorems.hex_1d.hex_75.Thm_GlobalTheory_LocGL_IsLSeg_unique
import Theorems.hex_0c.hex_4f.Thm_GlobalTheory_LocGL_IsSocle_unique
import Theorems.hex_ac.hex_e8.Thm_GlobalTheory_LocGL_IsZSeg_unique
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_4e.hex_57.Thm_GlobalTheory_WeilM_IsTilde_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL
open scoped Topology
open GlobalTheory GlobalTheory.LBC GlobalTheory.LBC.Model
variable {k k' : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field k'] [ValuativeRel k'] [TopologicalSpace k'] [IsNonarchimedeanLocalField k'] [Algebra k k']
  {n : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
namespace GlobalTheory.LBC.Model
theorem _root_.solution {π : Representation ℂ (GL (Fin n) k) V} (hπ : IsSmooth π) {γ : GL (Fin n) k} {c c' : ℂ}
    (h : CharVal π γ c) (h' : CharVal π γ c') : c = c' := by
  obtain ⟨U, hU, H⟩ := h
  obtain ⟨U', hU', H'⟩ := h'
  obtain ⟨K, a1, a2, a4⟩ := exists_small n _ (Filter.inter_mem hU hU')
  exact (H K a1 a2 (a4.trans Set.inter_subset_left)).unique (isCompl_fixed_twKer hπ a2).disjoint
    (H' K a1 a2 (a4.trans Set.inter_subset_right))
end GlobalTheory.LBC.Model

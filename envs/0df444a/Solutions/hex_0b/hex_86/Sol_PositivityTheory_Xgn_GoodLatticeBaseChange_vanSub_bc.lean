-- Prove2me | solution 1 for PositivityTheory.Xgn.GoodLatticeBaseChange.vanSub_bc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:03:09.842555+00:00
-- url     : https://prove2.me/submissions/7556ca65-92bb-45d4-a9a4-3a4a4fe40706

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_bd.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemSpanOverOfMem
import Definitions.hex_53.hex_67.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XDotdualBc
import Definitions.hex_a4.hex_c3.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XSummandBc
import Definitions.hex_38.hex_d8.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XSummandOfQuot
import Definitions.hex_13.hex_dd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XGraphRestrictBc
import Definitions.hex_b0.hex_4c.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_FirstLatticeBaseChange
import Theorems.hex_ae.hex_40.Thm_PositivityTheory_Xgn_GoodLatticeBaseChange_mem_vanSub
import Theorems.hex_76.hex_2b.Thm_PositivityTheory_Xgn_GoodLatticeBaseChange_bc_apply
import Theorems.hex_ba.hex_2f.Thm_PositivityTheory_Xgn_GoodLatticeBaseChange_eq_sum
import Theorems.hex_2a.hex_22.Thm_PositivityTheory_Xgn_A_graph_restrict_bc_smul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.GoodLatticeBaseChange
open PositivityTheory.Xgn.A_graph_restrict_bc PositivityTheory.Xgn.A_summand_of_quot
variable {o Ω C : Type} [CommRing o] [Field Ω] [Field C] [Algebra o Ω] [Algebra o C] [Algebra Ω C]
  (R : Subalgebra o Ω) (RC : Subalgebra o C)
variable {F : Type} [Zero F] [Fintype F] {n : ℕ}
namespace PositivityTheory.Xgn.GoodLatticeBaseChange
theorem _root_.solution (i : ℕ) :
    vanSub C F n i = Submodule.span C (bcMap Ω C _ '' vanSub Ω F n i) := by
  classical
  apply le_antisymm
  · intro g hg
    have h := eq_sum g (1 : Ω)
    rw [map_one, one_smul] at h
    rw [h]
    refine Submodule.sum_mem _ fun x _ => ?_
    by_cases hx : g x = 0
    · rw [hx, zero_smul]; exact Submodule.zero_mem _
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ?_, rfl⟩)
      refine (mem_vanSub _ _).2 fun y hy => ?_
      have : y ≠ x := fun h => hx ((mem_vanSub _ _).1 hg x (h ▸ hy))
      simp [Pi.single_eq_of_ne this]
  · rw [Submodule.span_le]
    rintro _ ⟨g, hg, rfl⟩
    refine (mem_vanSub _ _).2 fun y hy => ?_
    rw [bc_apply, (mem_vanSub _ _).1 hg y hy, map_zero]
end PositivityTheory.Xgn.GoodLatticeBaseChange

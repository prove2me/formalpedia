-- Prove2me | solution 1 for PositivityTheory.Xgn.GoodLatticeBaseChange.first_lattice_base_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:00:13.564291+00:00
-- url     : https://prove2.me/submissions/f31a17bb-1846-48e7-8812-f58c576ceebe

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_bd.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemSpanOverOfMem
import Definitions.hex_53.hex_67.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XDotdualBc
import Definitions.hex_a4.hex_c3.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XSummandBc
import Definitions.hex_38.hex_d8.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XSummandOfQuot
import Definitions.hex_13.hex_dd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XGraphRestrictBc
import Definitions.hex_b0.hex_4c.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_FirstLatticeBaseChange
import Theorems.hex_46.hex_be.Thm_PositivityTheory_Xgn_GoodLatticeBaseChange_mem_stdLat
import Theorems.hex_ba.hex_2f.Thm_PositivityTheory_Xgn_GoodLatticeBaseChange_eq_sum
import Theorems.hex_12.hex_d7.Thm_PositivityTheory_Xgn_A_graph_restrict_bc_map_mem
import Theorems.hex_91.hex_88.Thm_PositivityTheory_Xgn_A_graph_restrict_bc_mem_span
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
variable {Sg : Type} {r s : Sg → ℕ} (D : LieLatticeData Ω F n Sg r s) (p : ℕ)
omit [Zero F]
namespace PositivityTheory.Xgn.GoodLatticeBaseChange
theorem _root_.solution (hR : ∀ a ∈ R, algebraMap Ω C a ∈ RC) :
    (D.bc RC).l1 RC p = spanOver RC (bcMap Ω C _ '' D.l1 R p) := by
  classical
  apply le_antisymm
  · refine sup_le ?_ ?_
    · intro x hx
      refine map_mem LinearMap.id ?_ hx
      rintro _ ⟨v, hv, rfl⟩
      exact mem_span ⟨v, AddSubgroup.mem_sup_left hv, rfl⟩
    · rintro _ ⟨g, hg, rfl⟩
      have h := eq_sum g (p : Ω)
      rw [map_natCast] at h
      show (p : C) • g ∈ _
      rw [h]
      refine AddSubgroup.sum_mem _ fun x _ => smul_mem ((mem_stdLat RC g).1 hg x)
        (mem_span ⟨_, AddSubgroup.mem_sup_right ⟨Pi.single x 1, ?_, rfl⟩, rfl⟩)
      refine (mem_stdLat R _).2 fun y => ?_
      rw [Pi.single_apply]
      split_ifs
      · exact R.one_mem
      · exact R.zero_mem
  · refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨a, ha, _, ⟨v, hv, rfl⟩, rfl⟩
    obtain ⟨y, hy, _, ⟨z, hz, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.1 hv
    rw [map_add, smul_add]
    refine AddSubgroup.add_mem_sup (smul_mem ha (mem_span ⟨y, hy, rfl⟩))
      ⟨a • bcMap Ω C _ z, (mem_stdLat RC _).2 fun x => ?_, ?_⟩
    · exact RC.mul_mem ha (hR _ ((mem_stdLat R z).1 hz x))
    · funext x
      show (p : C) * (a * algebraMap Ω C (z x)) = a * algebraMap Ω C ((p : Ω) * z x)
      rw [map_mul, map_natCast]; ring
end PositivityTheory.Xgn.GoodLatticeBaseChange

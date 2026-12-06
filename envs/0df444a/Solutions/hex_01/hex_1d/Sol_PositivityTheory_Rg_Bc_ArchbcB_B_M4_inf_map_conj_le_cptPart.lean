-- Prove2me | solution 1 for PositivityTheory.Rg.Bc.ArchbcB.B.M4.inf_map_conj_le_cptPart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:55:25.231019+00:00
-- url     : https://prove2.me/submissions/8dd1b985-9a7a-4359-987b-42d5d2326487

import Mathlib
import Definitions.hex_f9.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SimpleTwistedTraceFormulaStable
import Definitions.hex_94.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralEqSumSmallerLevelStatement
import Definitions.hex_23.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_RelIndexNeZeroOfCompactOpen
import Theorems.hex_eb.hex_0c.Thm_PositivityTheory_Rg_Bc_ArchbcB_B_M4_coe_map_conj
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_df.hex_fc.Thm_GlobalTheory_Doubling_IsRightSmooth_continuous
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_18.hex_76.Thm_P2M_GlobalTheory_UnitaryHeckeBaseChange_Comparison__conj_19ccfbdd0c08


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BCT
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Bc PositivityTheory.Rg.Bc.ArchbcB PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.Bc.ArchbcB.B.M4
variable {G : Type} [Group G]
namespace PositivityTheory.Rg.Bc.ArchbcB.B.M4
theorem _root_.solution [TopologicalSpace G] [IsTopologicalGroup G] (T K : Subgroup G)
    (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G)) (x : G) :
    T ⊓ K.map (MulAut.conj x).toMonoidHom ≤ cptPart T := by
  intro t ht
  have ht' := Subgroup.mem_inf.1 ht
  unfold cptPart
  apply Subgroup.subset_closure
  refine ⟨ht'.1, ?_⟩
  have hC : IsCompact ((K.map (MulAut.conj x).toMonoidHom : Subgroup G) : Set G) := by
    rw [coe_map_conj]; exact hKc.image (Homeomorph.continuous _)
  have hCo : IsOpen ((K.map (MulAut.conj x).toMonoidHom : Subgroup G) : Set G) := by
    rw [coe_map_conj]; exact (Homeomorph.isOpenMap _) _ hKo
  have hCcl := Subgroup.isClosed_of_isOpen _ hCo
  refine hC.of_isClosed_subset isClosed_closure (closure_minimal ?_ hCcl)
  intro y hy
  exact (Subgroup.zpowers_le.2 ht'.2) hy
end PositivityTheory.Rg.Bc.ArchbcB.B.M4

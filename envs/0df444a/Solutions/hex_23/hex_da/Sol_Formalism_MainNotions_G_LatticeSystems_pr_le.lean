-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.pr_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:54:30.823844+00:00
-- url     : https://prove2.me/submissions/b080b834-ad51-4d76-8a4f-d74e0462fa80

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_23.hex_a9.Thm_Formalism_MainNotions_G_LatticeSystems_pr_list
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0
variable {p : ℕ}
variable (G : GAtP p) (y : Fin G.P.nV → Module.End G.O G.Fn) (hy : ∀ v F, y v F = G.yv v F)
include hy
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution {V : ℕ} (e : Fin V ↪ Fin G.P.nV)
    (hcomm : ∀ (u v : Fin G.P.nV) (F : G.Fn), G.yv u (G.yv v F) = G.yv v (G.yv u F))
    (m : ℕ) (Sv : Fin G.P.nV → ℕ) (π : G.O) (c : ℕ) (hπ : π ^ c = (p : G.O)) (M : Submodule G.O G.Fn) :
    prodIdealMap π (fun i => y (e i)) m (fun i => c * Sv (e i)) M ≤
      prodIdeal G (Finset.univ.map e) m Sv M := by
  classical
  unfold prodIdealMap
  refine iSup_le fun ε => ?_
  rintro _ ⟨x, hx, rfl⟩
  unfold monoOp
  rw [pr_list G y hy e m Sv π c hπ ε]
  apply Submodule.subset_span
  simp only [Set.mem_iUnion]
  refine ⟨(Finset.univ.filter fun i => ε i = true).map e, ?_, x, hx, ?_⟩
  · rw [Finset.mem_powerset]
    exact Finset.map_subset_map.2 (Finset.filter_subset _ _)
  · unfold monoN
    have hB : Finset.univ.map e \ (Finset.univ.filter fun i => ε i = true).map e =
        (Finset.univ.filter fun i => ε i = false).map e := by
      ext v
      simp only [Finset.mem_sdiff, Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨⟨i, rfl⟩, h2⟩
        refine ⟨i, ?_, rfl⟩
        cases hε : ε i with
        | true => exact absurd ⟨i, hε, rfl⟩ h2
        | false => rfl
      · rintro ⟨i, hi, rfl⟩
        refine ⟨⟨i, rfl⟩, ?_⟩
        rintro ⟨j, hj, hji⟩
        rw [e.injective hji, hi] at hj
        exact absurd hj (by simp)
    have hsum : ∑ v ∈ Finset.univ.map e \ (Finset.univ.filter fun i => ε i = true).map e, Sv v =
        (((List.finRange V).filter fun i => !ε i).map fun i => Sv (e i)).sum := by
      rw [hB, Finset.sum_map, ← List.sum_toFinset _ ((List.nodup_finRange V).filter _)]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext i
      simp
    rw [hsum]
    congr 1
    have : LeftCommutative (fun (v : Fin G.P.nV) (f : G.Fn → G.Fn) => (G.yv v)^[m] ∘ f) :=
      ⟨fun u v f => by
        funext z
        have hc : Function.Commute (G.yv u) (G.yv v) := fun F => hcomm u v F
        exact (hc.iterate_iterate m m) (f z)⟩
    have hperm : (((Finset.univ.filter fun i => ε i = true).map e).sort (· ≤ ·)).Perm
        (((List.finRange V).filter fun i => ε i).map e) := by
      rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)
        (((List.nodup_finRange V).filter _).map e.injective)]
      intro a
      simp
    exact congrFun (hperm.foldr_eq id) x
end Formalism.MainNotions.G.LatticeSystems

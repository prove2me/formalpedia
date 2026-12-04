-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.free_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:30:59.335007+00:00
-- url     : https://prove2.me/submissions/aee1ea80-5a1e-4903-a7c0-b883e8c53446

import Definitions.hex_bd.hex_40.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_ComparisonZeroWeightBase
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_22.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_AlgebraMapUnitZpow
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_4e.hex_6e.Thm_Formalism_L2_G_Cmp_yK_apply
import Theorems.hex_5f.hex_ee.Thm_Formalism_MainNotions_G_CmpJ_val_quot_nonneg
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.L2.G.Cmp.yK_apply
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
open Formalism.MainNotions.G Formalism.BasicNotions NumberField
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ
open Formalism.L2.G.Cmp IsDiscreteValuationRing
variable {LL V : Type} [Field LL] [AddCommGroup V] [Module LL V]
namespace Formalism.MainNotions.G.CmpJ
theorem _root_.solution (A : Subring LL) (val : AddValuation LL (WithTop ℤ)) (hval : ∀ a, a ∈ A ↔ 0 ≤ val a)
    (S0 : Finset V) (hspan : Submodule.span LL (S0 : Set V) = ⊤) :
    ∃ (ι : Type) (b : Module.Basis ι LL V), Submodule.span A (S0 : Set V) = Submodule.span A (Set.range b) := by
  classical
  have hex : ∃ n, ∃ S : Finset V, S.card = n ∧ Submodule.span A (S : Set V) = Submodule.span A (S0 : Set V) :=
    ⟨S0.card, S0, rfl, rfl⟩
  obtain ⟨S, hcard, hS⟩ := Nat.find_spec hex
  have hmin := fun k (hk : k < Nat.find hex) => Nat.find_min hex hk
  have hli : LinearIndependent LL (fun x : S => (x : V)) := by
    by_contra hnot
    obtain ⟨g, hg, i1, hi1⟩ := Fintype.not_linearIndependent_iff.1 hnot
    have hne : (Finset.univ.filter fun i : S => g i ≠ 0).Nonempty := ⟨i1, by simp [hi1]⟩
    obtain ⟨i0, hi0, hmin0⟩ := Finset.exists_min_image _ (fun i => val (g i)) hne
    have h0 : g i0 ≠ 0 := (Finset.mem_filter.1 hi0).2
    have hc : ∀ i, -((g i0)⁻¹ * g i) ∈ A := by
      intro i
      apply A.neg_mem
      by_cases hgi : g i = 0
      · rw [hgi, mul_zero]; exact A.zero_mem
      · exact (hval _).2 (val_quot_nonneg val h0 (hmin0 i (by simp [hgi])))
    have hsum : g i0 • (i0 : V) + ∑ i ∈ Finset.univ.erase i0, g i • (i : V) = 0 := by
      rw [Finset.add_sum_erase _ (fun i : S => g i • (i : V)) (Finset.mem_univ i0)]
      exact hg
    have hx : (i0 : V) = ∑ i ∈ Finset.univ.erase i0, (-((g i0)⁻¹ * g i)) • (i : V) := by
      have h1 : g i0 • (i0 : V) = -∑ i ∈ Finset.univ.erase i0, g i • (i : V) := eq_neg_of_add_eq_zero_left hsum
      have h2 : (i0 : V) = (g i0)⁻¹ • (g i0 • (i0 : V)) := by rw [smul_smul, inv_mul_cancel₀ h0, one_smul]
      rw [h2, h1, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, neg_smul]
    have hmem' : ∑ i ∈ Finset.univ.erase i0, (-((g i0)⁻¹ * g i)) • (i : V) ∈
        Submodule.span A ((S.erase (i0 : V) : Finset V) : Set V) := by
      refine Submodule.sum_mem _ fun i hi => ?_
      refine Submodule.smul_mem (Submodule.span A ((S.erase (i0 : V) : Finset V) : Set V)) ⟨_, hc i⟩
        (Submodule.subset_span ?_)
      rw [Finset.mem_coe, Finset.mem_erase]
      exact ⟨fun h => (Finset.mem_erase.1 hi).1 (Subtype.ext h), i.2⟩
    have hmem : (i0 : V) ∈ Submodule.span A ((S.erase (i0 : V) : Finset V) : Set V) := by
      rwa [← hx] at hmem'
    have heq : Submodule.span A ((S.erase (i0 : V) : Finset V) : Set V) = Submodule.span A (S : Set V) := by
      apply le_antisymm
      · exact Submodule.span_mono (by exact_mod_cast Finset.erase_subset _ _)
      · rw [Submodule.span_le]
        intro x hx'
        by_cases hxi : x = (i0 : V)
        · rw [hxi]; exact hmem
        · exact Submodule.subset_span (by rw [Finset.mem_coe, Finset.mem_erase]; exact ⟨hxi, hx'⟩)
    have hlt : (S.erase (i0 : V)).card < Nat.find hex := by
      rw [← hcard]
      exact Finset.card_erase_lt_of_mem i0.2
    exact hmin _ hlt ⟨S.erase (i0 : V), rfl, heq.trans hS⟩
  have hle : ∀ x ∈ Submodule.span A (S : Set V), x ∈ Submodule.span LL (S : Set V) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem z hz => exact Submodule.subset_span hz
    | zero => exact Submodule.zero_mem _
    | add y z _ _ h1 h2 => exact Submodule.add_mem _ h1 h2
    | smul a y _ h1 => exact Submodule.smul_mem _ (a : LL) h1
  have htop : ⊤ ≤ Submodule.span LL (Set.range fun x : S => (x : V)) := by
    rw [Subtype.range_coe_subtype, ← hspan, Submodule.span_le]
    intro x hx
    exact hle x (by rw [hS]; exact Submodule.subset_span hx)
  refine ⟨S, Module.Basis.mk hli htop, ?_⟩
  rw [Module.Basis.coe_mk, Subtype.range_coe_subtype, ← hS]
  rfl
end Formalism.MainNotions.G.CmpJ

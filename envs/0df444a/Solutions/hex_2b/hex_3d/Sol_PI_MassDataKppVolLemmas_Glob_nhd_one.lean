-- Prove2me | solution 1 for PI.MassDataKppVolLemmas.Glob_nhd_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:56:39.754298+00:00
-- url     : https://prove2.me/submissions/3667f930-16b4-43fb-b29e-533aec937d98

import Mathlib
import Definitions.hex_9b.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_MassDataKppVolOf
import Definitions.hex_08.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_Bridge
import Definitions.hex_a7.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocBEOfNatCast
import Definitions.hex_bb.hex_80.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InvariantTopologyComparison_LatticeOfEntriesIntegral
import Definitions.hex_ce.hex_05.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InvariantTopologyComparison_CoordFin
import Definitions.hex_c7.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_GlobMeasureEqRelIndexMul
import Theorems.hex_ea.hex_8f.Thm_PI_MassDataKppVolLemmas_Glob_topRing
import Theorems.hex_d0.hex_0b.Thm_PI_MassDataKppVolLemmas_Glob_topGroup
import Theorems.hex_5f.hex_b8.Thm_PI_MassDataKppVolLemmas_Glob_nhd_zero
import Theorems.hex_58.hex_f8.Thm_PI_MassDataKppVolLemmas_Glob_m_one
import Theorems.hex_2d.hex_85.Thm_PI_MassDataKppVolLemmas_Glob_continuous_m
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_df.hex_42.Thm_PI_InvTopW_entries_integral_of_lattice
import Theorems.hex_51.hex_74.Thm_PI_MassDataKppVolLemmas_Bridge_mat
import Theorems.hex_3c.hex_36.Thm_PI_MassDataKppVolLemmas_Bridge_tf_surjective
import Theorems.hex_1b.hex_79.Thm_PI_MassDataKppVolLemmas_LocB_fmat_mul
import Theorems.hex_36.hex_93.Thm_PI_MassDataKppVolLemmas_LocB_fmat_one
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
open PI PI.MassDataKppVolLemmas
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Topology Filter
open scoped ENNReal TensorProduct Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.MainNotions.S (AutInst)
variable (I : AutInst)
namespace PI.MassDataKppVolLemmas
theorem _root_.solution (hb : AdBridgeIso I) (g : ℕ) (hg : 1 ≤ g) :
    tf I hb '' I.Kg g ∈ 𝓝 (1 : HA (Af I.F) I.cm.sig I.J) := by
  have : FiniteDimensional I.F I.E := Module.Finite.of_restrictScalars_finite ℚ _ _
  have := Glob_topRing (F := I.F) (E := I.E)
  have := Glob_topGroup (F := I.F) (E := I.E) I.cm.sig I.J
  obtain ⟨N, hN, hE⟩ := PI.InvTopW.entries_integral_of_lattice I g hg
  have hm := Glob_continuous_m I
  have hev : ∀ i j, ∀ᶠ h in 𝓝 (1 : HA (Af I.F) I.cm.sig I.J),
      PI.InvTopW.InNInt I N ((swapE I).symm ((Glob_m I h - 1) i j)) ∧
        PI.InvTopW.InNInt I N ((swapE I).symm ((Glob_m I h⁻¹ - 1) i j)) := by
    intro i j
    refine Filter.Eventually.and ?_ ?_
    · have hc : Continuous fun h => (Glob_m I h - 1) i j :=
        (hm.sub continuous_const).matrix_elem i j
      have h0 : (Glob_m I 1 - 1) i j = 0 := by rw [Glob_m_one, sub_self]; rfl
      have ht := hc.tendsto 1
      rw [h0] at ht
      exact ht.eventually (Glob_nhd_zero I N hN)
    · have hc : Continuous fun h => (Glob_m I h⁻¹ - 1) i j :=
        ((hm.comp continuous_inv).sub continuous_const).matrix_elem i j
      have h0 : (Glob_m I (1 : HA (Af I.F) I.cm.sig I.J)⁻¹ - 1) i j = 0 := by
        rw [inv_one, Glob_m_one, sub_self]; rfl
      have ht := hc.tendsto 1
      rw [h0] at ht
      exact ht.eventually (Glob_nhd_zero I N hN)
  have hall : ∀ᶠ h in 𝓝 (1 : HA (Af I.F) I.cm.sig I.J), ∀ i j,
      PI.InvTopW.InNInt I N ((swapE I).symm ((Glob_m I h - 1) i j)) ∧
        PI.InvTopW.InNInt I N ((swapE I).symm ((Glob_m I h⁻¹ - 1) i j)) := by
    simp only [Filter.eventually_all]
    exact hev
  filter_upwards [hall] with h hh
  obtain ⟨x, rfl⟩ := Bridge_tf_surjective I hb h
  refine ⟨x, ?_, rfl⟩
  have hmx : ∀ y : I.Gf, I.fmat y = (Glob_m I (tf I hb y)).map (swapE I).symm := by
    intro y
    have := Bridge_mat I hb y
    rw [Glob_m, this]
    ext i j
    simp
  have hent : ∀ y : I.Gf, ∀ i j, (I.fmat y - 1) i j = (swapE I).symm ((Glob_m I (tf I hb y) - 1) i j) := by
    intro y i j
    rw [hmx y, Matrix.sub_apply, Matrix.sub_apply, Matrix.map_apply, map_sub, Matrix.one_apply,
      Matrix.one_apply]
    split_ifs <;> simp
  have hinv : tf I hb x⁻¹ = (tf I hb x)⁻¹ := map_inv (tfHom I hb) x
  have hMM : I.fmat x * I.fmat x⁻¹ = 1 := by
    rw [← LocB_fmat_mul I, mul_inv_cancel, LocB_fmat_one I]
  have hK := hE (I.fmat x) (I.fmat x⁻¹) hMM
    (fun i j => by rw [hent x i j]; exact (hh i j).1)
    (fun i j => by rw [hent x⁻¹ i j, hinv]; exact (hh i j).2)
  exact ⟨hK.1, hK.2⟩
end PI.MassDataKppVolLemmas

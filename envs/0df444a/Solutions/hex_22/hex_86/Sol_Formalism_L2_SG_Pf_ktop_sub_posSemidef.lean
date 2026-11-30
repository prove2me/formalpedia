-- Prove2me | solution 1 for Formalism.L2.SG.Pf.ktop_sub_posSemidef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:36:43.897322+00:00
-- url     : https://prove2.me/submissions/baf7d844-1032-4500-82cd-3a38456c6219

import Definitions.hex_e2.hex_94.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_SupportG
import Definitions.hex_17.hex_af.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportLoc
import Definitions.hex_59.hex_0f.Def_Formalism_LocalToGlobal_UnitaryNorms_CharRat
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_53.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportProposition
import Theorems.hex_6d.hex_cf.Thm_Formalism_L2_SG_Pf_posSemidef_of_hasSum
import Theorems.hex_e0.hex_69.Thm_Formalism_L2_SG_Pf_autG_eq_ofReal
import Theorems.hex_c5.hex_08.Thm_Formalism_L2_SG_Pf_autR_nonneg
import Theorems.hex_de.hex_17.Thm_Formalism_L2_SG_Pf_ktopG_hasSum
import Theorems.hex_3d.hex_c2.Thm_Formalism_L2_SG_Pf_unramOff_mono
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_30.hex_e5.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sub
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel Formalism.L2.SG.SupportG
open scoped BigOperators ComplexOrder
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7}
namespace Formalism.L2.SG.Pf
theorem _root_.solution {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep} {δ : ∀ p, (D.s.atP p).Fp}
    {T T' : ℕ} {ι : Type*} [Fintype ι] (w : ι → Point D.host.E (D.R.rS + 1)) (θ0 : ∀ p, Option ((M p).Cls D.R.rS))
    (Sx : ι → Finset (PlF D)) (hU : ∀ x, UnramOff M δ T T' θ0 (Sx x) (w x)) (hB : ∀ x p, BBsq M δ T T' p (w x))
    (Θs : Finset (Option D.host.E × (∀ p, Option ((M p).Cls D.R.rS))))
    (hΘ : ∀ j ∈ Θs, (∃ x, j.1 = kind (w x)) ∧ Restricted θ0 j.2) :
    (Matrix.of fun x y => KtopG M δ T T' (w x) (w y) - ∑ j ∈ Θs, (((autR M j.2)⁻¹ : ℝ) : ℂ) *
      BBG M δ T T' (w x) j.1 j.2 * star (BBG M δ T T' (w y) j.1 j.2)).PosSemidef := by
  apply posSemidef_of_hasSum (J := Option D.host.E × {θ : ∀ p, Option ((M p).Cls D.R.rS) // Restricted θ0 θ})
    (fun j x => BBG M δ T T' (w x) j.1 j.2.1)
    (fun j => if (j.1, j.2.1) ∈ Θs then 0 else (autR M j.2.1)⁻¹)
    (fun j => by
      split_ifs
      · exact le_refl 0
      · exact inv_nonneg.mpr (autR_nonneg _))
  intro x y
  simp only [Matrix.of_apply]
  have hA : HasSum (fun j : Option D.host.E × {θ : ∀ p, Option ((M p).Cls D.R.rS) // Restricted θ0 θ} =>
      (((autR M j.2.1)⁻¹ : ℝ) : ℂ) * BBG M δ T T' (w x) j.1 j.2.1 * star (BBG M δ T T' (w y) j.1 j.2.1))
      (KtopG M δ T T' (w x) (w y)) := by
    by_cases hk : kind (w x) = kind (w y)
    · have h1 := ktopG_hasSum hk (unramOff_mono (hU x) Finset.subset_union_left)
        (unramOff_mono (hU y) Finset.subset_union_right) (fun p _ => hB x p) (fun p _ => hB y p)
      let g : {θ : ∀ p, Option ((M p).Cls D.R.rS) // Restricted θ0 θ} → Option D.host.E × {θ : ∀ p, Option ((M p).Cls D.R.rS) // Restricted θ0 θ} := fun θ => (kind (w x), θ)
      have hg : Function.Injective g := fun a b h => (Prod.ext_iff.mp h).2
      rw [← hg.hasSum_iff]
      · convert h1 using 1
        funext θ
        simp only [Function.comp_apply, g, autG_eq_ofReal, Complex.ofReal_inv, starRingEnd_apply]
        rw [div_eq_inv_mul]
        ring
      · intro j hj
        have hne : kind (w x) ≠ j.1 := fun h => hj ⟨j.2, Prod.ext h rfl⟩
        simp [BBG, hne]
    · have hK0 : KtopG M δ T T' (w x) (w y) = 0 := by
        unfold KtopG
        rw [if_neg hk]
      rw [hK0]
      convert hasSum_zero using 1
      funext j
      by_cases h1 : kind (w x) = j.1
      · have h2 : kind (w y) ≠ j.1 := fun h => hk (h1.trans h.symm)
        simp [BBG, h2]
      · simp [BBG, h1]
  let e : Θs → Option D.host.E × {θ : ∀ p, Option ((M p).Cls D.R.rS) // Restricted θ0 θ} := fun i => (i.1.1, ⟨i.1.2, (hΘ i.1 i.2).2⟩)
  have he : Function.Injective e := fun a b h =>
    Subtype.ext (Prod.ext (congrArg (fun z : Option D.host.E × {θ : ∀ p, Option ((M p).Cls D.R.rS) // Restricted θ0 θ} => z.1) h) (congrArg (fun z : Option D.host.E × {θ : ∀ p, Option ((M p).Cls D.R.rS) // Restricted θ0 θ} => z.2.1) h))
  have hB' : HasSum (fun j : Option D.host.E × {θ : ∀ p, Option ((M p).Cls D.R.rS) // Restricted θ0 θ} => if (j.1, j.2.1) ∈ Θs then
      (((autR M j.2.1)⁻¹ : ℝ) : ℂ) * BBG M δ T T' (w x) j.1 j.2.1 * star (BBG M δ T T' (w y) j.1 j.2.1) else 0)
      (∑ i ∈ Θs, (((autR M i.2)⁻¹ : ℝ) : ℂ) * BBG M δ T T' (w x) i.1 i.2 * star (BBG M δ T T' (w y) i.1 i.2)) := by
    rw [← he.hasSum_iff]
    · convert hasSum_fintype _ using 1
      rw [← Finset.sum_coe_sort Θs]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [Function.comp_apply, e, Prod.mk.eta, if_pos i.2]
    · intro j hj
      rw [if_neg]
      intro hmem
      exact hj ⟨⟨(j.1, j.2.1), hmem⟩, rfl⟩
  convert hA.sub hB' using 1
  all_goals first
    | rfl
    | (funext j
       split_ifs <;> simp)
end Formalism.L2.SG.Pf

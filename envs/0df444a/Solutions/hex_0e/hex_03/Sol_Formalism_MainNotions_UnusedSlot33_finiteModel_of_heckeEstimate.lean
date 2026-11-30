-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot33.finiteModel_of_heckeEstimate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:02:04.634533+00:00
-- url     : https://prove2.me/submissions/8765cdd1-a705-4fcf-b396-28a0944a82b7

import Mathlib
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_bc.hex_4c.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_ExistsOpenNormalOrderOf
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_30.hex_02.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_UnitaryKronecker
import Definitions.hex_ca.hex_a9.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LemmaOneSevenOfFiniteOrder
import Theorems.hex_3e.hex_d2.Thm_Formalism_MainNotions_UnusedSlot33_tens_topRing
import Theorems.hex_8c.hex_f6.Thm_Formalism_MainNotions_UnusedSlot33_tens_td
import Theorems.hex_96.hex_b6.Thm_Formalism_MainNotions_UnusedSlot33_inclE_injective
import Theorems.hex_fc.hex_66.Thm_Formalism_MainNotions_UnusedSlot33_bc_injective
import Theorems.hex_d4.hex_4c.Thm_Formalism_MainNotions_UnusedSlot33_bc_comp
import Theorems.hex_77.hex_d9.Thm_Formalism_MainNotions_UnusedSlot33_prV_inclE
import Theorems.hex_f4.hex_3d.Thm_Formalism_MainNotions_UnusedSlot33_step_pro
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_c5.hex_1b.Thm_Formalism_FrobeniusOrbits_hostStab
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_94.hex_7f.Thm_Formalism_HC_Frame_TwoGroup_orderOf_eq
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_98.hex_3a.Thm_Formalism_HC_HostAx_hostStab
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
open NumberField IsDedekindDomain TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot33
open Formalism.BasicNotions
set_option maxHeartbeats 1000000
namespace Formalism.MainNotions.UnusedSlot33
theorem _root_.solution (D : D7) (hF : DefiniteUnitaryFiniteOrder D) : division_rows_rational_lattice D := by
  intro σ hσ J hJ hD g hg hlt v hv U hU hUc _hUo Uw hUw hUUw y hy
  rw [Subgroup.eq_bot_iff_forall]
  intro x hx
  obtain ⟨hx1, hx2⟩ := Subgroup.mem_inf.mp hx
  obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hx1
  have hfin : IsOfFinOrder γ := hF σ hσ J hJ hD U hU hUc y hy γ hγ hx2
  obtain ⟨u, hu, hux⟩ := Subgroup.mem_map.mp hx2
  have hcomp : bc (prV v) (bc (inclE (F := D.host.F) (E := D.host.E)
      (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) γ) =
      bc (inclE (F := D.host.F) (E := D.host.E) (v.adicCompletion D.host.F)) γ := by
    rw [bc_comp, prV_inclE]
  have hordγ : orderOf (bc (inclE (F := D.host.F) (E := D.host.E) (v.adicCompletion D.host.F)) γ)
      = orderOf γ :=
    orderOf_injective (bc (ι := Fin D.R.k) (inclE (F := D.host.F) (E := D.host.E) (v.adicCompletion D.host.F)))
      (bc_injective _ (inclE_injective (F := D.host.F) (E := D.host.E) (v.adicCompletion D.host.F))) γ
  have hconj : bc (prV v) ((MulAut.conj y).toMonoidHom u) =
      MulAut.conj (bc (prV v) y) (bc (prV v) u) := by
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, map_mul, map_inv]
  have hord_u : orderOf (bc (prV v) u) = orderOf γ := by
    have e1 := MulEquiv.orderOf_eq (MulAut.conj (bc (prV v) y)) (bc (prV v) u)
    have e2 := congrArg (fun z => orderOf (bc (prV v) z)) hux
    have e3 := congrArg orderOf hcomp
    rw [← e1, ← hconj, e2, e3, hordγ]
  have hfin' : IsOfFinOrder (bc (prV v) u) := by
    rw [← orderOf_pos_iff, hord_u]
    exact hfin.orderOf_pos
  obtain ⟨m, hm⟩ := @step_pro D.R.k _ _
    (tensTop (F := D.host.F) (E := D.host.E) (v.adicCompletion D.host.F))
    (tens_topRing (F := D.host.F) (E := D.host.E) (K := v.adicCompletion D.host.F))
    (tens_td (F := D.host.F) (E := D.host.E) (K := v.adicCompletion D.host.F))
    g hg Uw hUw (bc (prV v) u) (hUUw u hu) hfin'
  rw [hord_u] at hm
  have hlt' : 4 * D.R.ord * D.R.k < g - 1 := by
    have h2 : 2 * D.R.f * D.R.k = 4 * D.R.ord * D.R.k := by
      have hf : D.R.f = 2 * D.R.ord := rfl
      rw [hf]
      ring
    omega
  have hΓ := Formalism.HC.HostAx.hostStab D.host.toHostAx D.R.k g hg hlt' (Subgroup.zpowers γ) (by
      intro δ hδ
      have hd : orderOf δ ∣ g ^ m := hm ▸ orderOf_dvd_of_mem_zpowers hδ
      obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hg).1 hd
      exact ⟨i, hi⟩)
  have h1 : γ = 1 := by
    have hm' : γ ∈ Subgroup.zpowers γ := Subgroup.mem_zpowers γ
    rw [hΓ] at hm'
    exact Subgroup.mem_bot.mp hm'
  rw [h1, map_one]
end Formalism.MainNotions.UnusedSlot33

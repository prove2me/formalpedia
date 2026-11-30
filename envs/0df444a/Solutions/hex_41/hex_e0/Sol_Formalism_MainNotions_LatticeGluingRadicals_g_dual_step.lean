-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.g_dual_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:43:55.174349+00:00
-- url     : https://prove2.me/submissions/e5153daa-f640-4d95-a3b8-d1e62f40ac49

import Mathlib
import Definitions.hex_42.hex_45.Def_Formalism_GelfandTransference_HadamardGelfand_Hadamard
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_4e.hex_c6.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_e3.hex_58.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualOrthSum
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_d7.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobalAssemblyOfStatements
import Definitions.hex_cd.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GluingLemmasAndTheorems
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_95.hex_82.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JExistsNatSmulMemL
import Definitions.hex_09.hex_db.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MExistsNatSmulMem
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Theorems.hex_27.hex_7c.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_simple_kill
import Theorems.hex_9e.hex_78.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_locPrincipal
import Theorems.hex_19.hex_44.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_mem_dualIn
import Theorems.hex_1a.hex_65.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_card_quot_le
import Theorems.hex_1d.hex_a5.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_hT_smul_right
import Theorems.hex_ec.hex_75.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_hT_smul_left
import Theorems.hex_cc.hex_17.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_hT_swap_int
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module IsDedekindDomain Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution (hst : g_StarInt E) {A B' : Submodule (𝓞 E) S.V}
    (hs : spanE S A = spanE S B') {P₀ : Ideal (𝓞 E)} (hP : P₀.IsMaximal)
    (e : (A ⧸ B'.comap A.subtype) ≃ₗ[𝓞 E] (𝓞 E ⧸ P₀)) [Finite (𝓞 E ⧸ P₀)] :
    g_idx (dualIn S B') (dualIn S A) ≤ Nat.card (𝓞 E ⧸ P₀) := by
  obtain ⟨a, haP, ha0, j, hjP, hj⟩ := g_locPrincipal hP
  obtain ⟨y₀, hy₀⟩ := Submodule.Quotient.mk_surjective _ (e.symm 1)
  have hey₀ : e (Submodule.Quotient.mk y₀) = 1 := by rw [hy₀, LinearEquiv.apply_symm_apply]
  have hdec : ∀ y ∈ A, ∃ c : 𝓞 E, y - c • (y₀ : S.V) ∈ B' := by
    intro y hy
    obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (e (Submodule.Quotient.mk ⟨y, hy⟩))
    refine ⟨c, ?_⟩
    have h0 : (Submodule.Quotient.mk (⟨y, hy⟩ - c • y₀) : A ⧸ B'.comap A.subtype) = 0 := by
      apply e.injective
      rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, map_sub, map_smul, hey₀, ← hc, map_zero,
        sub_eq_zero]
      show Ideal.Quotient.mk P₀ c = Ideal.Quotient.mk P₀ (c * 1)
      rw [mul_one]
    rw [Submodule.Quotient.mk_eq_zero] at h0
    exact h0
  have hint : ∀ x ∈ dualIn S B', ∀ p ∈ P₀, ∃ o : 𝓞 E, (o : E) = S.hT x (p • (y₀ : S.V)) := by
    intro x hx p hp
    exact g_hT_swap_int hst ((g_mem_dualIn.1 hx).1 _ (g_simple_kill e hp y₀.2))
  let f : ↥(dualIn S B') → 𝓞 E ⧸ P₀ := fun x => Ideal.Quotient.mk P₀ (Classical.choose (hint x x.2 a haP))
  refine g_card_quot_le _ f ?_
  intro x x' hxx
  have ho := Classical.choose_spec (hint x x.2 a haP)
  have ho' := Classical.choose_spec (hint x' x'.2 a haP)
  have hmem : Classical.choose (hint x x.2 a haP) - Classical.choose (hint x' x'.2 a haP) ∈ P₀ :=
    Ideal.Quotient.eq.1 hxx
  set o := Classical.choose (hint x x.2 a haP)
  set o' := Classical.choose (hint x' x'.2 a haP)
  have hw : (x : S.V) - x' ∈ dualIn S B' := sub_mem x.2 x'.2
  set w : S.V := (x : S.V) - x' with hwdef
  have haE : (a : E) ≠ 0 := by
    simpa using (map_ne_zero_iff (algebraMap (𝓞 E) E) (IsFractionRing.injective (𝓞 E) E)).2 ha0
  have h1 : (a : E) * S.hT w y₀ = ((o - o' : 𝓞 E) : E) := by
    rw [← g_hT_smul_right, hwdef, map_sub, LinearMap.sub_apply, ← ho, ← ho']
    simp
  obtain ⟨o2, ho2⟩ := hj _ hmem
  have h2 : (j : E) * S.hT w y₀ = (o2 : E) := by
    have : (a : E) * ((j : E) * S.hT w y₀) = (a : E) * (o2 : E) := by
      have h3 : (j : E) * ((o - o' : 𝓞 E) : E) = (a : E) * (o2 : E) := by
        exact_mod_cast congrArg (fun z : 𝓞 E => (z : E)) ho2
      rw [← h1] at h3
      linear_combination h3
    exact mul_left_cancel₀ haE this
  obtain ⟨u, p, hp, hup⟩ := hP.exists_inv hjP
  obtain ⟨o3, ho3⟩ := hint w hw p hp
  rw [g_hT_smul_right] at ho3
  have h4 : ∃ o4 : 𝓞 E, (o4 : E) = S.hT w y₀ := by
    refine ⟨u * o2 + o3, ?_⟩
    have h5 : (u : E) * (j : E) + (p : E) = 1 := by
      exact_mod_cast congrArg (fun z : 𝓞 E => (z : E)) hup
    have h6 : ((u * o2 + o3 : 𝓞 E) : E) = (u : E) * (o2 : E) + (o3 : E) := by push_cast; rfl
    rw [h6, ho3, ← h2]
    linear_combination (S.hT w y₀) * h5
  obtain ⟨o5, ho5⟩ := g_hT_swap_int hst h4
  show ((x - x' : ↥(dualIn S B')) : S.V) ∈ dualIn S A
  rw [Submodule.coe_sub, ← hwdef]
  refine g_mem_dualIn.2 ⟨?_, hs ▸ (g_mem_dualIn.1 hw).2⟩
  intro y hy
  obtain ⟨c, hc⟩ := hdec y hy
  obtain ⟨ob, hob⟩ := (g_mem_dualIn.1 hw).1 _ hc
  obtain ⟨c', hc'⟩ := hst c
  refine ⟨ob + c' * o5, ?_⟩
  have : y = (y - c • (y₀ : S.V)) + c • (y₀ : S.V) := by abel
  rw [this, map_add, LinearMap.add_apply, g_hT_smul_left, ← hob, ← ho5, ← hc']
  simp
end Formalism.MainNotions.LatticeGluingRadicals

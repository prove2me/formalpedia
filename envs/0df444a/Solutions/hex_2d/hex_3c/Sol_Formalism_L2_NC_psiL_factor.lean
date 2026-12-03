-- Prove2me | solution 1 for Formalism.L2.NC.psiL_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:04:12.660423+00:00
-- url     : https://prove2.me/submissions/c533c0b1-b32e-4a8f-b063-067006ac43a5

import Definitions.hex_e7.hex_0e.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_ChiDefs
import Definitions.hex_2c.hex_5b.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_RingSpecSidedEmbeddingFixedField
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_31.hex_e5.Thm_P2M_Formalism_L2_NC_HC_inv___db7a40f75b03
import Theorems.hex_f5.hex_82.Thm_P2M_Formalism_L2_NC_HC_mul___082d14869b16
import Theorems.hex_c9.hex_1f.Thm_P2M_Formalism_L2_NC_HC_one___541991261b81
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
attribute [local simp] P2M_Formalism_L2_NC_HC_inv___db7a40f75b03
attribute [local simp] P2M_Formalism_L2_NC_HC_mul___082d14869b16
attribute [local simp] P2M_Formalism_L2_NC_HC_one___541991261b81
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
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.NC
variable (D : D7)
namespace Formalism.L2.NC
theorem _root_.solution (a : D.nd.Loc) :
    ∃ f : D.ntw.RCG (D.ntw.twOf a) (D.nd.Q a) →* (D.nd.O a)ˣ,
      f.comp (D.ntw.art (D.ntw.twOf a) (D.nd.Q a)) = D.ntw.psiL a := by
  have hfin : Finite (D.ntw.psiL a).range := by
    have : Finite (G D.host.E D.nd.Om ⧸ (D.ntw.psiL a).ker) :=
      Subgroup.quotient_finite_of_isOpen _ (D.ntw.psiL_open a)
    exact Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange (D.ntw.psiL a)).toEquiv
  have hQ : ∀ v ∈ D.nd.Q a, v ∉ placesOver D.host.E (D.ntw.l (D.ntw.twOf a)) := by
    intro v hv
    rw [D.ntw.twOf_l]
    exact D.nd.SQ_l a v (Or.inr hv)
  have hl : ∀ x : (D.ntw.psiL a).range, ∃ n : ℕ, x ^ (D.ntw.l (D.ntw.twOf a) ^ n) = 1 := by
    rintro ⟨_, g, rfl⟩
    obtain ⟨n, hn⟩ := D.ntw.psiL_ord a g
    refine ⟨n, Subtype.ext ?_⟩
    rw [D.ntw.twOf_l]
    simpa using hn
  have hop : IsOpen ((D.ntw.psiL a).rangeRestrict.ker : Set (G D.host.E D.nd.Om)) := by
    rw [MonoidHom.ker_rangeRestrict]
    exact D.ntw.psiL_open a
  have han : AntiHom D.ntw.cc (D.ntw.psiL a).rangeRestrict := fun g g' h =>
    Subtype.ext (by simpa using D.ntw.psiL_anti a g g' h)
  have hun : ∀ v, v ∉ D.nd.Q a → ∀ A : ValuationSubring D.nd.Om, IsPlaceOver A v →
      ∀ σ ∈ Ine (F := D.host.E) A, (D.ntw.psiL a).rangeRestrict σ = 1 := by
    intro v hv A hA σ hσ
    apply Subtype.ext
    simp only [MonoidHom.coe_rangeRestrict, OneMemClass.coe_one]
    by_contra hne
    exact hv ((D.ntw.psiL_ram a v A hA).1 ⟨σ, hσ, hne⟩)
  obtain ⟨f, hf⟩ := D.ntw.art_univ (D.ntw.twOf a) (D.nd.Q a) hQ (D.ntw.psiL a).range hl _ hop han hun
  refine ⟨(D.ntw.psiL a).range.subtype.comp f, ?_⟩
  rw [MonoidHom.comp_assoc, hf]
  rfl
end Formalism.L2.NC

-- Prove2me | solution 1 for GlobalTheory.MemberTorsor.mram_ne_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T03:53:25.923199+00:00
-- url     : https://prove2.me/submissions/99133700-1c0c-47f6-94e2-7cf97bcdc6c0

import Mathlib
import Definitions.hex_96.hex_4b.Def_Formalism_LocalRingCardinality_SpanPowerMembership_FmZeroHLatEmpty
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_33.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsColumnChainNonempty
import Definitions.hex_89.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMemberFormsNonempty
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_fa.hex_e2.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_neg_one_ne_one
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
open Formalism.BasicNotions NumberField
noncomputable section
open GlobalTheory GlobalTheory.MemberTorsor
variable (R : Ranks) (ι : Type) [Fintype ι] [DecidableEq ι] (hc : ι → HCParam R)
  (T : ℕ) [hT : Fact T.Prime]
namespace GlobalTheory.MemberTorsor
theorem _root_.solution (hι : Fintype.card ι = R.f) (h2 : 2 < T) : (atT R ι hc T hι).Mram ≠ ⊥ := by
  have : Fact (2 < T) := ⟨h2⟩
  have hne : (1 : (ZMod T)ˣ) ≠ -1 := fun h => by
    have := congrArg (Units.val) h
    exact ZMod.neg_one_ne_one (n := T) (by simpa using this.symm)
  let g : (ZMod T)ˣ → ℂ := fun x => (if x = 1 then 1 else 0) - (if x = -1 then 1 else 0)
  have hg : ∑ x, g x = 0 := by simp [g, Finset.sum_sub_distrib]
  let φ : (ι → (ZMod T)ˣ) → Unit → ℂ := fun c _ => ∏ w, g (c w)
  rw [Submodule.ne_bot_iff]
  refine ⟨φ, ⟨Submodule.mem_top, ?_⟩, fun h => ?_⟩
  · refine (Submodule.mem_iInf _).mpr fun (v : ι) => ?_
    show (∑ a : (ZMod T)ˣ, diamond ι T v a) φ = 0
    funext c u
    rw [LinearMap.sum_apply, Finset.sum_apply, Finset.sum_apply]
    have h1 : ∀ a : (ZMod T)ˣ, diamond ι T v a φ c u =
        g (c v * a) * ∏ w ∈ Finset.univ.erase v, g (c w) := by
      intro a
      show ∏ w, g ((c * Pi.mulSingle (M := fun _ : ι => (ZMod T)ˣ) v a : ι → (ZMod T)ˣ) w) = _
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v)]
      congr 1
      · simp
      · refine Finset.prod_congr rfl fun w hw => ?_
        simp [Pi.mulSingle_eq_of_ne (Finset.ne_of_mem_erase hw)]
    simp only [h1]
    rw [← Finset.sum_mul, Fintype.sum_equiv (Equiv.mulLeft (c v)) (fun a => g (c v * a)) g (fun _ => rfl), hg, zero_mul]
    rfl
  · have := congrFun (congrFun h (1 : ι → (ZMod T)ˣ)) ()
    change ∏ _w : ι, g 1 = 0 at this
    simp [g, hne] at this
end GlobalTheory.MemberTorsor

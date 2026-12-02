-- Prove2me | solution 1 for Formalism.IndefR.flipTwoThree.weil_datum_unique_of_determinants
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T11:35:44.242073+00:00
-- url     : https://prove2.me/submissions/e82d0016-e182-444c-8041-04789a861e50

import Definitions.hex_c3.hex_2a.Def_Formalism_LocalToGlobal_IndefiniteReal_InjectiveDecompositionAction
import Definitions.hex_dc.hex_bc.Def_Formalism_LocalToGlobal_IndefiniteReal_WeilDatumUniqueOfDeterminants
import Theorems.hex_81.hex_a3.Thm_P2M_Formalism_IndefR_flipTwoThree_mt_one__8fe6ac8bffe6
import Theorems.hex_32.hex_07.Thm_Formalism_IndefR_flipTwoThree_scalar_step
import Theorems.hex_df.hex_c5.Thm_Formalism_IndefR_flipTwoThree_scalar_rat
import Theorems.hex_f0.hex_1b.Thm_Formalism_IndefR_flipTwoThree_scalar_cont
import Theorems.hex_cd.hex_f5.Thm_Formalism_IndefR_flipTwoThree_scalar_mul
import Theorems.hex_ce.hex_1f.Thm_Formalism_IndefR_flipTwoThree_scalar_split
import Theorems.hex_fc.hex_18.Thm_Formalism_IndefR_flipTwoThree_side_trivial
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
open MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Heis Formalism.IndefR.InjectiveDecompositionAction
  IsDedekindDomain NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism Formalism.IndefR Formalism.IndefR.flipTwoThree
variable {D : D7}
namespace Formalism.IndefR.flipTwoThree
theorem _root_.solution (hD : DeterminantInUnitaryOne) (hR : RatDetP) (hSp : SplitDetP) : ConsequenceOfAdmissibleConstants := by
  intro D ψ V W χ χ' ω ω' hS hΘ hF hCV hCW hU1 hω hω'
  choose c hc1 hc using scalar_step ψ V W χ χ' ω ω' hS hω hω'
  have cmul := scalar_mul ψ V W ω ω' hΘ c hc
  have ccont := scalar_cont ψ V W χ χ' ω ω' hΘ hω hω' c hc
  have crat : ∀ γ ∈ GQ V, ∀ γ' ∈ GQ W, c (γ, γ') = 1 := fun γ hγ γ' hγ' =>
    scalar_rat ψ V W χ χ' ω ω' hΘ hω hω' γ hγ γ' hγ' _ (hc _)
  have csplit : ∀ e, IsSplitIdem D e → ∀ g h, SuppAt e V g → SuppAt e W h → (∃ x, IsDetAt e V g x) →
      (∃ y, IsDetAt e W h y) → c (g, h) = 1 := by
    rintro e he g h hg hh ⟨x, hx⟩ ⟨y, hy⟩
    exact scalar_split ψ V W χ χ' ω ω' hF hω hω' e he g h hg hh x y hx hy _ (hc1 _) (hc _)
  have h11 : c (1, 1) = 1 := crat 1 (one_mem _) 1 (one_mem _)
  have supp1 : ∀ (U : HSp D) (e : AE D), SuppAt e U (1 : GA D U) := by
    intro U e i j; simp [mt_one']
  have det1 : ∀ (U : HSp D) (e : AE D), IsDetAt e U (1 : GA D U) 1 := by
    intro U e; simp only [IsDetAt, mt_one', Matrix.det_one, Units.val_one, mul_one]; ring
  have hV : ∀ g : GA D V, c (g, 1) = 1 := by
    refine side_trivial hD hR hSp V hCV hU1 (fun g => c (g, 1)) (fun g => hc1 _) h11 ?_ ?_ ?_ ?_
    · intro g g'
      rw [show ((g * g', (1 : GA D W)) : GA D V × GA D W) = (g, 1) * (g', 1) by simp, cmul]
    · exact ccont.comp (continuous_id.prodMk continuous_const)
    · intro γ hγ; exact crat γ hγ 1 (one_mem _)
    · intro e he g hg hx; exact csplit e he g 1 hg (supp1 W e) hx ⟨1, det1 W e⟩
  have hW : ∀ h : GA D W, c (1, h) = 1 := by
    refine side_trivial hD hR hSp W hCW hU1 (fun h => c (1, h)) (fun h => hc1 _) h11 ?_ ?_ ?_ ?_
    · intro h h'
      rw [show (((1 : GA D V), h * h') : GA D V × GA D W) = (1, h) * (1, h') by simp, cmul]
    · exact ccont.comp (continuous_const.prodMk continuous_id)
    · intro γ hγ; exact crat 1 (one_mem _) γ hγ
    · intro e he h hh hy; exact csplit e he 1 h (supp1 V e) hh ⟨1, det1 V e⟩ hy
  refine MonoidHom.ext fun p => ?_
  have hp : c p = 1 := by
    rw [show p = (p.1, 1) * (1, p.2) by ext <;> simp, cmul, hV, hW, one_mul]
  rw [hc p, hp, one_smul]
end Formalism.IndefR.flipTwoThree

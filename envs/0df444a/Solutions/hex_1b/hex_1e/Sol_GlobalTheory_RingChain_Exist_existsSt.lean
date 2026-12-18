-- Prove2me | solution 1 for GlobalTheory.RingChain.Exist.existsSt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-17T21:51:49.666251+00:00
-- url     : https://prove2.me/submissions/7610c8bc-4808-4b86-9c40-adc1b5be594c

import Mathlib
import Definitions.hex_d0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingRChain
import Definitions.hex_5a.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreimageFiniteProjective
import Definitions.hex_0e.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaSubOneSmulMemBase
import Definitions.hex_6b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveOfCompEqSmul
import Definitions.hex_76.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PerfectoidLatticeSurjectiveProjection
import Definitions.hex_22.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSMulRegularOfIsReflexive
import Definitions.hex_ee.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaSubOneMemJacobson
import Definitions.hex_3d.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LLEquivLieTwist
import Definitions.hex_13.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaSuccSubOneDvd
import Definitions.hex_fa.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusSemilinearCompatibleStatement
import Definitions.hex_1e.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TeichmullerExtensionOfScalarsStatement
import Definitions.hex_ee.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveLiftOfReductionStatement
import Definitions.hex_ad.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeNakayamaApproximationStatement
import Definitions.hex_b0.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingChainExists
import Theorems.hex_47.hex_ab.Thm_GlobalTheory_RingChain_Exist_pi_modIso
import Theorems.hex_ad.hex_3c.Thm_GlobalTheory_RingChain_Exist_modIso_of_dvd
import Theorems.hex_8c.hex_4e.Thm_GlobalTheory_RingChain_Exist_zeta_dvd_theta_xiN
import Theorems.hex_b7.hex_28.Thm_GlobalTheory_RingChain_Exist_exists_ll
import Theorems.hex_e4.hex_e6.Thm_GlobalTheory_RingChain_Exist_exists_psi
import Theorems.hex_83.hex_b7.Thm_GlobalTheory_RingChain_Exist_exists_kappa
import Theorems.hex_30.hex_56.Thm_GlobalTheory_RingChain_Exist_exists_j_rho_lat
import Theorems.hex_75.hex_05.Thm_Formalism_DivisionValues_LocalCovolumeBasis_kill
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_94.hex_70.Thm_GlobalTheory_AbLaw_SecOn_finite
import Theorems.hex_ab.hex_c9.Thm_GlobalTheory_AbLaw_SecOn_projective
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_AmpleLocal_kill
import Theorems.hex_b5.hex_71.Thm_GlobalTheory_Descent_finite
import Theorems.hex_97.hex_41.Thm_GlobalTheory_Descent_projective
import Theorems.hex_66.hex_fa.Thm_GlobalTheory_ExactSeq_finite
import Theorems.hex_a2.hex_b8.Thm_GlobalTheory_FamIntAt_exists_psi
import Theorems.hex_d1.hex_ef.Thm_GlobalTheory_IsLatticeEmb_finite
import Theorems.hex_e0.hex_59.Thm_GlobalTheory_LevelGroup_Grp_finite
import Theorems.hex_57.hex_7d.Thm_GlobalTheory_PerfdLat_CycElem_theta_xiN_facts
import Theorems.hex_fd.hex_ad.Thm_GlobalTheory_PerfdLat_LatDescent_preimage_finite_projective
import Theorems.hex_55.hex_a7.Thm_GlobalTheory_PerfdLat_LieTwist_LL_equiv_lie_twist
import Theorems.hex_87.hex_83.Thm_GlobalTheory_PerfdLat_zeta_sub_one_smul_mem_base
import Theorems.hex_46.hex_36.Thm_GlobalTheory_Published_AbMulNSt_finite
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_52.hex_77.Thm_GlobalTheory_T_projective_lift_of_reduction
import Theorems.hex_ba.hex_e3.Thm_GlobalTheory_ThetaSpecialise_exists_psi
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_12.hex_3d.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Nb_finite
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory WittVector
open scoped TensorProduct Pointwise ChangeOfRings
open GlobalTheory GlobalTheory.RingChain GlobalTheory.RingChain.Exist
open GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published GlobalTheory.PerfdLat
namespace GlobalTheory.RingChain.Exist
theorem _root_.solution : ExistsSt := by
  intro p _ D S G c A _ _ _ _ ec he h o e π γ hπp hγp hπ hγ Lie Om _ _ _ _ _ _ _ _ eL eO
  subst e
  have mπ : ModIso S.R π := modIso_of_dvd ec he hπp
  have mp : ModIso S.R (p : A) := modIso_of_dvd ec he dvd_rfl
  choose ψ ψ1 ψ2 using exists_psi D c hπ mπ mp
  choose κ κ1 κ2 using exists_kappa D c hπ mπ eL mp
  obtain ⟨j, ρ, ρ1, j1, ρ2⟩ := exists_j_rho_lat D c hπ mπ eL eO
  have fp := fun n => LatDescent.preimage_finite_projective p D A S ec he G c n (lat D c A n) fun _ => Iff.rfl
  have : Module.Projective S.R G.Lie := Module.Projective.of_equiv' eL
  refine ⟨{
      L := lat D c A
      finite := fun n => (fp n).1
      projective := fun n => (fp n).2.1
      base_le := fun n x hx => base_le_H D c n (((pi_modIso hπ mπ _).1 x).1 hx)
      succ_le := fun n => Submodule.comap_mono (H_succ_le D c n)
      kill := fun n _ x hx => ?_
      gam := fun n hn x hx => ?_
      lfree := fun n hn => ?_
      j := j, ρ := ρ, ρ_surj := ρ1, ψ := ψ, ψ_lin := fun n _ => ψ1 n, κ := κ, κ_lin := fun n _ => κ1 n },
    hπ, fun _ _ => Iff.rfl, j1, ρ2, fun n _ => ψ2 n, fun n _ => κ2 n⟩
  · obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx
    obtain ⟨v, hv⟩ := zeta_dvd_theta_xiN S n
    rw [(pi_modIso hπ mπ _).1, map_smulₛₗ, hγ 0 (Nat.zero_le _), zero_add, hv, mul_comm, mul_smul]
    exact Submodule.smul_mem _ _ (zeta_sub_one_smul_mem_base p D S G c (n + 1) _ hy)
  · obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx
    rw [Submodule.mem_comap, map_smulₛₗ, hγ n hn.le]
    exact (LieTwist.LL_equiv_lie_twist p D S G c n).1 _ hy
  · obtain ⟨Φ, hΦ, -⟩ := exists_ll D c hπ mπ n
    obtain ⟨-, lam, -, h2⟩ := LieTwist.LL_equiv_lie_twist p D S G c n
    obtain ⟨-, -, -, s, hs⟩ := CycElem.theta_xiN_facts p S n
    obtain ⟨e, he'⟩ := h2 s hs
    exact GlobalTheory.T.projective_lift_of_reduction A S.R (γ n) _ (hγ n hn.le) (modIso_of_dvd ec he (hγp n hn.le)) s _ _ _ Φ hΦ lam e he'
end GlobalTheory.RingChain.Exist

-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.projection_at_of_isotypic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:07:46.935236+00:00
-- url     : https://prove2.me/submissions/b317f9a8-c720-4432-94b8-dc62207de752

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Theorems.hex_0b.hex_44.Thm_Formalism_MainNotions_G_Joints_vBB_pow_smul
import Theorems.hex_11.hex_65.Thm_Formalism_MainNotions_G_Joints_DecSys_projQ_eq
import Theorems.hex_ce.hex_7b.Thm_Formalism_MainNotions_G_Joints_DecSys_comm_projQ
import Theorems.hex_71.hex_0b.Thm_Formalism_MainNotions_G_Joints_DecSys_comm_of_preserve
import Theorems.hex_66.hex_fb.Thm_Formalism_MainNotions_G_Joints_isoSub_map_of_comm
import Theorems.hex_13.hex_d3.Thm_Formalism_MainNotions_G_Joints_glAct_mem_Pol
import Theorems.hex_d4.hex_cd.Thm_Formalism_MainNotions_G_Joints_fockProj_unique
import Theorems.hex_15.hex_de.Thm_Formalism_MainNotions_G_Joints_decSys_of
import Theorems.hex_b5.hex_f8.Thm_Formalism_MainNotions_G_Joints_isFockProj_projQ
import Theorems.hex_e1.hex_33.Thm_Formalism_MainNotions_G_Joints_proj_exponent_le
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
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
open MvPolynomial Finset Formalism.MainNotions.G
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hC : Formalism.MainNotions.CovariantDegrees.FilteredProjectorCorollaryField D) (hV : Formalism.MainNotions.CovariantDegrees.ShaLengthVersionTwo D) (hdec : PolIsoDecompB)
    (p : ℕ) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    (hS : Formalism.MainNotions.PlaneGramData.HidaSetting p O) : Formalism.MainNotions.PlaneGramData.FockProjectorAtRing p O := by
  intro r _ ι _ LL d S th
  obtain ⟨⟨St⟩, n', hR⟩ := hS
  have : CharZero (KK O) := charZero_of_injective_algebraMap (IsFractionRing.injective O (KK O))
  obtain ⟨e, he, hs⟩ := hdec (KK O) ι LL r S
  have sys := decSys_of LL S he hs
  obtain ⟨-, C1⟩ := hC p n' O St hR r ι LL 1 (fun _ => S) monotone_const
  obtain ⟨-, hcD, -, hself, hint⟩ := C1 (fun _ => e) (fun _ => he)
  have hV2 := (hV (KK O) ι LL r S e he).1
  have hπ0 := isFockProj_projQ LL S sys hV2 (fun mu F G => hself 0 mu F G) d th
  refine ⟨⟨_, hπ0⟩, fun π hπ => ?_⟩
  have huniq := fockProj_unique d _ π _ hπ hπ0
  refine ⟨fun S' hSS => ?_, fun F hF hBB => ?_⟩
  · obtain ⟨e', he', hs'⟩ := hdec (KK O) ι LL r S'
    have sys' := decSys_of LL S' he' hs'
    obtain ⟨-, C1'⟩ := hC p n' O St hR r ι LL 1 (fun _ => S') monotone_const
    obtain ⟨-, -, -, hself', -⟩ := C1' (fun _ => e') (fun _ => he')
    have hV2' := (hV (KK O) ι LL r S' e' he').1
    have key : (∀ mu a b x, glAct (KK O) LL S' a b (e mu x) = e mu (glAct (KK O) LL S' a b x)) ∧
        (∀ mu nu x, e' nu (e mu x) = e mu (e' nu x)) := by
      rcases hSS with hsub | hdis
      · have hmono : Monotone (![S, S'] : Fin 2 → Set ι) := by
          intro i j hij
          fin_cases i <;> fin_cases j
          · exact le_refl _
          · exact hsub
          · exact absurd hij (by decide)
          · exact le_refl _
        obtain ⟨-, C2⟩ := hC p n' O St hR r ι LL 2 ![S, S'] hmono
        obtain ⟨h1, -, h3, -, -⟩ := C2 ![e, e'] (by
          intro i
          fin_cases i
          · exact he
          · exact he')
        exact ⟨fun mu a b x => (LinearMap.congr_fun (h1 0 1 (by decide) mu a b) x).symm,
          fun mu nu x => (LinearMap.congr_fun (h3 0 1 mu nu) x).symm⟩
      · have hg : ∀ mu a b x, glAct (KK O) LL S' a b (e mu x) = e mu (glAct (KK O) LL S' a b x) :=
          fun mu a b x => (LinearMap.congr_fun (hcD 0 mu S' hdis a b) x).symm
        refine ⟨hg, fun mu nu x => ?_⟩
        exact (sys'.comm_of_preserve (e mu) (fun nu' => isoSub_map_of_comm (glOps (KK O) r LL S') (e mu)
          (fun a b x => (hg mu a b x).symm) nu') nu x).symm
    refine ⟨fun a b F hF => ?_, fun th' π' hπ' F hF => ?_⟩
    · rw [huniq _ (glAct_mem_Pol d LL S' a b F hF), huniq F hF]
      exact (sys.comm_projQ _ (glAct (KK O) LL S' a b) (fun mu x => key.1 mu a b x) F).symm
    · have hπ0' := isFockProj_projQ LL S' sys' hV2' (fun mu F G => hself' 0 mu F G) d th'
      have huniq' := fockProj_unique d _ π' _ hπ' hπ0'
      rw [huniq _ (hπ'.1 F hF).1, huniq' F hF, huniq' _ (hπ.1 F hF).1, huniq F hF]
      have c1 : ∀ nu x, sys.projQ (fun mu => th ≤ mu (lastIdx r)) (e' nu x) =
          e' nu (sys.projQ (fun mu => th ≤ mu (lastIdx r)) x) :=
        fun nu x => (sys.comm_projQ _ (e' nu) (fun mu y => key.2 mu nu y) x).symm
      exact sys'.comm_projQ _ (sys.projQ fun mu => th ≤ mu (lastIdx r)) c1 F
  · rw [huniq F hF]
    obtain ⟨T, hT⟩ := sys.cover F
    rw [sys.projQ_eq _ hT]
    have hI := (hint ((T.filter fun mu => th ≤ mu (lastIdx r)).image fun mu (_ : Fin 1) => mu) d F hF).2 hBB
    have hsum : (∑ t ∈ (T.filter fun mu => th ≤ mu (lastIdx r)).image (fun mu (_ : Fin 1) => mu),
        (List.ofFn fun i : Fin 1 => e (t i)).prod) F = ∑ mu ∈ T.filter (fun mu => th ≤ mu (lastIdx r)), e mu F := by
      rw [Finset.sum_image (by intro a _ b _ h; exact congrFun h 0), LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun mu _ => by simp
    beta_reduce at hI
    rw [hsum, Fin.sum_univ_one] at hI
    unfold InBB at hI
    rw [vBB_pow_smul St] at hI
    intro q hq
    rw [hq] at hI
    have hI' : (0 : ℚ) ≤ ((N0 r * Nat.log p (2 * degIn d S + r - 1) : ℕ) : ℚ) + q := by exact_mod_cast hI
    have hI'' : (0 : ℝ) ≤ ((N0 r * Nat.log p (2 * degIn d S + r - 1) : ℕ) : ℝ) + (q : ℝ) := by exact_mod_cast hI'
    have := proj_exponent_le p r (degIn d S)
    linarith
end Formalism.MainNotions.G.Joints

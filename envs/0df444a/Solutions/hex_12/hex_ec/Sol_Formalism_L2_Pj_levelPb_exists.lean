-- Prove2me | solution 1 for Formalism.L2.Pj.levelPb_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:50:14.111427+00:00
-- url     : https://prove2.me/submissions/d3abcd1f-609b-46f6-87f3-7fe145b02349

import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_d3.hex_51.Def_Formalism_LocalToGlobal_ProjectiveLattices_LevelPb
import Theorems.hex_a6.hex_d7.Thm_Formalism_L2_Pj_LPb_map_JK
import Theorems.hex_ee.hex_62.Thm_Formalism_L2_Pj_LPb_QE_mul
import Theorems.hex_58.hex_af.Thm_Formalism_L2_Pj_LPb_QE_map_bar
import Theorems.hex_9c.hex_a6.Thm_Formalism_L2_Pj_LPb_pb_eq_JK
import Theorems.hex_81.hex_40.Thm_Formalism_L2_Pj_LPb_QE_cop_self
import Theorems.hex_5c.hex_03.Thm_Formalism_L2_Pj_LPb_QE_cop_ne
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_83.hex_3e.Thm_Formalism_MainNotions_G_IsCs_three_le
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
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain Formalism.BasicNotions Polynomial ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Pointwise
open LPb
namespace Formalism.L2.Pj
theorem _root_.solution (D : D7) (pb : Fin 2 → HeightOneSpectrum (𝓞 D.host.K))
    (hg : ∀ k, ((D.host.g k : ℕ) : 𝓞 D.host.K) ∈ (pb k).asIdeal) :
    ∃ l : Level (hostOfRecord D), (l.M = D.host.g 0 * D.host.g 1 ∧ l.A = 1) ∧
      l.Mb = ∏ k, (pb k).asIdeal.map (algebraMap (𝓞 D.host.K) (𝓞 D.host.E)) := by
  have hsp : ∀ k : Fin 2, SplitOK D (D.host.g k) := fun k => splitG D _ (by fin_cases k <;> simp)
  choose e he1 he2 hpb using fun k => pb_eq_JK D (hsp k) (pb k) (hg k)
  have hQ : ∀ k, (pb k).asIdeal.map (algebraMap (𝓞 D.host.K) (𝓞 D.host.E)) = QE D (D.host.g k) (e k) :=
    fun k => by rw [hpb k, map_JK]
  have g0 := (D.host.g_prime 0).two_le
  have g1 := (D.host.g_prime 1).two_le
  have n0 := g_ne_two D 0
  have n1 := g_ne_two D 1
  refine ⟨{ M := D.host.g 0 * D.host.g 1
            three_le := by
              have a : 3 ≤ D.host.g 0 := by omega
              have b : 3 ≤ D.host.g 1 := by omega
              nlinarith
            odd := ((D.host.g_prime 0).odd_of_ne_two n0).mul ((D.host.g_prime 1).odd_of_ne_two n1)
            Mb := QE D (D.host.g 0) (e 0) * QE D (D.host.g 1) (e 1)
            fromK := ?_
            prod := ?_
            coprime := ?_
            A := 1
            A_pos := Nat.one_pos }, ⟨rfl, rfl⟩, ?_⟩
  · refine fromK_of_gen ⟨{((D.host.g 0 : ℕ) : 𝓞 D.host.E), w0E D - (e 0 : 𝓞 D.host.E)} *
        {((D.host.g 1 : ℕ) : 𝓞 D.host.E), w0E D - (e 1 : 𝓞 D.host.E)}, by rw [QE, QE, Ideal.span_mul_span'], ?_⟩
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.1 hx
    have hgen : ∀ (p : ℕ) (f : ℤ) (y : 𝓞 D.host.E),
        y ∈ ({(p : 𝓞 D.host.E), w0E D - (f : 𝓞 D.host.E)} : Set (𝓞 D.host.E)) → y ∈ Algebra.adjoin ℤ {w0E D} := by
      intro p f y hy
      rcases hy with rfl | hy
      · exact Subalgebra.natCast_mem _ _
      · rw [Set.mem_singleton_iff.1 hy]
        exact Subalgebra.sub_mem _ (Algebra.subset_adjoin (Set.mem_singleton _)) (Subalgebra.intCast_mem _ _)
    exact Subalgebra.mul_mem _ (hgen _ _ _ ha) (hgen _ _ _ hb)
  · change QE D (D.host.g 0) (e 0) * QE D (D.host.g 1) (e 1) *
        (QE D (D.host.g 0) (e 0) * QE D (D.host.g 1) (e 1)).map (bH D) =
        Ideal.span {((D.host.g 0 * D.host.g 1 : ℕ) : 𝓞 D.host.E)}
    rw [Ideal.map_mul, QE_map_bar, QE_map_bar, mul_mul_mul_comm, QE_mul D _ _ (he1 0) (he2 0),
      QE_mul D _ _ (he1 1) (he2 1), Ideal.span_singleton_mul_span_singleton, Nat.cast_mul]
  · change QE D (D.host.g 0) (e 0) * QE D (D.host.g 1) (e 1) ⊔
        (QE D (D.host.g 0) (e 0) * QE D (D.host.g 1) (e 1)).map (bH D) = ⊤
    rw [← Ideal.isCoprime_iff_sup_eq, Ideal.map_mul, QE_map_bar, QE_map_bar]
    exact IsCoprime.mul_left
      (IsCoprime.mul_right (QE_cop_self D _ _ (he2 0))
        (QE_cop_ne D (D.host.g_prime 0) (D.host.g_prime 1) D.host.g_ne _ _))
      (IsCoprime.mul_right (QE_cop_ne D (D.host.g_prime 1) (D.host.g_prime 0) D.host.g_ne.symm _ _)
        (QE_cop_self D _ _ (he2 1)))
  · show _ = ∏ k, _
    rw [Fin.prod_univ_two, hQ 0, hQ 1]
end Formalism.L2.Pj

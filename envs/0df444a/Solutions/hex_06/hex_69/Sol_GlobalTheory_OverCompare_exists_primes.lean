-- Prove2me | solution 1 for GlobalTheory.OverCompare.exists_primes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:48:41.811254+00:00
-- url     : https://prove2.me/submissions/7c7d8f20-88fe-44e7-922a-809b63f8cbc2

import Mathlib
import Definitions.hex_6b.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SplittingProjection
import Definitions.hex_04.hex_72.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_OverPlaceIntegralForm
import Definitions.hex_d2.hex_86.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsGlobalUniformizerResidueRepresentatives
import Definitions.hex_39.hex_3d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SplitUnitaryGroupIso
import Definitions.hex_ef.hex_96.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Transport
import Definitions.hex_8e.hex_04.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stabstd
import Definitions.hex_93.hex_80.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValuedAlgebraMapLtOneIff
import Theorems.hex_58.hex_03.Thm_GlobalTheory_OverCompare_map_le_primeE
import Theorems.hex_f0.hex_43.Thm_GlobalTheory_OverCompare_map_eq_mul
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_ae.hex_02.Thm_GlobalTheory_QNorm_exists_uniformizer_and_residue_representatives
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
open GlobalTheory GlobalTheory.OverCompare
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {v : HeightOneSpectrum (𝓞 F)}
namespace GlobalTheory.OverCompare
theorem _root_.solution (hdeg : Module.finrank F E = 2) {σ : E →ₐ[F] E}
    {s : E ⊗[F] v.adicCompletion F ≃+* v.adicCompletion F × v.adicCompletion F}
    (hs : GlobalTheory.IndefiniteRowSideFullHecke.SplittingProjection.IsSplitting σ v s) :
    ∃ P Pb, GlobalTheory.IndefiniteRowSideFullHecke.OverPlaceIntegralForm.IsSplitting σ P Pb s := by
  obtain ⟨h1, h2, h3⟩ := hs
  let P := primeE (GlobalTheory.IndefiniteRowSideFullHecke.SplittingProjection.prP s) (fun x hx => ((h3 x).1 hx).1)
    (fun a => congrArg Prod.fst (h1 a))
  let Q := primeE (GlobalTheory.IndefiniteRowSideFullHecke.SplittingProjection.prPbar s) (fun x hx => ((h3 x).1 hx).2)
    (fun a => congrArg Prod.snd (h1 a))
  have hne : P ≠ Q := by
    intro hPQ
    have key : ∀ x ∈ intV E v, Valued.v ((s x).1 - (s x).2) < 1 := by
      intro x hx
      induction hx using Subring.closure_induction with
      | mem x hx =>
        rcases hx with ⟨⟨_, a, rfl⟩, rfl⟩ | ⟨a, rfl⟩
        · obtain ⟨b, hb⟩ := (GlobalTheory.QNorm.exists_uniformizer_and_residue_representatives F v).2.2.1
            (s ((a : E) ⊗ₜ[F] (1 : v.adicCompletion F))).1 ((h3 _).1 (tmul_mem_intV a)).1
          have e : s (((a - algebraMap (𝓞 F) (𝓞 E) b : 𝓞 E) : E) ⊗ₜ[F] (1 : v.adicCompletion F)) =
              s ((a : E) ⊗ₜ[F] (1 : v.adicCompletion F)) -
                (algebraMap F (v.adicCompletion F) (b : F), algebraMap F (v.adicCompletion F) (b : F)) := by
            rw [← h1, ← tmul_algebraMap, ← map_sub, ← TensorProduct.sub_tmul]; rfl
          have hP : a - algebraMap (𝓞 F) (𝓞 E) b ∈ P.asIdeal := by
            show Valued.v (s _).1 < 1
            rw [e]; exact hb
          rw [hPQ] at hP
          have hQ : Valued.v (s (((a - algebraMap (𝓞 F) (𝓞 E) b : 𝓞 E) : E) ⊗ₜ[F]
            (1 : v.adicCompletion F))).2 < 1 := hP
          rw [e] at hQ
          show Valued.v ((s ((a : E) ⊗ₜ[F] (1 : v.adicCompletion F))).1 -
            (s ((a : E) ⊗ₜ[F] (1 : v.adicCompletion F))).2) < 1
          rw [← sub_sub_sub_cancel_right _ _ (algebraMap F (v.adicCompletion F) (b : F))]
          exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hb hQ)
        · show Valued.v ((s ((1 : E) ⊗ₜ[F] (a : v.adicCompletion F))).1 -
            (s ((1 : E) ⊗ₜ[F] (a : v.adicCompletion F))).2) < 1
          rw [h1]; simp
      | zero => simp
      | one => simp
      | add x y _ _ hx hy =>
        rw [map_add, Prod.fst_add, Prod.snd_add, add_sub_add_comm]
        exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hx hy)
      | neg x _ hx =>
        rw [map_neg, Prod.fst_neg, Prod.snd_neg, neg_sub_neg, Valuation.map_sub_swap]; exact hx
      | mul x y hx' hy' hx hy =>
        have e : (s (x * y)).1 - (s (x * y)).2 =
            (s x).1 * ((s y).1 - (s y).2) + (s y).2 * ((s x).1 - (s x).2) := by
          rw [map_mul, Prod.fst_mul, Prod.snd_mul]; ring
        rw [e]
        refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
        · rw [map_mul]
          exact mul_lt_one_of_nonneg_of_lt_one_right ((h3 x).1 hx').1 zero_le' hy
        · rw [map_mul]
          exact mul_lt_one_of_nonneg_of_lt_one_right ((h3 y).1 hy').2 zero_le' hx
    have := key (s.symm (1, 0)) ((h3 _).2 (by simp))
    simp at this
  exact ⟨P, Q, hne, map_eq_mul hdeg P Q hne map_le_primeE map_le_primeE, h1, h2, h3,
    fun a => Iff.rfl, fun a => Iff.rfl⟩
end GlobalTheory.OverCompare

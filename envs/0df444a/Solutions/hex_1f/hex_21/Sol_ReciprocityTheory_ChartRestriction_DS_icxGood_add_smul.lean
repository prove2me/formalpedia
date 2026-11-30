-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.icxGood_add_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T16:04:49.69126+00:00
-- url     : https://prove2.me/submissions/9c052449-881a-45d2-a21e-232257ce6f6d

import Definitions.hex_61.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumEmbeddingMemHlam
import Definitions.hex_52.hex_77.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PsiExistsOfFormula
import Definitions.hex_ca.hex_e9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_Resolvent
import Definitions.hex_17.hex_d7.Def_Formalism_FormalDegreeBessel_StatementIO
import Definitions.hex_10.hex_42.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_Gelfand
import Definitions.hex_60.hex_4b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_AntiEIsGlRep
import Definitions.hex_7e.hex_14.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothCore
import Definitions.hex_5b.hex_bb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumA
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_36.hex_9d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_InfChar
import Theorems.hex_64.hex_c8.Thm_ReciprocityTheory_ChartRestriction_DS_isSmoothL2_add_smul
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_2c.hex_79.Thm_ReciprocityTheory_ChartRestriction_DS_IsSmoothVecU_add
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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


section
noncomputable section
open Finset Matrix MeasureTheory
namespace ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {ε : Fin n → Bool}
section Fun
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
end Fun
section Scalar
end Scalar
section Good
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {φ : E →L[ℂ] ℂ}
private theorem toL2_add_mul_of_memLp (F G : Matrix (Fin n) (Fin n) ℂ → ℂ)
    (hF : MemLp (fun y : Formalism.REAL.UJ ε => F (Formalism.MainNotions.S.umat y)) 2 (Formalism.REAL.muG ε))
    (hG : MemLp (fun y : Formalism.REAL.UJ ε => G (Formalism.MainNotions.S.umat y)) 2 (Formalism.REAL.muG ε)) (c : ℂ) :
    toL2 ε (fun x => F x + c * G x) = toL2 ε F + c • toL2 ε G := by
  have hFG : MemLp (fun y : Formalism.REAL.UJ ε => F (Formalism.MainNotions.S.umat y) + c * G (Formalism.MainNotions.S.umat y)) 2
      (Formalism.REAL.muG ε) := hF.add (hG.const_mul c)
  simp only [toL2, dif_pos hF, dif_pos hG, dif_pos hFG]
  rw [← MemLp.toLp_const_smul c hG, ← MemLp.toLp_add hF (hG.const_smul c)]
  rfl
private theorem smoothOnGV_add_smul {Φ Φ' : Matrix (Fin n) (Fin n) ℂ → E}
    (hΦ : S7.SmoothOnGV ε Φ) (hΦ' : S7.SmoothOnGV ε Φ') (c : ℂ) :
    S7.SmoothOnGV ε (fun g => Φ g + c • Φ' g) := by
  unfold S7.SmoothOnGV at hΦ hΦ' ⊢
  intro g₀ hg₀
  obtain ⟨U, F, hU, hgU, hF, hE⟩ := hΦ g₀ hg₀
  obtain ⟨U', F', hU', hgU', hF', hE'⟩ := hΦ' g₀ hg₀
  refine ⟨U ∩ U', fun g => F g + c • F' g, hU.inter hU', ⟨hgU, hgU'⟩, ?_, fun g hg hgJ => ?_⟩
  · exact (hF.mono Set.inter_subset_left).add ((hF'.mono Set.inter_subset_right).const_smul c)
  · simp only [hE g hg.1 hgJ, hE' g hg.2 hgJ]
end Good
section Central
variable {M : Type*} [AddCommGroup M] [Module ℂ M]
end Central
variable {lam : Fin n → ℝ} {T : S7.KType ε (lowK ε lam)}
  {Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)} {v₀ : T.V}
end ReciprocityTheory.ChartRestriction.DS
end
end

set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {ε : Fin n → Bool}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {φ : E →L[ℂ] ℂ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution {x y : smD ε (rreg ε)} {Φ Φ' : Matrix (Fin n) (Fin n) ℂ → E}
    (hx : IcxGood ε φ x Φ) (hy : IcxGood ε φ y Φ') (c : ℂ) :
    IcxGood ε φ (x + c • y) (fun g => Φ g + c • Φ' g) := by
  obtain ⟨h1, h2, h3⟩ := hx
  obtain ⟨k1, k2, k3⟩ := hy
  unfold IcxGood
  refine ⟨smoothOnGV_add_smul h1 k1 c, ?_, ?_⟩
  · have := isSmoothL2_add_smul h2 k2 c
    simpa [map_add, map_smul] using this
  · have m1 : MemLp (fun y : Formalism.REAL.UJ ε => φ (Φ (Formalism.MainNotions.S.umat y))) 2 (Formalism.REAL.muG ε) := h2.2 []
    have m2 : MemLp (fun y : Formalism.REAL.UJ ε => φ (Φ' (Formalism.MainNotions.S.umat y))) 2 (Formalism.REAL.muG ε) := k2.2 []
    rw [Submodule.coe_add, Submodule.coe_smul, h3, k3,
      ← toL2_add_mul_of_memLp (fun g => φ (Φ g)) (fun g => φ (Φ' g)) m1 m2 c]
    congr 1
    funext g
    simp [map_add, map_smul]
end ReciprocityTheory.ChartRestriction.DS

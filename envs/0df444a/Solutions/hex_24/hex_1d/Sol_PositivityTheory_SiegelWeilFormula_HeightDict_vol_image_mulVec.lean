-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.HeightDict.vol_image_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:02:37.330509+00:00
-- url     : https://prove2.me/submissions/152d23f5-e853-435f-9a7c-92c0e4f3fe3a

import Definitions.hex_41.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrablePowerNormCompact
import Definitions.hex_40.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddEquivAddHaarCharMulVecArtinianReduced
import Definitions.hex_61.hex_84.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensInfSS
import Definitions.hex_91.hex_52.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhitGenOf
import Definitions.hex_eb.hex_40.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_HeightLattices_VolImageMulVec
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_b7.hex_d3.Thm_GlobalTheory_CompanionTheory_SW_ProdFormula_distribHaarChar_eq_nnnorm
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_f7.hex_3d.Thm_GlobalTheory_Doubling_absEv_apply
import Theorems.hex_32.hex_b3.Thm_GlobalTheory_FinWeil_IsHeis_ne_zero
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_55.hex_5a.Thm_GlobalTheory_GaugeEx_modu_units
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_2e.hex_86.Thm_GlobalTheory_ModuArtin_addEquivAddHaarChar_mulVecCE
import Theorems.hex_ad.hex_96.Thm_GlobalTheory_ModuLR_addEquivAddHaarChar_transport
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_a2.hex_e9.Thm_GlobalTheory_StdFrames_LeAt_congr
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
namespace PositivityTheory.SiegelWeilFormula.HeightDict
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
private theorem secondCountable_Fv' (v : HeightOneSpectrum (𝓞 F)) :
    SecondCountableTopology (HeckeCharacterZeroLocus.SiegelWeilU.Fv F v) := by
  haveI : Countable F := (Module.finBasis ℚ F).equivFun.toEquiv.injective.countable
  haveI : TopologicalSpace.SeparableSpace (HeckeCharacterZeroLocus.SiegelWeilU.Fv F v) :=
    ⟨⟨Set.range (algebraMap F (v.adicCompletion F)), Set.countable_range _,
      HeightOneSpectrum.denseRange_algebraMap F v⟩⟩
  infer_instance
private theorem secondCountable_Fv_tensor (v : HeightOneSpectrum (𝓞 F)) :
    SecondCountableTopology (HeckeCharacterZeroLocus.SiegelWeilU.Fv F v ⊗[F] E) := by
  classical
  haveI := secondCountable_Fv' (F := F) v
  let K := HeckeCharacterZeroLocus.SiegelWeilU.Fv F v
  let b := Module.Free.chooseBasis K (K ⊗[F] E)
  let e := b.equivFun
  have h1 : Continuous e := IsModuleTopology.continuous_of_linearMap e.toLinearMap
  have h2 : Continuous e.symm := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap
  let h : (K ⊗[F] E) ≃ₜ (Module.Free.ChooseBasisIndex K (K ⊗[F] E) → K) := ⟨e.toEquiv, h1, h2⟩
  exact h.secondCountableTopology
end PositivityTheory.SiegelWeilFormula.HeightDict
end
end

set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.HeightDict
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace PositivityTheory.SiegelWeilFormula.HeightDict
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) {n : ℕ} (μ : Measure (Fin n → HeckeCharacterZeroLocus.SiegelWeilU.Fv F v ⊗[F] E))
    [μ.IsAddHaarMeasure] (M : GL (Fin n) (HeckeCharacterZeroLocus.SiegelWeilU.Fv F v ⊗[F] E)) (L : Set (Fin n → HeckeCharacterZeroLocus.SiegelWeilU.Fv F v ⊗[F] E)) :
    μ ((fun y => M.1 *ᵥ y) '' L) =
      ((GlobalTheory.Doubling.absEv F E v (Matrix.GeneralLinearGroup.det M) : ℝ≥0) : ℝ≥0∞) * μ L := by
  classical
  let K := HeckeCharacterZeroLocus.SiegelWeilU.Fv F v
  let B := K ⊗[F] E
  haveI : SecondCountableTopology K := secondCountable_Fv' v
  haveI : SecondCountableTopology B := secondCountable_Fv_tensor v
  haveI : BorelSpace K := ⟨rfl⟩
  haveI : TopologicalSpace.PseudoMetrizableSpace (Fin n → B) := inferInstance
  haveI : SigmaCompactSpace (Fin n → B) := inferInstance
  haveI : IsLocallyFiniteMeasure μ := inferInstance
  let V := Fin n → B
  let f : V →ₗ[K] V := (Matrix.mulVecLin M.1).restrictScalars K
  let b := Module.Free.chooseBasis K V
  let N := LinearMap.toMatrix b b f
  have hdet : N.det = Algebra.norm K M.1.det := by
    rw [LinearMap.det_toMatrix, LinearMap.det_restrictScalars]
    congr 1
    exact LinearMap.det_toLin' _
  have hM : IsUnit M.1.det := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply]
    exact (Matrix.GeneralLinearGroup.det M).isUnit
  have hu : IsUnit N.det := by
    rw [hdet]
    exact hM.map (Algebra.norm K)
  let e0 := b.equivFun
  have c1 : Continuous e0 := IsModuleTopology.continuous_of_linearMap e0.toLinearMap
  have c2 : Continuous e0.symm := IsModuleTopology.continuous_of_linearMap e0.symm.toLinearMap
  let e : (Module.Free.ChooseBasisIndex K V → K) ≃ₜ+ V :=
    { e0.symm.toAddEquiv with continuous_toFun := c2, continuous_invFun := c1 }
  let ψ : V ≃ₜ+ V := (e.symm.trans (GlobalTheory.ModuLR.mulVecCE N hu)).trans e
  have hψ : ∀ y, ψ y = M.1 *ᵥ y := by
    intro y
    show e0.symm (N *ᵥ e0 y) = M.1 *ᵥ y
    apply e0.injective
    rw [LinearEquiv.apply_symm_apply]
    exact LinearMap.toMatrix_mulVec_repr b b f y
  have hchar : addEquivAddHaarChar ψ = ‖Algebra.norm K M.1.det‖₊ := by
    rw [GlobalTheory.ModuLR.addEquivAddHaarChar_transport,
      GlobalTheory.ModuArtin.addEquivAddHaarChar_mulVecCE K inferInstance inferInstance _ N hu, ← hdet]
    have h1 := GlobalTheory.GaugeEx.modu_units K hu.unit
    rw [IsUnit.unit_spec] at h1
    rw [h1, ← GlobalTheory.CompanionTheory.SW.ProdFormula.distribHaarChar_eq_nnnorm v N.det hu.ne_zero]
    congr 1
    exact Units.ext rfl
  have key := MeasureTheory.addEquivAddHaarChar_smul_map μ ψ
  have himg : (fun y => M.1 *ᵥ y) '' L = ψ '' L := by
    congr 1
    funext y
    exact (hψ y).symm
  have hmap : (μ.map ψ) (ψ '' L) = μ L := by
    rw [show (ψ : V → V) = ψ.toHomeomorph.toMeasurableEquiv from rfl, MeasurableEquiv.map_apply]
    exact congrArg μ (Set.preimage_image_eq L ψ.injective)
  rw [himg, GlobalTheory.Doubling.absEv_apply, Matrix.GeneralLinearGroup.val_det_apply, ← hchar]
  conv_lhs => rw [← key]
  rw [Measure.smul_apply, hmap, ENNReal.smul_def, smul_eq_mul]
end PositivityTheory.SiegelWeilFormula.HeightDict

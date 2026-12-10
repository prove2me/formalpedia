-- Prove2me | Definitions.hex_0f.hex_39.Def_Development_WeilBound_RepresentationTheoryGL_GaloisPermutationReps_TameCongruences_SupercuspidalNoUnipotentFixed
-- name    : Development_WeilBound_RepresentationTheoryGL_GaloisPermutationReps_TameCongruences_SupercuspidalNoUnipotentFixed
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T13:46:50.040608+00:00
-- url     : https://prove2.me/theorems/0f399b45-bc6e-5b04-a85b-43942ff024c8
-- title:
--   Supercuspidal No Unipotent Fixed
-- statement:
--   Definitions and structural lemmas for Supercuspidal No Unipotent Fixed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GaloisPermutationReps/TameCongruences/SupercuspidalNoUnipotentFixed.lean

import Mathlib
import Definitions.hex_3a.hex_2b.Def_Development_WeilBound_RepresentationTheoryGL_GaloisPermutationReps_TameCongruences_CongruenceClosedIdempotent
import Definitions.hex_13.hex_a8.Def_Development_WeilBound_RepresentationTheoryGL_GaloisPermutationReps_SubquotientEquivalence_IsTypeMap
import Definitions.hex_c9.hex_da.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsUnitarisableTrivChar
import Definitions.hex_5f.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__PolarizedGaloisRepPublished_da19d98d5139afde
import Definitions.hex_15.hex_a7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LocalLanglandsExists_8b8d22b5931339c7
import Definitions.hex_d8.hex_d9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__GelfandKazhdanDual_95b1c2ca7179b087
import Definitions.hex_dc.hex_94.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LocalConverseGL_414189254d607d2a
import Definitions.hex_ec.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RecOfRecLiteralStatement
import Definitions.hex_df.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasString
import Definitions.hex_78.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSatakeSphericalVectorDefiniteUnitaryStatement
import Theorems.hex_99.hex_11.Thm_Formalism_BasicNotions_DGamMink_smooth
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_43.hex_7e.Thm_Formalism_FourierDecayAlt_P_FiniteSumLocalExpansion_conv
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_64.hex_72.Thm_Formalism_FourierDecayAlt_P_Jx1_conv
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_fb.hex_60.Thm_Formalism_FourierDecayAlt_P_Qx8_GoodOp_rep
import Theorems.hex_79.hex_62.Thm_Formalism_FourierDecayAlt_P_RecText_geo
import Theorems.hex_b7.hex_4a.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_prod
import Theorems.hex_b9.hex_7f.Thm_Formalism_GM_gammaIntegralityLemmas_IsIntP_prod
import Theorems.hex_56.hex_2f.Thm_Formalism_GaloisIrreducibility_irred
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_5d.hex_b5.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_A1_LeadAt_prod
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_64.hex_c8.Thm_Formalism_MainNotions_ExistsIdealDenominator_PerI_prod
import Theorems.hex_3c.hex_75.Thm_Formalism_MainNotions_ExistsIdealDenominator_Per_prod
import Theorems.hex_d9.hex_11.Thm_Formalism_MainNotions_N_K_Norm_IsConjM_comp
import Theorems.hex_83.hex_d4.Thm_Formalism_MainNotions_PlaneGram_CostOK_prod
import Theorems.hex_30.hex_2c.Thm_Formalism_MainNotions_PlaneGram_Slope_prod
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_be.hex_55.Thm_GlobalTheory_Dec_IsZEigen_smooth
import Theorems.hex_6b.hex_39.Thm_GlobalTheory_Dec_IsZFinite_smooth
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_GalOfCusp_IsConjDual_trace
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_5a.hex_ba.Thm_GlobalTheory_GoodCharsCompare_Tr_symm
import Theorems.hex_0d.hex_d7.Thm_GlobalTheory_HasLogGrowth_comp
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_60.hex_dc.Thm_GlobalTheory_IsLogBoundedScalar_comp
import Theorems.hex_6c.hex_c9.Thm_GlobalTheory_IsLogBounded_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_e2.hex_0e.Thm_GlobalTheory_LocGL_IsSpeh_tw
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_6d.hex_47.Thm_GlobalTheory_MoveCalc_Carry_comp
import Theorems.hex_e4.hex_8b.Thm_GlobalTheory_Published_DeRhamPotSemistable_coeff
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_91.hex_a3.Thm_GlobalTheory_TwistIndex_Reads_comap
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_23.hex_0d.Thm_ReciprocityTheory_L2DbarEstimates_I_fixed
import Theorems.hex_96.hex_4a.Thm_ReciprocityTheory_L2DbarEstimates_I_tw
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_b7.hex_28.Thm_ReciprocityTheory_L2DbarEstimates_tw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.UnitaryBC GlobalTheory.CuspRep
open PositivityTheory.Rg.DzCount (FinCusp IsTypeMap Fwd)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace PositivityTheory.Rg.DzCong
structure In : Prop where
  llc : GlobalTheory.Published.LocalLanglandsExists
  conv : GlobalTheory.Published.LocalConverseGL
  exh : GlobalTheory.Published.LanglandsExhaustionGL
  multi : GlobalTheory.Published.LanglandsMultisegments
  cos : GlobalTheory.Published.StandardCosocleGL
  zel : GlobalTheory.Published.ZelevinskyPolynomialRing
  geo : GlobalTheory.Published.GeometricLemma
  bz : GlobalTheory.Published.BernsteinZelevinskyFiniteness
  bern : GlobalTheory.Published.BernsteinUnitaryProductIrreducible
  bcs : GlobalTheory.BcSpeh.BcSpeh
  gal : GlobalTheory.Published.PolarizedGaloisRepPublished
  gk : GlobalTheory.Published.GelfandKazhdanDual
def StF : Prop :=
  ∀ (K W : Type) [Field K] [Finite K] (p : ℕ) [Fact p.Prime] [CharP K p] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (n : ℕ), 2 ≤ n → ∀ τ : Representation ℂ (GL (Fin n) K) W, FinCusp τ →
    (∀ g, (¬ ∃ m : ℕ, g ^ p ^ m = 1) → LinearMap.trace ℂ W (τ g) = 0) → Subsingleton W
def MobiusInductionFull : Prop := StableSubspaceMobius → StF
def Core : Prop :=
  ∀ (K X I : Type) [Field K] [Finite K] (p : ℕ) [Fact p.Prime] [CharP K p] (n : ℕ) [MulAction (GL (Fin n) K) X] [Fintype X]
    (T : I → Matrix X X ℤ), 2 ≤ n → Free (GL (Fin n) K) X → Fam (GL (Fin n) K) T → ∀ W : (I → ℂ) → Prop,
    (∀ (l : ℕ) [Fact l.Prime], l ≠ p → ∃ ι : Qbar l ≃+* ℂ, ∀ θ θ', Eig T θ ≠ ⊥ → Eig T θ' ≠ ⊥ →
      (∀ i, ‖ι.symm (θ i) - ι.symm (θ' i)‖ < 1) → W θ → W θ') →
    (∀ θ, W θ → ∀ (s : ℕ) (d : Fin s → ℕ) (e : (Σ a, Fin (d a)) ≃ Fin n), unipRad K e ≠ ⊥ →
      ∀ f ∈ Eig T θ, (∀ u ∈ unipRad K e, permRep (GL (Fin n) K) X u f = f) → f = 0) →
    ∀ θ, Eig T θ ≠ ⊥ → ¬ W θ
def StCore : Prop := StF → FreeActionIdempotentTrace → CongruenceClosedIdempotent → Core
section Glob
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
def Ix (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (S : Set (HeightOneSpectrum (𝓞 E))) : Type :=
  {u : HeightOneSpectrum (𝓞 E) // IsSplitAt u ∧ u ∉ S} × Fin (n + 1)
def hk (u : HeightOneSpectrum (𝓞 E)) (k : ℕ) (φ : UA E n → ℂ) : UA E n → ℂ :=
  GlobalTheory.LFun.heckeVec ((RU E n).comp (locU n u).subtype) ((GlobalTheory.LFun.KGL u n).comap ((cLoc u).comp (locU n u).subtype))
    (fun x => GlobalTheory.SphPar.divInd (Formalism.UG.Ov E u) (Formalism.IndefR.Mult.dualLab (Formalism.IndefR.Mult.splitLab n k))
      ((cLoc u).comp (locU n u).subtype x)) φ
def SphAt (u : HeightOneSpectrum (𝓞 E)) (φ : UA E n → ℂ) : Prop :=
  ∀ x ∈ locU n u, cLoc u x ∈ GlobalTheory.LFun.KGL u n → RU E n x φ = φ
def SatSys (S : Set (HeightOneSpectrum (𝓞 E))) (π : Submodule ℂ (UA E n → ℂ)) (θ : Ix E n S → ℂ) : Prop :=
  ∀ (u : HeightOneSpectrum (𝓞 E)) (hu : IsSplitAt u ∧ u ∉ S), IsUnramU π u ∧
    ∃ (σ : SmIrr (GL (Fin n) (u.adicCompletion E))) (B : Multiset ℂˣ),
      IsCompAlong π (locU n u) ((cLoc u).comp (locU n u).subtype) σ.ρ ∧ GlobalTheory.LFun.HasSatGL u σ.ρ B ∧
      ∀ k : Fin (n + 1), θ (⟨u, hu⟩, k) = GlobalTheory.LFun.satEig (Formalism.UG.qV E u) n B k
def EquiAt (w : HeightOneSpectrum (𝓞 E)) {X : Type} [MulAction (GL (Fin n) 𝓀[w.adicCompletion E]) X]
    (ψ : (X → ℂ) →ₗ[ℂ] (UA E n → ℂ)) : Prop :=
  ∀ x ∈ locU n w, ∀ g : KO (w.adicCompletion E) (Fin n), cLoc w x = (g : GL (Fin n) (w.adicCompletion E)) →
    ∀ f, ψ (permRep _ X (redK (w.adicCompletion E) (Fin n) g) f) = RU E n x (ψ f)
end Glob
def SmallLevelClassSet : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ), 1 ≤ n → ∀ w : HeightOneSpectrum (𝓞 E), IsSplitAt w →
    ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (_ : MulAction (GL (Fin n) 𝓀[w.adicCompletion E]) X)
      (S : Set (HeightOneSpectrum (𝓞 E))) (T : Ix E n S → Matrix X X ℤ) (Φ : (X → ℂ) →ₗ[ℂ] (UA E n → ℂ)),
      S.Finite ∧ Free (GL (Fin n) 𝓀[w.adicCompletion E]) X ∧ Fam (GL (Fin n) 𝓀[w.adicCompletion E]) T ∧
      Function.Injective Φ ∧ (∀ f, IsAutFormU (Φ f)) ∧ EquiAt w Φ ∧
      ∀ (i : Ix E n S) f, SphAt i.1.1 (Φ f) ∧ Φ (((T i).map (Int.cast : ℤ → ℂ)).mulVec f) = hk i.1.1 i.2 (Φ f)
def AutomorphicFormNonzeroImage : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (φ : UA E n → ℂ), IsAutFormU φ → φ ≠ 0 →
    ∃ (π : Submodule ℂ (UA E n → ℂ)) (pr : (UA E n → ℂ) →ₗ[ℂ] (UA E n → ℂ)), IsAutRepU π ∧ pr φ ≠ 0 ∧
      ∀ φ', IsAutFormU φ' → pr φ' ∈ π ∧ ∀ x, pr (RU E n x φ') = RU E n x (pr φ')
def LocalComponentNonzero : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (π : Submodule ℂ (UA E n → ℂ)), IsAutRepU π →
    ∀ w : HeightOneSpectrum (𝓞 E), IsSplitAt w → ∀ σ : SmIrr (GL (Fin n) (w.adicCompletion E)),
      IsCompAlong π (locU n w) ((cLoc w).comp (locU n w).subtype) σ.ρ → ∀ v ∈ π, v ≠ 0 →
      ∃ q : (UA E n → ℂ) →ₗ[ℂ] σ.V, q v ≠ 0 ∧ ∀ x ∈ locU n w, ∀ v' ∈ π, q (RU E n x v') = σ.ρ (cLoc w x) (q v')
def Pack : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E],
    (∀ w : HeightOneSpectrum (𝓞 E), Algebra.IsUnramifiedAt (𝓞 (maximalRealSubfield E)) w.asIdeal) →
    ∀ (n : ℕ), 1 ≤ n → ∀ w : HeightOneSpectrum (𝓞 E), IsSplitAt w →
    ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (_ : MulAction (GL (Fin n) 𝓀[w.adicCompletion E]) X)
      (S : Set (HeightOneSpectrum (𝓞 E))) (T : Ix E n S → Matrix X X ℤ),
      S.Finite ∧ Free (GL (Fin n) 𝓀[w.adicCompletion E]) X ∧ Fam (GL (Fin n) 𝓀[w.adicCompletion E]) T ∧
      ∀ θ, ∀ f ∈ Eig T θ, f ≠ 0 → ∃ (π : Submodule ℂ (UA E n → ℂ)) (σ : SmIrr (GL (Fin n) (w.adicCompletion E)))
        (q : (X → ℂ) →ₗ[ℂ] σ.V), IsAutRepU π ∧ SatSys S π θ ∧
        IsCompAlong π (locU n w) ((cLoc w).comp (locU n w).subtype) σ.ρ ∧ q f ≠ 0 ∧
        ∀ (g : KO (w.adicCompletion E) (Fin n)) f', q (permRep _ X (redK (w.adicCompletion E) (Fin n) g) f') =
          σ.ρ (g : GL (Fin n) (w.adicCompletion E)) (q f')
def StPack : Prop := In → SmallLevelClassSet → AutomorphicFormNonzeroImage → LocalComponentNonzero → Pack
def GalCusp : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
    (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (a : ℕ), 1 ≤ a → ∀ P : CuspSub E a, P.IsCsd →
    ∀ m : (E →+* ℂ) → Multiset ℂ, (∀ τ, P.HasInfChar τ (m τ)) → (∀ τ, (m τ).Nodup) →
    ∀ f : ℂ, (∀ τ, ∀ z ∈ m τ, ∃ k : ℤ, f - z = k) →
    ∃ r : G E Ω →* GL (Fin a) (Qbar l), Continuous r ∧
      (∀ w : HeightOneSpectrum (𝓞 E), IsSplitAt w → ((l : ℕ) : 𝓞 E) ∉ w.asIdeal →
        ∀ σ : SmIrr (GL (Fin a) (w.adicCompletion E)), P.IsLocComp w σ → ∀ S : Multiset ℂˣ,
          GlobalTheory.LFun.HasSatGL w σ.ρ S → ∀ (B : ValuationSubring Ω) (g : G E Ω), IsPlaceOver (F := E) B w →
            IsFrob (F := E) B (normV w) g →
            (r (g ^ (-1 : ℤ))).val.charpoly = (S.map fun z : ℂˣ =>
              X - C (ι.symm ((z : ℂ) * ((Ideal.absNorm w.asIdeal : ℕ) : ℂ) ^ f))).prod) ∧
      ∀ w : HeightOneSpectrum (𝓞 E), ((l : ℕ) : 𝓞 E) ∉ w.asIdeal → ∀ (A : ValuationSubring Ω) (h : IsPlaceOver A w)
        (rc : IrrGL (w.adicCompletion E) → WD h), IsRecLit h rc →
        ∀ σ : SmIrr (GL (Fin a) (w.adicCompletion E)), P.IsLocComp w σ →
        ∀ s : Weil h, Formalism.MainNotions.BlochKatoReduction.IsWild A (s : G E Ω) →
          (r (s : G E Ω)).val.charpoly.map ι.toRingHom = (rc (IrrGL.of σ.ρ σ.smooth σ.irred)).charPol s
def GaloisCuspidalOfInput : Prop := In → GalCusp
def GalU : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω],
    (∀ w : HeightOneSpectrum (𝓞 E), Algebra.IsUnramifiedAt (𝓞 (maximalRealSubfield E)) w.asIdeal) →
    ∀ (n : ℕ), 1 ≤ n → ∀ π : Submodule ℂ (UA E n → ℂ), IsAutRepU π → ∀ (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ),
    ∃ r : G E Ω →* GL (Fin n) (Qbar l), Continuous r ∧ GlobalTheory.GalDef.FrobSat ι π (-1) (fun g => (r g).val.charpoly) ∧
      ∀ w : HeightOneSpectrum (𝓞 E), IsSplitAt w → ((l : ℕ) : 𝓞 E) ∉ w.asIdeal →
        ∀ (A : ValuationSubring Ω) (h : IsPlaceOver A w) (rc : IrrGL (w.adicCompletion E) → WD h), IsRecLit h rc →
        ∀ σ : SmIrr (GL (Fin n) (w.adicCompletion E)), IsCompAlong π (locU n w) ((cLoc w).comp (locU n w).subtype) σ.ρ →
        ∀ s : Weil h, Formalism.MainNotions.BlochKatoReduction.IsWild A (s : G E Ω) →
          (r (s : G E Ω)).val.charpoly.map ι.toRingHom = (rc (IrrGL.of σ.ρ σ.smooth σ.irred)).charPol s
def GaloisUnitaryOfCuspidal : Prop := In → LocalComponentNonzero → GalCusp → GalU
def Cong {l : ℕ} [Fact l.Prime] (P Q : (Qbar l)[X]) : Prop := ∀ i, ‖P.coeff i - Q.coeff i‖ < 1
def CongruenceSplitFrobenius : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (l : ℕ) [Fact l.Prime] (n : ℕ)
    (r r' : G E Ω →* GL (Fin n) (Qbar l)), Continuous r → Continuous r' → ∀ S : Set (HeightOneSpectrum (𝓞 E)), S.Finite →
    (∀ u, IsSplitAt u → u ∉ S → ∀ (B : ValuationSubring Ω) (g : G E Ω), IsPlaceOver (F := E) B u → IsFrob (F := E) B (normV u) g →
      Cong (r (g ^ (-1 : ℤ))).val.charpoly (r' (g ^ (-1 : ℤ))).val.charpoly) →
    ∀ g, Cong (r g).val.charpoly (r' g).val.charpoly
def WildUnipotentCharpoly : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (A : ValuationSubring Ω)
    (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w) (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ), ((l : ℕ) : 𝓞 E) ∉ w.asIdeal →
    ∀ (y : WD h) (s : Weil h), Formalism.MainNotions.BlochKatoReduction.IsWild A (s : G E Ω) → ∀ P : (Qbar l)[X], P.map ι.toRingHom = y.charPol s →
      Cong P ((X - 1) ^ y.lpDim) → y.charPol s = (X - 1) ^ y.lpDim
def CongruentHeckePolynomials : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (q n : ℕ), q ≠ 0 → ∀ B B' : Multiset ℂˣ, B.card = n → B'.card = n →
    (∀ k ≤ n, ‖ι.symm (GlobalTheory.LFun.satEig q n B k) - ι.symm (GlobalTheory.LFun.satEig q n B' k)‖ < 1) →
    Cong (B.map fun z : ℂˣ => X - C (ι.symm ((z : ℂ) * (q : ℂ) ^ (((n : ℂ) - 1) / 2)))).prod
      (B'.map fun z : ℂˣ => X - C (ι.symm ((z : ℂ) * (q : ℂ) ^ (((n : ℂ) - 1) / 2)))).prod
def TameCong : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω],
    (∀ w : HeightOneSpectrum (𝓞 E), Algebra.IsUnramifiedAt (𝓞 (maximalRealSubfield E)) w.asIdeal) →
    ∀ (n : ℕ), 1 ≤ n → ∀ S : Set (HeightOneSpectrum (𝓞 E)), S.Finite → ∀ (π π' : Submodule ℂ (UA E n → ℂ)) (θ θ' : Ix E n S → ℂ),
    IsAutRepU π → IsAutRepU π' → SatSys S π θ → SatSys S π' θ' → ∀ (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ),
    (∀ i, ‖ι.symm (θ i) - ι.symm (θ' i)‖ < 1) →
    ∀ w : HeightOneSpectrum (𝓞 E), IsSplitAt w → ((l : ℕ) : 𝓞 E) ∉ w.asIdeal →
      ∀ (A : ValuationSubring Ω) (h : IsPlaceOver A w) (rc : IrrGL (w.adicCompletion E) → WD h), IsRecLit h rc →
      ∀ σ σ' : SmIrr (GL (Fin n) (w.adicCompletion E)),
        IsCompAlong π (locU n w) ((cLoc w).comp (locU n w).subtype) σ.ρ →
        IsCompAlong π' (locU n w) ((cLoc w).comp (locU n w).subtype) σ'.ρ →
        IsTameWD (rc (IrrGL.of σ.ρ σ.smooth σ.irred)) → IsTameWD (rc (IrrGL.of σ'.ρ σ'.smooth σ'.irred))
def StC : Prop := GalU → CongruenceSplitFrobenius → WildUnipotentCharpoly → CongruentHeckePolynomials → TameCong
def SupercuspidalNoUnipotentFixed : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ)
    (π : IrrRep (GL (Fin n) k)), IsCuspidal π.ρ → ∀ (s : ℕ) (d : Fin s → ℕ) (e : (Σ a, Fin (d a)) ≃ Fin n),
    unipRad 𝓀[k] e ≠ ⊥ → ∀ v : π.V,
    (∀ g : KO k (Fin n), redK k (Fin n) g ∈ unipRad 𝓀[k] e → π.ρ (g : GL (Fin n) k) v = v) → v = 0
def NonSupercuspidalTame : Prop :=
  In → ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (A : ValuationSubring Ω)
    (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w) (rc : IrrGL (w.adicCompletion E) → WD h), IsRecLit h rc →
    ∀ x : IrrGL (w.adicCompletion E), ¬ x.IsCusp → fixed x.rep (KOne (w.adicCompletion E) (Fin x.1)) ≠ ⊥ →
    (∀ y : IrrGL (w.adicCompletion E), y.IsCusp → y.1 < x.1 → fixed y.rep (KOne (w.adicCompletion E) (Fin y.1)) ≠ ⊥ →
      IsTameWD (rc y)) → IsTameWD (rc x)
def DepthZeroContainsCuspidal : Prop :=
  SupercuspidalNoUnipotentFixed → ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ)
    (π : IrrRep (GL (Fin n) k)), IsCuspidal π.ρ → fixed π.ρ (KOne k (Fin n)) ≠ ⊥ →
    ∃ (τ : FDRep ℂ (GL (Fin n) 𝓀[k])) (j : τ →ₗ[ℂ] π.V), Representation.IsIrreducible τ.ρ ∧ FinCusp τ.ρ ∧ IsTypeMap τ.ρ π.ρ j
def SameCuspidalTypeDiffer : Prop :=
  ∀ (k W : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (n : ℕ), 0 < n →
    ∀ τ : Representation ℂ (GL (Fin n) 𝓀[k]) W, τ.IsIrreducible → FinCusp τ →
    ∀ (π π' : IrrRep (GL (Fin n) k)) (j : W →ₗ[ℂ] π.V) (j' : W →ₗ[ℂ] π'.V), IsTypeMap τ π.ρ j → IsTypeMap τ π'.ρ j' →
    ∃ χ hχ, IsUnram χ ∧ cls π' = (cls π).tw χ hχ
def UnramifiedTwistTame : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (A : ValuationSubring Ω)
    (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w) (rc : IrrGL (w.adicCompletion E) → WD h), IsRecLit h rc →
    ∀ (x : IrrGL (w.adicCompletion E)) χ hχ, IsUnram χ → IsTameWD (rc x) → IsTameWD (rc (x.tw χ hχ))
def FwdAt (E : Type) [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (A : ValuationSubring Ω) (h : IsPlaceOver A w)
    (rc : IrrGL (w.adicCompletion E) → WD h), IsRecLit h rc → ∀ x : IrrGL (w.adicCompletion E), x.IsCusp →
      fixed x.rep (KOne (w.adicCompletion E) (Fin x.1)) ≠ ⊥ → IsTameWD (rc x)
def StZ : Prop :=
  In → Core → StOcc → Pack → TameCong → SupercuspidalNoUnipotentFixed → NonSupercuspidalTame → DepthZeroContainsCuspidal → SameCuspidalTypeDiffer → UnramifiedTwistTame →
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E],
    (∀ w : HeightOneSpectrum (𝓞 E), Algebra.IsUnramifiedAt (𝓞 (maximalRealSubfield E)) w.asIdeal) →
    ∀ w : HeightOneSpectrum (𝓞 E), IsSplitAt w → FwdAt E w
def CompletionAtSplitCMPlace : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)),
    ∃ (E' : Type) (_ : Field E') (_ : NumberField E') (_ : IsCMField E') (w' : HeightOneSpectrum (𝓞 E'))
      (i : w.adicCompletion E ≃+* w'.adicCompletion E'),
      (∀ u : HeightOneSpectrum (𝓞 E'), Algebra.IsUnramifiedAt (𝓞 (maximalRealSubfield E')) u.asIdeal) ∧ IsSplitAt w' ∧
      Continuous i ∧ Continuous i.symm
def CompletionIsoTransport : Prop :=
  In → ∀ (E E' : Type) [Field E] [NumberField E] [Field E'] [NumberField E'] (w : HeightOneSpectrum (𝓞 E))
    (w' : HeightOneSpectrum (𝓞 E')) (i : w.adicCompletion E ≃+* w'.adicCompletion E'), Continuous i → Continuous i.symm →
    FwdAt E' w' → FwdAt E w
end PositivityTheory.Rg.DzCong
end



-- Prove2me | Definitions.hex_77.hex_53.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_RightBilinearApply
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_RightBilinearApply
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T14:00:16.927655+00:00
-- url     : https://prove2.me/theorems/7753ecf5-4bd1-5d57-9182-7ff3f70714f1
-- title:
--   Right Bilinear Apply
-- statement:
--   Definitions and structural lemmas for Right Bilinear Apply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/RightBilinearApply.lean

import Definitions.hex_0c.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_SSmooth
import Definitions.hex_0d.hex_8f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_PolyVHasTemperateGrowth
import Definitions.hex_66.hex_71.Def_GroundTheory_GlobalFields_TateThesis_TateThetaDecay
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_a9.hex_50.Thm_Formalism_FourierDecayAlt_P_Fr5_w1
import Theorems.hex_84.hex_1d.Thm_Formalism_FourierDecayAlt_P_Fr5_w2
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e0.hex_81.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_scalar
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_f8.hex_18.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_scalar
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_22.hex_2b.Thm_Formalism_GM_M_SSD_Good_prod
import Theorems.hex_99.hex_fb.Thm_Formalism_GM_M_SSD_SFree_prod
import Theorems.hex_b7.hex_4a.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_prod
import Theorems.hex_b9.hex_7f.Thm_Formalism_GM_gammaIntegralityLemmas_IsIntP_prod
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_5d.hex_b5.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_A1_LeadAt_prod
import Theorems.hex_ba.hex_e7.Thm_Formalism_L2_Col_KernelArgumentHypothesisScalar_prod
import Theorems.hex_c2.hex_ac.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_prod
import Theorems.hex_f7.hex_b8.Thm_Formalism_L2_Ker_Nbr_count
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_a8.hex_df.Thm_Formalism_L2_SG_Pf_BunEx_Unip_exp
import Theorems.hex_b2.hex_5f.Thm_Formalism_L2_SG_Pf_Cnt_StabilizerQuotient_count
import Theorems.hex_3e.hex_5c.Thm_Formalism_L2_SG_Pf_NormUnitsOrthogonality_NU_prod
import Theorems.hex_1c.hex_d6.Thm_Formalism_L2_SG_Pf_OrthogonalProjections_FP_injective
import Theorems.hex_e5.hex_86.Thm_Formalism_L2_Th1_E_Tor_restrict
import Theorems.hex_f5.hex_cf.Thm_Formalism_L2_Th1_F_EndoZ_T_prod
import Theorems.hex_23.hex_78.Thm_Formalism_L2_Th1_F_EvenThetaIsogeny_count
import Theorems.hex_c5.hex_b8.Thm_Formalism_LFunctionChainParameters_LatticeToWeightTransfer_Model_count
import Theorems.hex_43.hex_07.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_HomG_prod
import Theorems.hex_a7.hex_10.Thm_Formalism_MainNotions_ColumnSystems_Pf_HomW_prod
import Theorems.hex_28.hex_36.Thm_Formalism_MainNotions_ColumnSystems_Pf_IsMono_prod
import Theorems.hex_78.hex_a5.Thm_Formalism_MainNotions_ColumnSystems_Pf_TCls_prod
import Theorems.hex_64.hex_c8.Thm_Formalism_MainNotions_ExistsIdealDenominator_PerI_prod
import Theorems.hex_3c.hex_75.Thm_Formalism_MainNotions_ExistsIdealDenominator_Per_prod
import Theorems.hex_ec.hex_bc.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_WeilData_scalar
import Theorems.hex_7b.hex_29.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_prod
import Theorems.hex_20.hex_5b.Thm_Formalism_MainNotions_LevelRaisingOperators_LogD_prod
import Theorems.hex_bc.hex_1f.Thm_Formalism_MainNotions_Pk_EvD_toL
import Theorems.hex_83.hex_d4.Thm_Formalism_MainNotions_PlaneGram_CostOK_prod
import Theorems.hex_30.hex_2c.Thm_Formalism_MainNotions_PlaneGram_Slope_prod
import Theorems.hex_a2.hex_0e.Thm_Formalism_MainNotions_Proposition5Numerics_CoefGe_prod
import Theorems.hex_a9.hex_3b.Thm_Formalism_MainNotions_flipOneThree_Pf_QB_CoefHom_prod
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_03.hex_43.Thm_Formalism_NormUnitaryCountingLemmas_WeightCompositions_count
import Theorems.hex_8f.hex_e2.Thm_GlobalTheory_FlagTan_KSIso_injective
import Theorems.hex_64.hex_dd.Thm_GlobalTheory_FlatNorm_Generates_restrict
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_GLp_ParInd_InQ_det
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_65.hex_45.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TameGeneratorWindow_TameDistinct_injective
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_93.hex_95.Thm_GlobalTheory_QBox_SV_prod
import Theorems.hex_2f.hex_dd.Thm_GlobalTheory_QCoh_IsFlatOver_restrict
import Theorems.hex_1f.hex_71.Thm_GlobalTheory_SeriesTie_Faithful_injective
import Theorems.hex_42.hex_8c.Thm_GlobalTheory_ThetaAlgebraic_Gen_prod
import Theorems.hex_a0.hex_33.Thm_GlobalTheory_ThetaConj_ProdLin_Rel_prod
import Theorems.hex_5a.hex_24.Thm_GlobalTheory_TripleGlue_DensePart_restrict
import Theorems.hex_ac.hex_b8.Thm_GlobalTheory_UT_PhiOrder_Rep_prod
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_ba.hex_13.Thm_GlobalTheory_VB_IsVB_restrict
import Theorems.hex_6b.hex_d5.Thm_GlobalTheory_WeilMul_CommV_restrict
import Theorems.hex_5e.hex_ab.Thm_P2M_Formalism_BasicNotions_Examples__NZ_IsZPow_prod_eef26cbcc0b2
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar
import Theorems.hex_f4.hex_c9.Thm_PI_QmIndepW_scalar
import Theorems.hex_f4.hex_9d.Thm_PI_SzCt_UnitaryGroupMassFormula_rowA
import Theorems.hex_02.hex_de.Thm_PI_WeylForKWork_DimensionInduction_count
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_8d.hex_8d.Thm_ReciprocityTheory_MultiplicativeHeights_BlockPoly_restrict
import Theorems.hex_a9.hex_54.Thm_ReciprocityTheory_PGsh_Up_MulStable_prod
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Base
open scoped Matrix SchwartzMap ContDiff
open MeasureTheory GroundTheory.Global GroundTheory.Global.IdeleGroup UpperTheory.V.Sd UpperTheory.V.Published
namespace UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness
set_option linter.unusedSectionVars false
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
abbrev Vr (F : Type) [Field F] [NumberField F] : Type := Fin 2 → UpperTheory.V.TR.Rinf F
def Xi (F : Type) [Field F] : Type := {ξ : Fin 2 → F // ξ ≠ 0}
instance : MeasurableSpace (Xi F) := ⊤
instance : MeasurableSingletonClass (Xi F) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
instance : Countable F := (Module.finBasis ℚ F).equivFun.toEquiv.injective.countable
instance : Countable (Xi F) := inferInstanceAs (Countable {ξ : Fin 2 → F // ξ ≠ 0})
abbrev Pp (F : Type) [Field F] [NumberField F] : Type := {r : ℝ // 0 < r} × normOneSubgroup F
def av (p : Pp F) : Ideles F := moduleSection (w0 F) p.1 * (p.2 : Ideles F)
def μS (F : Type) [Field F] [NumberField F] (S : Set {r : ℝ // 0 < r}) : Measure (Pp F × Xi F) :=
  ((posRealMeasure.restrict S).prod ((normOneMeasure F).restrict (normOneFundamentalDomain F))).prod
    Measure.count
def Mrow (g : GA F 2) (a : Ideles F) : GA F 2 := Matrix.GeneralLinearGroup.scalar (Fin 2) a * g
def Mcol (g : GA F 2) (a : Ideles F) : GA F 2 := g⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin 2) a⁻¹
def rowv (g : GA F 2) (a : Ideles F) (ξ : Fin 2 → F) : Fin 2 → Ad F :=
  rowA ξ ᵥ* ((Mrow g a : GA F 2) : Matrix (Fin 2) (Fin 2) (Ad F))
def colv (g : GA F 2) (a : Ideles F) (ξ : Fin 2 → F) : Fin 2 → Ad F :=
  ((Mcol g a : GA F 2) : Matrix (Fin 2) (Fin 2) (Ad F)) *ᵥ rowA ξ
open Classical in

def finRow (c : HeightOneSpectrum (𝓞 F) → ℕ) (y : Fin 2 → Ad F) : ℂ :=
  if ∀ w, Valued.v (pLoc F w (pFin F (y 0))) ≤ WithZero.exp (-(c w : ℤ)) ∧
      Valued.v (pLoc F w (pFin F (y 1)) - 1) ≤ WithZero.exp (-(c w : ℤ)) then 1 else 0
open Classical in

def finCol (c : HeightOneSpectrum (𝓞 F) → ℕ) (y : Fin 2 → Ad F) : ℂ :=
  if ∀ w, Valued.v (pLoc F w (pFin F (y 0))) ≤ WithZero.exp ((c w : ℤ) + dd w) ∧
      Valued.v (pLoc F w (pFin F (y 1))) ≤ WithZero.exp ((c w : ℤ) + dd w)
  then ((finiteAdelicChar F (pFin F (y 1)) : Circle) : ℂ) else 0
def vInf (y : Fin 2 → Ad F) : Vr F := fun i => UpperTheory.V.TR.pInf F (y i)
def kap1 (χ : HChar F) (c : HeightOneSpectrum (𝓞 F) → ℕ) (g : GA F 2) (q : Pp F × Xi F) : ℂ :=
  finRow c (rowv g (av q.1) q.2.1) * ((χ.1 (av q.1) : ℂˣ) : ℂ)⁻¹ * ((q.1.1 : ℝ) : ℂ)
def w1 (g : GA F 2) (q : Pp F × Xi F) : Vr F := vInf (rowv g (av q.1) q.2.1)
def kap2 (χ : HChar F) (c : HeightOneSpectrum (𝓞 F) → ℕ) (g : GA F 2) (q : Pp F × Xi F) : ℂ :=
  finCol c (colv g (av q.1) q.2.1) * ((χ.1 (av q.1) : ℂˣ) : ℂ)⁻¹ * ((q.1.1 : ℝ) : ℂ)⁻¹
def w2 (g : GA F 2) (q : Pp F × Xi F) : Vr F := vInf (colv g (av q.1) q.2.1)
def B1lin : Vr F →ₗ[ℝ] UpperTheory.V.TR.Lie F 2 →ₗ[ℝ] Vr F :=
  LinearMap.mk₂ ℝ (fun w x => w ᵥ* Matrix.of x)
    (fun w w' x => Matrix.add_vecMul _ _ _) (fun r w x => Matrix.smul_vecMul _ _ _)
    (fun w x x' => by exact Matrix.vecMul_add _ _ _)
    (fun r w x => by exact Matrix.vecMul_smul (R := ℝ) _ _ _)
def B2lin : Vr F →ₗ[ℝ] UpperTheory.V.TR.Lie F 2 →ₗ[ℝ] Vr F :=
  LinearMap.mk₂ ℝ (fun w z => Matrix.of z *ᵥ w)
    (fun w w' z => Matrix.mulVec_add _ _ _) (fun r w z => Matrix.mulVec_smul _ _ _)
    (fun w z z' => by exact Matrix.add_mulVec _ _ _)
    (fun r w z => by exact Matrix.smul_mulVec (R := ℝ) _ _ _)
def B1 : Vr F →L[ℝ] UpperTheory.V.TR.Lie F 2 →L[ℝ] Vr F :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ B1lin)
def B2 : Vr F →L[ℝ] UpperTheory.V.TR.Lie F 2 →L[ℝ] Vr F :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ B2lin)
def invL (x : UpperTheory.V.TR.Lie F 2) : UpperTheory.V.TR.Lie F 2 := UpperTheory.V.TR.toL (Matrix.of x)⁻¹
def dl (g : GA F 2) (x : UpperTheory.V.TR.Lie F 2) : ℝ := absD g * ∏ v, (Matrix.det (Matrix.of x)) v
end UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness



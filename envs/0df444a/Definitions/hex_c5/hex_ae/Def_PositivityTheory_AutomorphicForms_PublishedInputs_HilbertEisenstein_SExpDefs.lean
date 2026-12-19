-- Prove2me | Definitions.hex_c5.hex_ae.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_SExpDefs
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_SExpDefs
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T13:46:33.102605+00:00
-- url     : https://prove2.me/theorems/c5ae8b23-115b-5576-b042-5bf46c691ac7
-- title:
--   SExp Defs
-- statement:
--   Definitions and structural lemmas for SExp Defs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/SExpDefs.lean

import Definitions.hex_0c.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_SSmooth
import Definitions.hex_99.hex_0f.Def_GroundTheory_GlobalFields_TateThesis_AdelePoisson
import Definitions.hex_66.hex_71.Def_GroundTheory_GlobalFields_TateThesis_TateThetaDecay
import Theorems.hex_88.hex_19.Thm_Formalism_DegreeFormula_PPowSum_slice
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi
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
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_5d.hex_b5.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_A1_LeadAt_prod
import Theorems.hex_ba.hex_e7.Thm_Formalism_L2_Col_KernelArgumentHypothesisScalar_prod
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_c2.hex_ac.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_prod
import Theorems.hex_a8.hex_df.Thm_Formalism_L2_SG_Pf_BunEx_Unip_exp
import Theorems.hex_3e.hex_5c.Thm_Formalism_L2_SG_Pf_NormUnitsOrthogonality_NU_prod
import Theorems.hex_e5.hex_86.Thm_Formalism_L2_Th1_E_Tor_restrict
import Theorems.hex_f5.hex_cf.Thm_Formalism_L2_Th1_F_EndoZ_T_prod
import Theorems.hex_43.hex_07.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_HomG_prod
import Theorems.hex_a7.hex_10.Thm_Formalism_MainNotions_ColumnSystems_Pf_HomW_prod
import Theorems.hex_28.hex_36.Thm_Formalism_MainNotions_ColumnSystems_Pf_IsMono_prod
import Theorems.hex_78.hex_a5.Thm_Formalism_MainNotions_ColumnSystems_Pf_TCls_prod
import Theorems.hex_64.hex_c8.Thm_Formalism_MainNotions_ExistsIdealDenominator_PerI_prod
import Theorems.hex_3c.hex_75.Thm_Formalism_MainNotions_ExistsIdealDenominator_Per_prod
import Theorems.hex_ec.hex_bc.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_WeilData_scalar
import Theorems.hex_7b.hex_29.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_prod
import Theorems.hex_20.hex_5b.Thm_Formalism_MainNotions_LevelRaisingOperators_LogD_prod
import Theorems.hex_83.hex_d4.Thm_Formalism_MainNotions_PlaneGram_CostOK_prod
import Theorems.hex_30.hex_2c.Thm_Formalism_MainNotions_PlaneGram_Slope_prod
import Theorems.hex_a2.hex_0e.Thm_Formalism_MainNotions_Proposition5Numerics_CoefGe_prod
import Theorems.hex_a9.hex_3b.Thm_Formalism_MainNotions_flipOneThree_Pf_QB_CoefHom_prod
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_64.hex_dd.Thm_GlobalTheory_FlatNorm_Generates_restrict
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_b7.hex_b7.Thm_GlobalTheory_Published_DeRhamPotSemistable_pi
import Theorems.hex_93.hex_95.Thm_GlobalTheory_QBox_SV_prod
import Theorems.hex_2f.hex_dd.Thm_GlobalTheory_QCoh_IsFlatOver_restrict
import Theorems.hex_49.hex_31.Thm_GlobalTheory_SmallExtLift_Rel_slice
import Theorems.hex_42.hex_8c.Thm_GlobalTheory_ThetaAlgebraic_Gen_prod
import Theorems.hex_a0.hex_33.Thm_GlobalTheory_ThetaConj_ProdLin_Rel_prod
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_db.hex_bd.Thm_GlobalTheory_Toroidal_IsMonomial_tau
import Theorems.hex_5a.hex_24.Thm_GlobalTheory_TripleGlue_DensePart_restrict
import Theorems.hex_ac.hex_b8.Thm_GlobalTheory_UT_PhiOrder_Rep_prod
import Theorems.hex_ba.hex_13.Thm_GlobalTheory_VB_IsVB_restrict
import Theorems.hex_6b.hex_d5.Thm_GlobalTheory_WeilMul_CommV_restrict
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_5e.hex_ab.Thm_P2M_Formalism_BasicNotions_Examples__NZ_IsZPow_prod_eef26cbcc0b2
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar
import Theorems.hex_f4.hex_c9.Thm_PI_QmIndepW_scalar
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_8d.hex_8d.Thm_ReciprocityTheory_MultiplicativeHeights_BlockPoly_restrict
import Theorems.hex_a9.hex_54.Thm_ReciprocityTheory_PGsh_Up_MulStable_prod
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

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
open scoped Matrix
open MeasureTheory GroundTheory.Global GroundTheory.Global.IdeleGroup UpperTheory.V.Sd UpperTheory.V.Published
namespace UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
def gPt (x : UpperTheory.V.TR.Rinf F) (y : (UpperTheory.V.TR.Rinf F)ˣ) (yf : (Af F)ˣ) : GA F 2 :=
  UpperTheory.V.TR.infGL F 2 (aff y x) * finGL F 2 (aff yf 0)
def yAd (y : (UpperTheory.V.TR.Rinf F)ˣ) (yf : (Af F)ˣ) : Ad F :=
  ((UpperTheory.V.TR.infId F y * finId F yf : (Ad F)ˣ) : Ad F)
def tau (t : {r : ℝ // 0 < r}) (u : normOneSubgroup F) : IdeleGroup F :=
  moduleSection (w0 F) t * (u : IdeleGroup F)
def wt (ω : HChar F) (t : {r : ℝ // 0 < r}) (u : normOneSubgroup F) : ℂ :=
  ((ω.1 (tau t u) : ℂˣ) : ℂ)⁻¹ * ((t : ℝ) : ℂ)
variable (F) in

abbrev muE : Measure ({r : ℝ // 0 < r} × normOneSubgroup F) :=
  posRealMeasure.prod ((normOneMeasure F).restrict (normOneFundamentalDomain F))
def zeroRow (c : HeightOneSpectrum (𝓞 F) → ℕ) (τ : IdeleGroup F) : ℂ :=
  ∑' b : Fˣ, Phi c ![0, (τ : Ad F) * algebraMap F (Ad F) (b : F)]
def slice (c : HeightOneSpectrum (𝓞 F) → ℕ) (A : Ad F) (B : Ad F) : ℂ := Phi c ![A, B]
def kern (c : HeightOneSpectrum (𝓞 F) → ℕ) (Y : Ad F) (τ : IdeleGroup F) (ξ : F) : ℂ :=
  ((ideleModule F τ : ℝ)⁻¹ : ℂ) *
    adelicFourier F (slice c ((τ : Ad F) * Y)) (τ⁻¹ • algebraMap F (Ad F) ξ)
def coefK (c : HeightOneSpectrum (𝓞 F) → ℕ) (Y : Ad F) (τ : IdeleGroup F) (ξ : F) : ℂ :=
  ∑' a : Fˣ, kern c Y (τ * diagonal F a) ξ
def ex (ξ : F) (x : UpperTheory.V.TR.Rinf F) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ∑ v, (reAt v ξ : ℂ) * (x v : ℂ))
open Classical in

def kernF (c : HeightOneSpectrum (𝓞 F) → ℕ) (A Z : Ad F) : ℂ :=
  (∏ v, (((UpperTheory.V.TR.pInf F A v : ℂ) + (UpperTheory.V.TR.pInf F Z v : ℂ)) *
      Complex.exp (-(Real.pi : ℂ) * ((UpperTheory.V.TR.pInf F A v : ℂ) ^ 2 + (UpperTheory.V.TR.pInf F Z v : ℂ) ^ 2)))) *
    if (∀ w, Valued.v (pLoc F w (pFin F A)) ≤ WithZero.exp (-(c w : ℤ))) ∧
        (∀ w, Valued.v (pLoc F w (pFin F Z)) ≤ WithZero.exp ((c w : ℤ) + dd w))
    then ((finiteAdelicChar F (pFin F Z) : Circle) : ℂ) else 0
def divS (ω : HChar F) (c : HeightOneSpectrum (𝓞 F) → ℕ) (𝔪 : Ideal (𝓞 F)) : ℂ :=
  ∑ᶠ 𝔯 ∈ {𝔯 | 𝔯 ∣ 𝔪}, chiI ω c 𝔯
def SKern : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (c : HeightOneSpectrum (𝓞 F) → ℕ),
  {w | c w ≠ 0}.Finite → ∃ κ : ℂ, κ ≠ 0 ∧ ∀ A Z : Ad F, adelicFourier F (slice c A) Z = κ * kernF c A Z
def SFin : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (ω : HChar F) (c : HeightOneSpectrum (𝓞 F) → ℕ),
  Hyp ω c → {w | c w ≠ 0}.Finite
def SZero : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (ω : HChar F) (c : HeightOneSpectrum (𝓞 F) → ℕ),
  Hyp ω c → Integrable (fun p : {r : ℝ // 0 < r} × normOneSubgroup F => zeroRow c (tau p.1 p.2) * wt ω p.1 p.2) (muE F)
def SPoint : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (ω : HChar F) (c : HeightOneSpectrum (𝓞 F) → ℕ),
  Hyp ω c → ∀ (x : UpperTheory.V.TR.Rinf F) (y : (UpperTheory.V.TR.Rinf F)ˣ), (∀ v, 0 < y.val v) → ∀ (yf : (Af F)ˣ) (τ : IdeleGroup F),
    thetaS (Phi c) (Matrix.GeneralLinearGroup.scalar (Fin 2) τ * gPt x y yf) =
      zeroRow c τ + coefK c (yAd y yf) τ 0 + ∑' ξ : Fˣ, ex (ξ : F) x * coefK c (yAd y yf) τ ξ
def SNull : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (ω : HChar F) (c : HeightOneSpectrum (𝓞 F) → ℕ),
  Hyp ω c → ∀ (y : (UpperTheory.V.TR.Rinf F)ˣ) (yf : (Af F)ˣ) (t : {r : ℝ // 0 < r}),
    IntegrableOn (fun u => coefK c (yAd y yf) (tau t u) 0 * ((ω.1 (tau t u) : ℂˣ) : ℂ)⁻¹) (normOneFundamentalDomain F)
      (normOneMeasure F) →
    ∫ u in normOneFundamentalDomain F, coefK c (yAd y yf) (tau t u) 0 * ((ω.1 (tau t u) : ℂˣ) : ℂ)⁻¹ ∂normOneMeasure F = 0
def SAbs : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (ω : HChar F) (c : HeightOneSpectrum (𝓞 F) → ℕ),
  Hyp ω c → ∀ (y : (UpperTheory.V.TR.Rinf F)ˣ), (∀ v, 0 < y.val v) → ∀ yf : (Af F)ˣ,
    (∀ ξ : F, AEStronglyMeasurable (fun p : {r : ℝ // 0 < r} × normOneSubgroup F => coefK c (yAd y yf) (tau p.1 p.2) ξ) (muE F)) ∧
    (∀ p : {r : ℝ // 0 < r} × normOneSubgroup F, Summable fun ξ : Fˣ => ‖coefK c (yAd y yf) (tau p.1 p.2) ξ‖) ∧
    Integrable (fun p : {r : ℝ // 0 < r} × normOneSubgroup F =>
      (∑' ξ : Fˣ, ‖coefK c (yAd y yf) (tau p.1 p.2) ξ‖) * (p.1 : ℝ)) (muE F)
def SUnfold : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (ω : HChar F) (c : HeightOneSpectrum (𝓞 F) → ℕ),
  Hyp ω c → ∀ (Y : Ad F) (ξ : F),
    Integrable (fun τ : IdeleGroup F => kern c Y τ ξ * ((ω.1 τ : ℂˣ) : ℂ)⁻¹ * ((ideleModule F τ : ℝ) : ℂ)) (ideleMeasure F) →
    ∫ p, coefK c Y (tau p.1 p.2) ξ * wt ω p.1 p.2 ∂(muE F) =
      ∫ τ, kern c Y τ ξ * ((ω.1 τ : ℂˣ) : ℂ)⁻¹ * ((ideleModule F τ : ℝ) : ℂ) ∂ideleMeasure F
def SLocal : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (ω : HChar F) (c : HeightOneSpectrum (𝓞 F) → ℕ),
  Hyp ω c → ∃ C₀ : ℂ, C₀ ≠ 0 ∧ ∀ (y : (UpperTheory.V.TR.Rinf F)ˣ), (∀ v, 0 < y.val v) → ∀ (yf : (Af F)ˣ) (ξ : Fˣ),
    Integrable (fun τ : IdeleGroup F => kern c (yAd y yf) τ ξ * ((ω.1 τ : ℂˣ) : ℂ)⁻¹ * ((ideleModule F τ : ℝ) : ℂ))
      (ideleMeasure F) ∧
    ∫ τ, kern c (yAd y yf) τ ξ * ((ω.1 τ : ℂˣ) : ℂ)⁻¹ * ((ideleModule F τ : ℝ) : ℂ) ∂ideleMeasure F =
      C₀ * if ∀ v, 0 < reAt v (ξ : F) then
        coefAt (divS ω c) (algebraMap F (Af F) (ξ : F) * (yf : Af F)) *
          Complex.exp (-(2 * Real.pi : ℂ) * ∑ v, (reAt v (ξ : F) : ℂ) * (y.val v : ℂ))
      else 0
end UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein



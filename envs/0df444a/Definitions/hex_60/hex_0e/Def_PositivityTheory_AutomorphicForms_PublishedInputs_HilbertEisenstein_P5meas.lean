-- Prove2me | Definitions.hex_60.hex_0e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_P5meas
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_P5meas
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T14:27:19.034089+00:00
-- url     : https://prove2.me/theorems/600e2582-e22d-5b31-8286-224fcde03f15
-- title:
--   P5meas
-- statement:
--   Definitions and structural lemmas for P5meas, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/P5meas.lean

import Definitions.hex_c5.hex_ae.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_SExpDefs
import Definitions.hex_19.hex_f1.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsInfinite
import Definitions.hex_de.hex_84.Def_GroundTheory_GlobalFields_TateThesis_GaussianSchwartz
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Theorems.hex_88.hex_19.Thm_Formalism_DegreeFormula_PPowSum_slice
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a8.hex_df.Thm_Formalism_L2_SG_Pf_BunEx_Unip_exp
import Theorems.hex_0a.hex_38.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpUniqGlue_theta
import Theorems.hex_11.hex_33.Thm_GlobalTheory_DoubleCosetComm_InDC_theta
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta
import Theorems.hex_49.hex_31.Thm_GlobalTheory_SmallExtLift_Rel_slice
import Theorems.hex_db.hex_bd.Thm_GlobalTheory_Toroidal_IsMonomial_tau
import Theorems.hex_2b.hex_a4.Thm_GlobalTheory_ZJ_TestNorm_IsLift_theta
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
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
open scoped Matrix SchwartzMap
open MeasureTheory GroundTheory.Global GroundTheory.Global.IdeleGroup UpperTheory.V.Sd UpperTheory.V.Published
open NumberField.mixedEmbedding
open scoped Classical nonZeroDivisors
namespace UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.L5
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
variable (F) in

def wpoly (x : mixedSpace F) : ℂ :=
  ∏ v : InfinitePlace F, (1 + ((x.1 ⟨v, IsTotallyReal.isReal v⟩ : ℝ) : ℂ) ^ 2)
variable (F) in

def phi1 : 𝓢(mixedSpace F, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (wpoly F)
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (mixedToEuclidean F)
      (gaussianSchwartz (euclidean.mixedSpace F)))
variable (F) in

def H1 : Ad F → ℂ := schwartzBruhatTensor (phi1 F) (cosetIndicator 1 0)
def condZ (c : HeightOneSpectrum (𝓞 F) → ℕ) (Z : Ad F) : Prop :=
  ∀ w, Valued.v (pLoc F w (pFin F Z)) ≤ WithZero.exp ((c w : ℤ) + dd w)
def theta (G : Ad F → ℂ) (b : IdeleGroup F) : ℝ := ∑' ξ : Fˣ, ‖G (b • algebraMap F (Ad F) (ξ : F))‖
def gB (t : {r : ℝ // 0 < r}) : ℝ := if 1 ≤ (t : ℝ) then (t : ℝ)⁻¹ else (t : ℝ)
end UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.L5
namespace UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein
open L5
def P5dom : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F],
  H1 F ∈ schwartzBruhat F ∧ (∀ x : Ad F, H1 F x = ((‖H1 F x‖ : ℝ) : ℂ)) ∧
    ∀ (c : HeightOneSpectrum (𝓞 F) → ℕ) (A Z Z' : Ad F), Z'.1 = Z.1 →
      (condZ c Z → Z'.2 ∈ idealFiniteAdeles (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ)) →
      ‖kernF c A Z‖ ≤ ‖H1 F A‖ * ‖H1 F Z'‖
def P5mu : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (c : HeightOneSpectrum (𝓞 F) → ℕ),
  {w | c w ≠ 0}.Finite → ∃ μ : IdeleGroup F, (∀ Z : Ad F, (μ • Z).1 = Z.1) ∧
    ∀ Z : Ad F, condZ c Z → (μ • Z).2 ∈ idealFiniteAdeles (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
def P5meas : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (c : HeightOneSpectrum (𝓞 F) → ℕ) (κ : ℂ),
  (∀ A Z : Ad F, adelicFourier F (slice c A) Z = κ * kernF c A Z) → ∀ (Y : Ad F) (ξ : F),
    Measurable fun p : {r : ℝ // 0 < r} × normOneSubgroup F => coefK c Y (tau p.1 p.2) ξ
end UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein



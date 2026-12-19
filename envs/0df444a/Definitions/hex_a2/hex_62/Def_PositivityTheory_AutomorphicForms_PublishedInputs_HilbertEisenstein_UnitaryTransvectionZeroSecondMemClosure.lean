-- Prove2me | Definitions.hex_a2.hex_62.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_UnitaryTransvectionZeroSecondMemClosure
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_UnitaryTransvectionZeroSecondMemClosure
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T14:23:43.827838+00:00
-- url     : https://prove2.me/theorems/a2627c40-21ea-501e-95d4-d3cbb7e1e041
-- title:
--   Unitary Transvection Zero Second Mem Closure
-- statement:
--   Definitions and structural lemmas for Unitary Transvection Zero Second Mem Closure, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/UnitaryTransvectionZeroSecondMemClosure.lean

import Definitions.hex_c5.hex_ae.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_SExpDefs
import Definitions.hex_66.hex_71.Def_GroundTheory_GlobalFields_TateThesis_TateThetaDecay
import Definitions.hex_54.hex_8d.Def_GroundTheory_GlobalFields_TateThesis_TateTheta
import Definitions.hex_99.hex_0f.Def_GroundTheory_GlobalFields_TateThesis_AdelePoisson
import Definitions.hex_19.hex_f1.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsInfinite
import Definitions.hex_04.hex_2c.Def_GroundTheory_GlobalFields_IdeleGroups_ClassGroup
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_5c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenIdeleSubgroupContainsCongruenceUnits
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1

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
open scoped Matrix SchwartzMap nonZeroDivisors Classical FourierTransform
open MeasureTheory GroundTheory.Global GroundTheory.Global.IdeleGroup UpperTheory.V.Sd UpperTheory.V.Published NumberField.mixedEmbedding
namespace UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.L2
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
def Nc (c : HeightOneSpectrum (𝓞 F) → ℕ) : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
  ∏ᶠ w, primeIdealUnit w ^ (c w : ℤ)
def gfin (c : HeightOneSpectrum (𝓞 F) → ℕ) : Af F → ℂ := cosetIndicator (Nc c) 1
def oddPoly (x : mixedSpace F) : ℂ := ∏ w : {w : InfinitePlace F // InfinitePlace.IsReal w}, (Complex.I * ((x.1 w : ℝ) : ℂ))
variable (F) in

def oddSchwartz : 𝓢(mixedSpace F, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ oddPoly
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (mixedToEuclidean F)
      (gaussianSchwartz (euclidean.mixedSpace F)))
instance isEmpty_complexPlaces : IsEmpty {w : InfinitePlace F // w.IsComplex} :=
  ⟨fun w => (InfinitePlace.not_isComplex_iff_isReal.2 (IsTotallyReal.isReal w.1)) w.2⟩
def f0 (c : HeightOneSpectrum (𝓞 F) → ℕ) (B : Ad F) : ℂ := Phi c ![0, B]
end UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.L2
namespace UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein
end UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein



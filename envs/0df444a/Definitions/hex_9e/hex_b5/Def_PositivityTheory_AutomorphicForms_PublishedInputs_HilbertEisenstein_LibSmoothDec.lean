-- Prove2me | Definitions.hex_9e.hex_b5.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_LibSmoothDec
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_LibSmoothDec
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T16:24:14.106486+00:00
-- url     : https://prove2.me/theorems/9eb5ab60-2e41-53dc-8b65-f5dfaf4241dd
-- title:
--   Lib Smooth Dec
-- statement:
--   Definitions and structural lemmas for Lib Smooth Dec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/LibSmoothDec.lean

import Definitions.hex_36.hex_76.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_ContDiffOnOfContDiffAtOne
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_a9.hex_50.Thm_Formalism_FourierDecayAlt_P_Fr5_w1
import Theorems.hex_84.hex_1d.Thm_Formalism_FourierDecayAlt_P_Fr5_w2
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_f7.hex_b8.Thm_Formalism_L2_Ker_Nbr_count
import Theorems.hex_b2.hex_5f.Thm_Formalism_L2_SG_Pf_Cnt_StabilizerQuotient_count
import Theorems.hex_23.hex_78.Thm_Formalism_L2_Th1_F_EvenThetaIsogeny_count
import Theorems.hex_c5.hex_b8.Thm_Formalism_LFunctionChainParameters_LatticeToWeightTransfer_Model_count
import Theorems.hex_03.hex_43.Thm_Formalism_NormUnitaryCountingLemmas_WeightCompositions_count
import Theorems.hex_02.hex_de.Thm_PI_WeylForKWork_DimensionInduction_count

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
open scoped Matrix SchwartzMap ContDiff Topology
open MeasureTheory GroundTheory.Global GroundTheory.Global.IdeleGroup UpperTheory.V.Sd UpperTheory.V.Published
namespace UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness
section General
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
end General
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
def Dc (g : GA F 2) (x : UpperTheory.V.TR.Lie F 2) : ℂ := ((dl g x ^ ((1 : ℝ) / 2) : ℝ) : ℂ)
def Ac (g : GA F 2) (x : UpperTheory.V.TR.Lie F 2) : ℂ := (((dl g x)⁻¹ : ℝ) : ℂ)
def Sr (χ : HChar F) (c : HeightOneSpectrum (𝓞 F) → ℕ) (g : GA F 2) (p : Pp F) (x : UpperTheory.V.TR.Lie F 2) : ℂ :=
  ∫ ξ, kap1 χ c g (p, ξ) * archS F (B1 (w1 g (p, ξ)) x) ∂(Measure.count : Measure (Xi F))
def Rc (χ : HChar F) (c : HeightOneSpectrum (𝓞 F) → ℕ) (g : GA F 2) (p : Pp F) (z : UpperTheory.V.TR.Lie F 2) : ℂ :=
  ∫ ξ, kap2 χ c g (p, ξ) * archS F (B2 (w2 g (p, ξ)) z) ∂(Measure.count : Measure (Xi F))
end UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness
namespace UpperTheory.HilbertEisensteinWeightOne
end UpperTheory.HilbertEisensteinWeightOne



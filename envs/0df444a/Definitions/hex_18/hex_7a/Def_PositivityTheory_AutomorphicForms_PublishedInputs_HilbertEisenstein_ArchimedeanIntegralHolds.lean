-- Prove2me | Definitions.hex_18.hex_7a.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_ArchimedeanIntegralHolds
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_ArchimedeanIntegralHolds
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T14:53:28.264973+00:00
-- url     : https://prove2.me/theorems/187af57e-49cc-52f6-ab3b-58cbe22c7e08
-- title:
--   Archimedean Integral Holds
-- statement:
--   Definitions and structural lemmas for Archimedean Integral Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/ArchimedeanIntegralHolds.lean

import Definitions.hex_3e.hex_cf.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_ArchInt
import Definitions.hex_28.hex_c9.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsArch
import Definitions.hex_87.hex_5c.Def_GroundTheory_GlobalFields_TateThesis_HeckeCharRayClass
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_a8.hex_df.Thm_Formalism_L2_SG_Pf_BunEx_Unip_exp
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_b7.hex_b7.Thm_GlobalTheory_Published_DeRhamPotSemistable_pi
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Set Filter
open GroundTheory.Global GroundTheory.Global.IdeleGroup InfinitePlace InfinitePlace.Completion Formalism.L2.Host UpperTheory.V.Sd
namespace UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.LocalArchimedeanIntegral
def phiP (y M : ℝ) (x : ℝ) : ℝ := x * y - M / x
def psiP (y M : ℝ) (x : ℝ) : ℝ := M / y / x
def kR (y ξ : ℝ) (x : ℝ) : ℝ := (y + ξ / x ^ 2) * Real.exp (-Real.pi * ((x * y) ^ 2 + (ξ / x) ^ 2))
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
def rv (v : InfinitePlace F) (z : v.Completion) : ℝ := ringEquivRealOfIsReal (IsTotallyReal.isReal v) z
def gv (ω : HChar F) (y : (UpperTheory.V.TR.Rinf F)ˣ) (ξ : F) (v : InfinitePlace F) (u : (v.Completion)ˣ) : ℂ :=
  ((((rv v u * y.val v + (rv v u)⁻¹ * reAt v ξ : ℝ)) : ℂ) *
    Complex.exp (-(Real.pi : ℂ) * (((rv v u * y.val v) ^ 2 + ((rv v u)⁻¹ * reAt v ξ) ^ 2 : ℝ) : ℂ))) *
      ((ω.locInf v u : ℂˣ) : ℂ)⁻¹
end UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.LocalArchimedeanIntegral
namespace UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein
open LocalArchimedeanIntegral L4
end UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein



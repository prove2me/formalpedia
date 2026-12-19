-- Prove2me | solution 1 for UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.L7.coefK_mul_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T15:29:46.010078+00:00
-- url     : https://prove2.me/submissions/6003fbb2-e6e6-475d-b53c-84b183388bb0

import Definitions.hex_c5.hex_ae.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_SExpDefs
import Definitions.hex_e9.hex_5b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_IdeleModuleFiniteEmbeddingUnit
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_1c.hex_00.Thm_Formalism_HermitianLattices_Ext_L3_BoxSum_tsum_eq
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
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
open scoped Matrix
open MeasureTheory GroundTheory.Global GroundTheory.Global.IdeleGroup UpperTheory.V.Sd UpperTheory.V.Published
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein
open UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.L7
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
namespace UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.L7
theorem _root_.solution (c : HeightOneSpectrum (𝓞 F) → ℕ) (Y : Ad F) (τ : IdeleGroup F) (δ : Fˣ) (ξ : F) :
    coefK c Y (τ * diagonal F δ) ξ = coefK c Y τ ξ := by
  unfold coefK
  have := (Equiv.mulLeft δ).tsum_eq (fun a => kern c Y (τ * diagonal F a) ξ)
  rw [← this]
  refine tsum_congr fun a => ?_
  rw [Equiv.coe_mulLeft, map_mul, mul_assoc]
end UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.L7

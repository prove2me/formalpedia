-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.R2.Ff.moveE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T03:52:51.709569+00:00
-- url     : https://prove2.me/submissions/57d20d7e-a20b-4e48-9ec7-64badb148dfe

import Definitions.hex_c2.hex_74.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ThetaBounds_CurveE
import Definitions.hex_d5.hex_68.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ThetaBounds_OpsFock
import Definitions.hex_7c.hex_e9.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ThetaBounds_Mov
import Definitions.hex_58.hex_d0.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ThetaBounds_MoveE
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_68.hex_15.Thm_Formalism_L2_Col_CoordAt_sub_mem
import Theorems.hex_c5.hex_db.Thm_Formalism_L2_SG_Pf_RedBasicsPf_smul_mem
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_0a.hex_bb.Thm_GlobalTheory_DeRham_IsLieImage_sub_mem
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_d8.hex_5f.Thm_GlobalTheory_SplitPlace_smul_mem
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_21.hex_80.Thm_UpperTheory_ConvolutionTheory_R2_Ff_curveE
import Theorems.hex_ec.hex_75.Thm_UpperTheory_ConvolutionTheory_R2_Ff_mov
import Theorems.hex_69.hex_4f.Thm_UpperTheory_ConvolutionTheory_R2_Ff_opsFock


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.Ff
open scoped Classical
namespace UpperTheory.ConvolutionTheory.R2.Ff
theorem _root_.solution :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsTotallyReal F] [IsTotallyComplex E] (D : Dat F E) (O : Fo.Ops F) (W : Weil D) (M : Meas F) (π : TR.CuspSub F 2), Fo.MoveE O W M π := by
  intro F E _ _ _ _ _ _ _ D O W M π f hf φ hφ w h
  obtain ⟨G, c, hc, hG, hd⟩ := curveE F E D O W w
  have hx := fun i ψ hψ => (opsFock F E D O w i ψ hψ).1
  have he : O.e D.δ w φ ∈ Fock D.δ :=
    Submodule.smul_mem _ _ (sub_mem (sub_mem (hx _ _ (hx _ _ hφ)) (Submodule.smul_mem _ _ (hx _ _ (hx _ _ hφ)))) (hx _ _ (hx _ _ hφ)))
  exact congrFun (mov F E D W M π f hf φ hφ _ he G c _ hc hG (hd φ)) h
end UpperTheory.ConvolutionTheory.R2.Ff

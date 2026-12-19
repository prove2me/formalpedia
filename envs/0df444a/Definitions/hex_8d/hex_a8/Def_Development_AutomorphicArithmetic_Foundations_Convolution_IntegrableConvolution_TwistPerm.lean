-- Prove2me | Definitions.hex_8d.hex_a8.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TwistPerm
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TwistPerm
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T02:04:33.592476+00:00
-- url     : https://prove2.me/theorems/8da858a6-c223-5867-8ad2-ee6a1adacf27
-- title:
--   Twist Perm
-- statement:
--   Definitions and structural lemmas for Twist Perm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/IntegrableConvolution/TwistPerm.lean

import Mathlib
import Definitions.hex_dc.hex_0d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TensFactor
import Definitions.hex_ab.hex_50.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_ArchBasic
import Definitions.hex_40.hex_b4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_GlueBasic
import Definitions.hex_74.hex_7a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_EigBasic
import Definitions.hex_ac.hex_19.Def_Development_AutomorphicArithmetic_AdelicQuotients_AdeleGaloisActionBaseChangeCompat
import Definitions.hex_9b.hex_52.Def_Development_AutomorphicArithmetic_AdelicQuotients_CentralSectionBaseChange
import Definitions.hex_c9.hex_b8.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_CharacterColumnKernelsOfBlockChiCOfBlockChiOne
import Definitions.hex_1e.hex_40.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_TwUnitary
import Definitions.hex_c7.hex_2c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_LocEmb
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_2f.hex_f6.Thm_GroundTheory_Automorphic_HarishChandra_TopClose_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum
open GroundTheory.Global GroundTheory.Global.SemiLocal PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C
namespace UpperTheory.ConvolutionTheory.L1
section TwB
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def lp {n : ℕ} {v : Pl F} (Z : GL (Fin n) (CompletionsOver E v)) (l : List (PlacesOver E v)) :
    AdelicGLn.FiniteAdelicGL E n :=
  (l.map fun u => AdelicGLn.localEmbedding u.1 (GM.cmp u Z)).prod
def P2M_TwistPerm_pt {n : ℕ} {v : Pl F} (Z : GL (Fin n) (CompletionsOver E v)) : AdelicGLn.FiniteAdelicGL E n :=
  lp Z Finset.univ.toList
section Types
variable {σ : E ≃ₐ[F] E} {n : ℕ} {q : Pl F} {w₀ : PlacesOver E q}
variable (μ : Measure (normOneGL E n)) [μ.IsHaarMeasure]
def chiT (T : Ty σ n q w₀) (v : Pl F) (Z : GL (Fin n) (CompletionsOver E v)) : ℂ :=
  ∏ᶠ u : PlacesOver E v, T.χ u.1 (GM.cmp u Z)
end Types
section Commute
variable {σ : E ≃ₐ[F] E} {n : ℕ} {q : Pl F} {w₀ : PlacesOver E q}
end Commute
end TwB
end UpperTheory.ConvolutionTheory.L1



-- Prove2me | Definitions.hex_e1.hex_09.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_MomKill
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_MomKill
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-19T01:16:11.298581+00:00
-- url     : https://prove2.me/theorems/e1098ab4-ac71-5802-a93b-072509faf8b8
-- title:
--   Mom Kill
-- statement:
--   Definitions and structural lemmas for Mom Kill, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SplitEigenfunctions/MomKill.lean

import Definitions.hex_7f.hex_ca.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_ThetaLiftEqAnisotropicPart
import Definitions.hex_57.hex_3b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianProducts_ExistsRowSec
import Definitions.hex_63.hex_35.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianProducts_MomChar
import Definitions.hex_26.hex_1d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianProducts_CharZero
import Definitions.hex_37.hex_5e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianProducts_ProdExt
import Definitions.hex_16.hex_b0.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianProducts_GaussSchwartz
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_06.hex_96.Thm_Formalism_FourierDecayAlt_P_MAx1_ec
import Theorems.hex_42.hex_be.Thm_Formalism_FourierDecayAlt_P_Mx2_ec
import Theorems.hex_38.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx4_ec
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1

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
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.Ff UpperTheory.ConvolutionTheory.RankTwoDescent UpperTheory.ConvolutionTheory.R2.G
open scoped Classical
section
variable (F : Type) [Field F] [NumberField F] [IsTotallyReal F]
noncomputable def xc (v : V4 F) : Fin 4 × InfinitePlace F → ℝ := fun p => TR.pInf F (v p.1) p.2
noncomputable def ec (y : (Fin 4 × InfinitePlace F → ℝ) × (Fin 4 → FiniteAdeleRing (𝓞 F) F)) :
    V4 F :=
  fun i => ((TR.infEq F (fun w => y.1 (i, w)), y.2 i) : InfiniteAdeleRing F × FiniteAdeleRing (𝓞 F) F)
end



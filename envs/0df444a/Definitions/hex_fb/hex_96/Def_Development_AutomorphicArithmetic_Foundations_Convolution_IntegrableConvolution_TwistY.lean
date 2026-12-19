-- Prove2me | Definitions.hex_fb.hex_96.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TwistY
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TwistY
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T02:33:53.671205+00:00
-- url     : https://prove2.me/theorems/fb96ba7e-9b78-5dcb-be89-1afae5233f2f
-- title:
--   Twist Y
-- statement:
--   Definitions and structural lemmas for Twist Y, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/IntegrableConvolution/TwistY.lean

import Mathlib
import Definitions.hex_dc.hex_0d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TensFactor
import Definitions.hex_90.hex_fe.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TwTrace
import Definitions.hex_cf.hex_80.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_JointEx
import Definitions.hex_8d.hex_a8.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TwistPerm
import Definitions.hex_51.hex_51.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_RestScalar
import Definitions.hex_4b.hex_ba.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_SphRank
import Definitions.hex_a3.hex_a9.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TensOp
import Definitions.hex_08.hex_87.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_IntPow
import Definitions.hex_b0.hex_20.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_FinSplit
import Definitions.hex_22.hex_97.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_SplitLoc
import Definitions.hex_ab.hex_50.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_ArchBasic
import Definitions.hex_40.hex_b4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_GlueBasic
import Definitions.hex_b5.hex_48.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_TwistUnitary
import Definitions.hex_43.hex_07.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TwistYA
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen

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
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.CuspidalSpectrum GroundTheory.Global GroundTheory.Global.SemiLocal
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C
open scoped ComplexConjugate InnerProductSpace Classical
namespace UpperTheory.ConvolutionTheory.L1.TY
section Hil
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
end Hil
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E ≃ₐ[F] E} {n m : ℕ} {q : Pl F} {w₀ : PlacesOver E q}
def gen {P : Finset (Pl F)} (s : Fin (m + 1) → archGroup F n →* archGroup E n)
    (w : ∀ p : P, Fin (m + 1) ≃ PlacesOver E p.1) (i : Fin (m + 1)) :
    archGroup F n ⊕ (Σ p : P, GL (Fin n) (p.1.adicCompletion F)) → normOneGL E n
  | .inl g => archP E n (s i g)
  | .inr x => MultiplicityOne.finProj E n (AdelicGLn.localEmbedding (w x.1 i).1 (mapGL n (completionMap x.1.1 (w x.1 i).1) x.2))
end UpperTheory.ConvolutionTheory.L1.TY



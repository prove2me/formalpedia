-- Prove2me | Definitions.hex_ff.hex_8f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianProducts_HatFock
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianProducts_HatFock
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-19T01:00:03.08124+00:00
-- url     : https://prove2.me/theorems/ff8f1f52-4035-505f-930d-e88750076aa1
-- title:
--   Hat Fock
-- statement:
--   Definitions and structural lemmas for Hat Fock, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/GaussianProducts/HatFock.lean

import Definitions.hex_57.hex_3b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianProducts_ExistsRowSec
import Definitions.hex_71.hex_3e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianProducts_HermAdel
import Definitions.hex_7b.hex_af.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianProducts_FinHat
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
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.G
open scoped Classical ENNReal nonZeroDivisors
noncomputable section
namespace UpperTheory.ConvolutionTheory.R2.G.FockHat
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
def Ind (m : V4 F → ℂ) : Prop := ∀ v s, m (Function.update v 1 s) = m v
def mon (e : InfinitePlace F → ℕ) (s : A F) : ℂ := ∏ w, ((TR.pInf F s w : ℝ) : ℂ) ^ e w
def gE (s : A F) : ℂ := Complex.exp (-(Real.pi : ℂ) * ((∑ w, TR.pInf F s w ^ 2 : ℝ) : ℂ))
def gR (δ : F) (v : V4 F) : ℂ :=
  Complex.exp (-(Real.pi : ℂ) * ((∑ w, TR.pInf F (v 0 ^ 2 + 2 * (v 2 ^ 2 - rt δ * v 3 ^ 2)) w : ℝ) : ℂ))
def Good (δ : F) (χ : V4 F → ℂ) : Prop :=
  (∀ v, Integrable (fun s => χ (Function.update v 1 s) * ψ (-(s * v 1))) (adeleMeasure F)) ∧
    hat χ ∈ FockFn δ
end UpperTheory.ConvolutionTheory.R2.G.FockHat
end



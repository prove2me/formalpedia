-- Prove2me | Definitions.hex_83.hex_d5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianProducts_HatInv
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianProducts_HatInv
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-19T00:46:11.316598+00:00
-- url     : https://prove2.me/theorems/83d585c3-1f28-5759-951c-69b599c2d7c6
-- title:
--   Hat Inv
-- statement:
--   Definitions and structural lemmas for Hat Inv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/GaussianProducts/HatInv.lean

import Definitions.hex_57.hex_3b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianProducts_ExistsRowSec
import Definitions.hex_e4.hex_d8.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ThetaReindexing_HatMem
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
namespace UpperTheory.ConvolutionTheory.R2.G.FourierHatInvariance
variable {F : Type} [Field F] [NumberField F]
def eS : Fin 4 ≃ Fin 3 ⊕ Fin 1 where
  toFun := ![.inl 0, .inr 0, .inl 1, .inl 2]
  invFun := Sum.elim ![0, 2, 3] fun _ => 1
  left_inv := by
    intro i
    fin_cases i <;> rfl
  right_inv := by
    rintro (i | i)
    · fin_cases i <;> rfl
    · fin_cases i; rfl
end UpperTheory.ConvolutionTheory.R2.G.FourierHatInvariance



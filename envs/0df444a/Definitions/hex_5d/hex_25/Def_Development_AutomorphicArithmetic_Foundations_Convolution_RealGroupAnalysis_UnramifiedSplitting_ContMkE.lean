-- Prove2me | Definitions.hex_5d.hex_25.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnramifiedSplitting_ContMkE
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnramifiedSplitting_ContMkE
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-19T00:46:15.296651+00:00
-- url     : https://prove2.me/theorems/5d25798f-e612-597c-99a1-5401905ca1a5
-- title:
--   Cont Mk E
-- statement:
--   Definitions and structural lemmas for Cont Mk E, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/UnramifiedSplitting/ContMkE.lean

import Definitions.hex_08.hex_50.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnramifiedSplitting_SplitAt
import Definitions.hex_03.hex_c4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnramifiedSplitting_LcLaws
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
open UpperTheory.V.Af.Smo (Eig EigAt)
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.H
open scoped Classical
noncomputable section
namespace UpperTheory.ConvolutionTheory.R2.H.WhittakerCoefficientEigen
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
abbrev Bx (F : Type) [Field F] [NumberField F] : Set (Fin 2 → A F) := Set.univ.pi fun _ => fundamentalSet F
def Jw (D : Dat F E) (Φ : GL (Fin 2) (A E) → ℂ) (h : GL (Fin 2) (A E)) (x : Fin 2 → A F) : ℂ :=
  Φ (gl (nU (D.mkE (x 0) (x 1))) * h) * ψ (2 * x 0)
end UpperTheory.ConvolutionTheory.R2.H.WhittakerCoefficientEigen
end



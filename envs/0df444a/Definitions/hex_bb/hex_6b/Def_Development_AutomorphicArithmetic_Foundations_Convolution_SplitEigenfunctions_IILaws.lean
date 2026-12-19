-- Prove2me | Definitions.hex_bb.hex_6b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_IILaws
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_IILaws
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-19T01:19:39.318094+00:00
-- url     : https://prove2.me/theorems/bb6b922e-ef24-50e5-88c6-b5698913ceec
-- title:
--   IILaws
-- statement:
--   Definitions and structural lemmas for IILaws, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SplitEigenfunctions/IILaws.lean

import Definitions.hex_84.hex_d0.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_SplitEig
import Definitions.hex_93.hex_89.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_MeanLaws
import Definitions.hex_d8.hex_6b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_UILaws
import Definitions.hex_03.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_ContinuousAdelicGL2OfContinuousEntries
import Definitions.hex_31.hex_c3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_ContinuousQuaternaryQuadraticForm
import Definitions.hex_21.hex_4f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_EqAmOfBarEq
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
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.H UpperTheory.V.Z.Bc
open UpperTheory.V.Af.Smo (Eig EigAt)
open UpperTheory.ConvolutionTheory.RankTwoDescent
namespace UpperTheory.ConvolutionTheory.RankTwoDescent
variable {E : Type} [Field E] [NumberField E]
noncomputable def mm (N : MeasE E) (Ψ : GL (Fin 2) (A E) → ℂ) (y : GL (Fin 2) (A E)) : ℂ :=
  mean N fun x => Ψ (x * y)
end UpperTheory.ConvolutionTheory.RankTwoDescent



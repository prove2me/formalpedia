-- Prove2me | Definitions.hex_98.hex_67.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_LatSum
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_LatSum
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-19T01:09:32.743511+00:00
-- url     : https://prove2.me/theorems/98673720-788e-588b-9fbc-708fd9225bf0
-- title:
--   Lat Sum
-- statement:
--   Definitions and structural lemmas for Lat Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SplitEigenfunctions/LatSum.lean

import Definitions.hex_7f.hex_ca.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_ThetaLiftEqAnisotropicPart
import Definitions.hex_ea.hex_9c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_SzLaws
import Definitions.hex_33.hex_4a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ThetaBounds_EmbPiInjective
import Definitions.hex_d6.hex_34.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ThetaBounds_ContinuousAdeleInfHom
import Definitions.hex_b9.hex_44.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ThetaBounds_WtLeOfNorm
import Definitions.hex_67.hex_2e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ThetaBounds_ActCont
import Definitions.hex_e9.hex_ed.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_ActRat
import Definitions.hex_8b.hex_85.Def_Development_AutomorphicArithmetic_UnipotentInvariants_ExistsCompactSiegelDecompositionHeightLe
import Definitions.hex_88.hex_c7.Def_Development_AutomorphicArithmetic_UnipotentInvariants_AbLeMulOneAddNormOfFinPartMemCompact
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
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.Ff UpperTheory.ConvolutionTheory.RankTwoDescent
open scoped Classical
section Act
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {D : Dat ℚ E}
  {ρ : GL (Fin 2) (A E) →* GL (Fin 4) (A ℚ)}
end Act



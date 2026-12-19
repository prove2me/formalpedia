-- Prove2me | Definitions.hex_69.hex_ac.Def_Development_AutomorphicArithmetic_AdelicGluing_HeightBoundedOnSupportOfCompactTestFunctions
-- name    : Development_AutomorphicArithmetic_AdelicGluing_HeightBoundedOnSupportOfCompactTestFunctions
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-19T00:50:54.790493+00:00
-- url     : https://prove2.me/theorems/69acd4f8-6176-561d-9f7d-8a44f0e02c89
-- title:
--   Height Bounded On Support Of Compact Test Functions
-- statement:
--   Definitions and structural lemmas for Height Bounded On Support Of Compact Test Functions, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicGluing/HeightBoundedOnSupportOfCompactTestFunctions.lean

import Definitions.hex_22.hex_6f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_MeasureConditions_Cnd
import Definitions.hex_56.hex_64.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_TensEProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain MvPolynomial Filter
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory.C PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo
open GroundTheory.Global GroundTheory.Global.SemiLocal GroundTheory.Automorphic.Spherical
open UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.GM
open UpperTheory.ConvolutionTheory.GM.TE
section
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ} {v : Pl F}
end



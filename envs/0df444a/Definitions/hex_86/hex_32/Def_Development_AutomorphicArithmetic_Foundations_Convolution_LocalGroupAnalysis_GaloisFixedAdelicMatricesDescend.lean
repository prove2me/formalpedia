-- Prove2me | Definitions.hex_86.hex_32.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_GaloisFixedAdelicMatricesDescend
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_GaloisFixedAdelicMatricesDescend
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T02:30:37.663546+00:00
-- url     : https://prove2.me/theorems/8632cba1-327a-5240-ac3e-82ffc22adde3
-- title:
--   Galois Fixed Adelic Matrices Descend
-- statement:
--   Definitions and structural lemmas for Galois Fixed Adelic Matrices Descend, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/LocalGroupAnalysis/GaloisFixedAdelicMatricesDescend.lean

import Definitions.hex_b6.hex_d7.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_SelmerRankBounds_EllipticityFromProductFormula
import Definitions.hex_4c.hex_e0.Def_Development_AutomorphicArithmetic_AdelicQuotients_TwNormConjDiagonalEqConjNormGL
import Definitions.hex_97.hex_fc.Def_Development_AutomorphicArithmetic_AdelicQuotients_AdelicGLGaloisBaseChangeDiagonalCompat
import Definitions.hex_bf.hex_97.Def_Development_AutomorphicArithmetic_AdelicQuotients_CentralizerCommutativeOfSeparableCharpoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.Rg.Tf.Geo
open NumberField IsDedekindDomain Polynomial
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Global GroundTheory.Global.SemiLocal GroundTheory.Global.AdeleBaseChange
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Loc
open scoped NumberField.AdeleRing TensorProduct
section
variable {F E : Type} [Field F] [Field E] [Algebra F E]
end
section
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end



-- Prove2me | Definitions.hex_c9.hex_b8.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_CharacterColumnKernelsOfBlockChiCOfBlockChiOne
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_CharacterColumnKernelsOfBlockChiCOfBlockChiOne
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T22:51:19.129689+00:00
-- url     : https://prove2.me/theorems/c9b8fdf3-1874-56f8-ba90-3fa1cbfb8483
-- title:
--   Character Column Kernels Of Block Chi COf Block Chi One
-- statement:
--   Definitions and structural lemmas for Character Column Kernels Of Block Chi COf Block Chi One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/LocalGroupAnalysis/CharacterColumnKernelsOfBlockChiCOfBlockChiOne.lean

import Definitions.hex_b6.hex_d7.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_SelmerRankBounds_EllipticityFromProductFormula
import Definitions.hex_6f.hex_39.Def_CompanionTheory_AutomorphicTheory_UnitriangularMeasure_AdeleCoordinateMeasure_EllipticTorusNorm
import Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.Rg.Tf.Geo
open NumberField GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Global GroundTheory.Global.AdeleBaseChange
open scoped NumberField.AdeleRing TensorProduct
section
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end



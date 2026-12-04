-- Prove2me | Definitions.hex_60.hex_db.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_P2TraceFixed
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_P2TraceFixed
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T02:45:48.717499+00:00
-- url     : https://prove2.me/theorems/60dbfd95-6728-5375-a5b5-2940c7c8be65
-- title:
--   P2 Trace Fixed
-- statement:
--   Definitions and structural lemmas for P2 Trace Fixed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/LocalGroupAnalysis/P2TraceFixed.lean

import Definitions.hex_b6.hex_d7.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_SelmerRankBounds_EllipticityFromProductFormula
import Definitions.hex_49.hex_ed.Def_Development_AutomorphicArithmetic_AdelicQuotients_ExistsCompactConjMemCentralizerMulOfSeparableCha
import Definitions.hex_a7.hex_a1.Def_Development_AutomorphicArithmetic_AdelicQuotients_GeneralLinearPiCentralizerCommOfCharpolySeparabl
import Definitions.hex_8b.hex_e4.Def_Development_AutomorphicArithmetic_AdelicQuotients_ExistsNatCombinationIsUnitOfIsUnitCombination
import Definitions.hex_4f.hex_74.Def_Development_AutomorphicArithmetic_AdelicQuotients_IsOpenEmbeddingUnitsValGeneralLinearPi
import Definitions.hex_91.hex_e5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_GalField
import Definitions.hex_c3.hex_48.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_GalBase
import Definitions.hex_b2.hex_f8.Def_GroundTheory_GlobalFields_SemilocalAlgebras_InfiniteAdeleTopology
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.Rg.Tf.Geo PositivityTheory.Rg.Tf.Loc
open scoped TensorProduct
section
variable {A B : Type} [CommRing A] [CommRing B] {n : ℕ}
end
section
variable {F E A B : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [CommRing A] [Algebra F A]
  [CommRing B] [Algebra E B]
end



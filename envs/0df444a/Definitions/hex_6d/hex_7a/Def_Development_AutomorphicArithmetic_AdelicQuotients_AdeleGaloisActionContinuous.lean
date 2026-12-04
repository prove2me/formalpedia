-- Prove2me | Definitions.hex_6d.hex_7a.Def_Development_AutomorphicArithmetic_AdelicQuotients_AdeleGaloisActionContinuous
-- name    : Development_AutomorphicArithmetic_AdelicQuotients_AdeleGaloisActionContinuous
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T02:46:07.664479+00:00
-- url     : https://prove2.me/theorems/6d7a4c5e-a03c-581d-a5c7-f2f0d85f65ba
-- title:
--   Adele Galois Action Continuous
-- statement:
--   Definitions and structural lemmas for Adele Galois Action Continuous, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/AdeleGaloisActionContinuous.lean

import Definitions.hex_5b.hex_f8.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_SelmerRankBoundLaurent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.Rg.Tf.Geo UpperTheory.ConvolutionTheory.G UpperTheory.ConvolutionTheory.T4
open NumberField IsDedekindDomain GroundTheory.Global GroundTheory.Global.SemiLocal GroundTheory.Global.AdeleBaseChange
open scoped TensorProduct NumberField.AdeleRing
section
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end



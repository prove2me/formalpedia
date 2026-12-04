-- Prove2me | Definitions.hex_ac.hex_19.Def_Development_AutomorphicArithmetic_AdelicQuotients_AdeleGaloisActionBaseChangeCompat
-- name    : Development_AutomorphicArithmetic_AdelicQuotients_AdeleGaloisActionBaseChangeCompat
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T22:59:12.436432+00:00
-- url     : https://prove2.me/theorems/ac195fc0-b2f1-5074-9a57-2b4fb4ca4b1b
-- title:
--   Adele Galois Action Base Change Compat
-- statement:
--   Definitions and structural lemmas for Adele Galois Action Base Change Compat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/AdeleGaloisActionBaseChangeCompat.lean

import Definitions.hex_5b.hex_f8.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_SelmerRankBoundLaurent
import Definitions.hex_02.hex_1e.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.Rg.Tf.Geo UpperTheory.ConvolutionTheory.G UpperTheory.ConvolutionTheory.T4
open NumberField IsDedekindDomain GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Global GroundTheory.Global.SemiLocal GroundTheory.Global.AdeleBaseChange
open scoped NumberField.AdeleRing TensorProduct
open PositivityTheory.Rg.Tf.Loc
section
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end



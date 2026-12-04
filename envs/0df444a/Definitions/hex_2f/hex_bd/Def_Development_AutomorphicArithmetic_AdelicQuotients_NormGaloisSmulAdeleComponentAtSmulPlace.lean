-- Prove2me | Definitions.hex_2f.hex_bd.Def_Development_AutomorphicArithmetic_AdelicQuotients_NormGaloisSmulAdeleComponentAtSmulPlace
-- name    : Development_AutomorphicArithmetic_AdelicQuotients_NormGaloisSmulAdeleComponentAtSmulPlace
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T23:03:25.609043+00:00
-- url     : https://prove2.me/theorems/2fbd2cd5-a4d6-58c6-8e19-fb8dea891345
-- title:
--   Norm Galois Smul Adele Component At Smul Place
-- statement:
--   Definitions and structural lemmas for Norm Galois Smul Adele Component At Smul Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/NormGaloisSmulAdeleComponentAtSmulPlace.lean

import Definitions.hex_b6.hex_d7.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_SelmerRankBounds_EllipticityFromProductFormula
import Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
import Definitions.hex_c8.hex_1b.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Places
import Definitions.hex_f2.hex_11.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Galois
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Global GroundTheory.Global.SemiLocal GroundTheory.Global.AdeleBaseChange
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.Tf.Geo
open scoped NumberField.AdeleRing TensorProduct
section
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end



-- Prove2me | Definitions.hex_48.hex_f3.Def_Development_AutomorphicArithmetic_AdelicQuotients_HeightOffMapGLGalAd
-- name    : Development_AutomorphicArithmetic_AdelicQuotients_HeightOffMapGLGalAd
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T02:06:12.11784+00:00
-- url     : https://prove2.me/theorems/48f3cb10-7d47-5db6-ba43-0bbd119fd077
-- title:
--   Height Off Map GLGal Ad
-- statement:
--   Definitions and structural lemmas for Height Off Map GLGal Ad, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/HeightOffMapGLGalAd.lean

import Definitions.hex_b6.hex_d7.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_SelmerRankBounds_EllipticityFromProductFormula
import Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
import Definitions.hex_c8.hex_1b.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Places
import Definitions.hex_2f.hex_bd.Def_Development_AutomorphicArithmetic_AdelicQuotients_NormGaloisSmulAdeleComponentAtSmulPlace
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
open scoped NumberField.AdeleRing
section
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end



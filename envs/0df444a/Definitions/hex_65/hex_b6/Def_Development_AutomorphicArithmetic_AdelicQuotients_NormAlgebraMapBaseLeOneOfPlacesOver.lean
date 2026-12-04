-- Prove2me | Definitions.hex_65.hex_b6.Def_Development_AutomorphicArithmetic_AdelicQuotients_NormAlgebraMapBaseLeOneOfPlacesOver
-- name    : Development_AutomorphicArithmetic_AdelicQuotients_NormAlgebraMapBaseLeOneOfPlacesOver
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T01:43:52.15693+00:00
-- url     : https://prove2.me/theorems/65b66c96-b39f-5af3-a8de-5f8f41815009
-- title:
--   Norm Algebra Map Base Le One Of Places Over
-- statement:
--   Definitions and structural lemmas for Norm Algebra Map Base Le One Of Places Over, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/NormAlgebraMapBaseLeOneOfPlacesOver.lean

import Definitions.hex_b6.hex_d7.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_SelmerRankBounds_EllipticityFromProductFormula
import Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
import Definitions.hex_c8.hex_1b.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Places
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



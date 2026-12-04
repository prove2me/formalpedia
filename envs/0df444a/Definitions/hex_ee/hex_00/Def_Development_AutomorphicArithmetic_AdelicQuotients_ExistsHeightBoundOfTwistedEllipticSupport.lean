-- Prove2me | Definitions.hex_ee.hex_00.Def_Development_AutomorphicArithmetic_AdelicQuotients_ExistsHeightBoundOfTwistedEllipticSupport
-- name    : Development_AutomorphicArithmetic_AdelicQuotients_ExistsHeightBoundOfTwistedEllipticSupport
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T01:57:26.842984+00:00
-- url     : https://prove2.me/theorems/ee000635-c06d-565c-9261-42dec0222adc
-- title:
--   Exists Height Bound Of Twisted Elliptic Support
-- statement:
--   Definitions and structural lemmas for Exists Height Bound Of Twisted Elliptic Support, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/ExistsHeightBoundOfTwistedEllipticSupport.lean

import Definitions.hex_b6.hex_d7.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_SelmerRankBounds_EllipticityFromProductFormula
import Definitions.hex_6c.hex_a0.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsHeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Polynomial
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace GroundTheory.Global GroundTheory.Global.SemiLocal
open GroundTheory.Global.AdeleBaseChange
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.Tf.Geo
open scoped ENNReal NumberField.AdeleRing TensorProduct



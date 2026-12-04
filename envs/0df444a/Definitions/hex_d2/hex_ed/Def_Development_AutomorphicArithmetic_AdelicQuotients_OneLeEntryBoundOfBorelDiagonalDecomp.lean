-- Prove2me | Definitions.hex_d2.hex_ed.Def_Development_AutomorphicArithmetic_AdelicQuotients_OneLeEntryBoundOfBorelDiagonalDecomp
-- name    : Development_AutomorphicArithmetic_AdelicQuotients_OneLeEntryBoundOfBorelDiagonalDecomp
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T02:01:38.020213+00:00
-- url     : https://prove2.me/theorems/d2ed1500-0c4b-555a-9a44-38bd0bd8f6aa
-- title:
--   One Le Entry Bound Of Borel Diagonal Decomp
-- statement:
--   Definitions and structural lemmas for One Le Entry Bound Of Borel Diagonal Decomp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/OneLeEntryBoundOfBorelDiagonalDecomp.lean

import Definitions.hex_b6.hex_d7.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_SelmerRankBounds_EllipticityFromProductFormula
import Definitions.hex_6c.hex_a0.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsHeight
import Definitions.hex_a6.hex_4e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Global GroundTheory.Global.AdeleBaseChange
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.Tf.Geo
open scoped NumberField.AdeleRing



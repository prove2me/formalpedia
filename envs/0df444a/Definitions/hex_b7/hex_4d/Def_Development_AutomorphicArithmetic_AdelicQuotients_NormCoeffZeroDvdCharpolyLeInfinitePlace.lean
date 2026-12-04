-- Prove2me | Definitions.hex_b7.hex_4d.Def_Development_AutomorphicArithmetic_AdelicQuotients_NormCoeffZeroDvdCharpolyLeInfinitePlace
-- name    : Development_AutomorphicArithmetic_AdelicQuotients_NormCoeffZeroDvdCharpolyLeInfinitePlace
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T01:48:19.958482+00:00
-- url     : https://prove2.me/theorems/b74da9f4-a3d1-5315-a1a3-7502b825a111
-- title:
--   Norm Coeff Zero Dvd Charpoly Le Infinite Place
-- statement:
--   Definitions and structural lemmas for Norm Coeff Zero Dvd Charpoly Le Infinite Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/NormCoeffZeroDvdCharpolyLeInfinitePlace.lean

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



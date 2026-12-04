-- Prove2me | Definitions.hex_de.hex_62.Def_Development_AutomorphicArithmetic_AdelicQuotients_NormCoeffZeroDvdCharpolyLeAdicCompletion
-- name    : Development_AutomorphicArithmetic_AdelicQuotients_NormCoeffZeroDvdCharpolyLeAdicCompletion
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T01:34:53.308669+00:00
-- url     : https://prove2.me/theorems/de6298c3-6215-52e5-98dc-2bd31203d2d6
-- title:
--   Norm Coeff Zero Dvd Charpoly Le Adic Completion
-- statement:
--   Definitions and structural lemmas for Norm Coeff Zero Dvd Charpoly Le Adic Completion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/NormCoeffZeroDvdCharpolyLeAdicCompletion.lean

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



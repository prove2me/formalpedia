-- Prove2me | Definitions.hex_ec.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqvRational
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqvRational
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T04:43:16.965802+00:00
-- url     : https://prove2.me/theorems/ecd1d56a-d04e-5bd4-99f3-66be0be76cf6
-- title:
--   Exists Eqv Rational
-- statement:
--   Definitions and structural lemmas for Exists Eqv Rational, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEqvRational.lean

import Mathlib
import Definitions.hex_8f.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabExt
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
import Definitions.hex_75.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecTw
import Definitions.hex_ef.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueFieldExtensionStatement
import Definitions.hex_4f.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivariantBijectionsFamiliesSectionsDifferByScaStatement
import Definitions.hex_31.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGaloisConjugateEquivariantBijectionTwistStatement
import Definitions.hex_e6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFamilySectionEquivarianceSmulOfNeZeroStatement
import Definitions.hex_d3.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonScalingDescendsToFractionFieldStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
namespace GlobalTheory.Mum
end GlobalTheory.Mum



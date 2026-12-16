-- Prove2me | Definitions.hex_e6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFamilySectionEquivarianceSmulOfNeZeroStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFamilySectionEquivarianceSmulOfNeZeroStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:15:52.52623+00:00
-- url     : https://prove2.me/theorems/e63aeb42-5d44-5c90-99a0-2a0645e57e7f
-- title:
--   Theta Family Section Equivariance Smul Of Ne Zero Statement
-- statement:
--   Definitions and structural lemmas for Theta Family Section Equivariance Smul Of Ne Zero Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaFamilySectionEquivarianceSmulOfNeZeroStatement.lean

import Mathlib
import Definitions.hex_a1.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFamilySectionEquivarianceSmulOfNeZero
import Mathlib
import Definitions.hex_8f.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabExt
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
import Definitions.hex_75.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecTw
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



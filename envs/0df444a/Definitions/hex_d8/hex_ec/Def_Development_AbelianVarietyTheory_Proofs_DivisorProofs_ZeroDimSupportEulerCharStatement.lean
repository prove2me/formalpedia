-- Prove2me | Definitions.hex_d8.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZeroDimSupportEulerCharStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZeroDimSupportEulerCharStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-07T18:55:25.810595+00:00
-- url     : https://prove2.me/theorems/d8ec4736-bd39-5ff9-8eb4-e4cc3eec2461
-- title:
--   Zero Dim Support Euler Char Statement
-- statement:
--   Definitions and structural lemmas for Zero Dim Support Euler Char Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZeroDimSupportEulerCharStatement.lean

import Mathlib
import Definitions.hex_15.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZeroDimSupportEulerChar
import Definitions.hex_6e.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IntegralBound
import Definitions.hex_28.hex_b2.Def_Formalism_HarderNarasimhan_StatementPl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.Vanishing GlobalTheory.Adelic GlobalTheory.HilbertSamuel GlobalTheory.ChowHt GlobalTheory.TangentOrigin
open GlobalTheory.IndefiniteRowSideFullHecke.RadicalPowers
open GlobalTheory.HSCore GlobalTheory.QCoh
open GlobalTheory



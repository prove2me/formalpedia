-- Prove2me | Definitions.hex_c6.hex_28.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AbelianPartProjectionRespectsOrthogonalityStatement
-- name    : Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AbelianPartProjectionRespectsOrthogonalityStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T04:37:12.179705+00:00
-- url     : https://prove2.me/theorems/c6287004-5230-5bc2-9095-abf5cfcb40ce
-- title:
--   Abelian Part Projection Respects Orthogonality Statement
-- statement:
--   Definitions and structural lemmas for Abelian Part Projection Respects Orthogonality Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/AbelianPartProjectionRespectsOrthogonalityStatement.lean

import Mathlib
import Definitions.hex_e5.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AbelianPartProjectionRespectsOrthogonality
import Definitions.hex_ca.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CubWeilOfInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS ev pt addOf)
open ReciprocityTheory.PGsh.Be2 (nEval)
open GlobalTheory.UU (CubWeil)
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.L2.FormalSeriesBounds IsLocalRing GlobalTheory.AlphaPair
open scoped CategoryTheory.Obj



-- Prove2me | Definitions.hex_67.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_EvalPowerSeriesEqOneOfTwoAxes
-- name    : Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_EvalPowerSeriesEqOneOfTwoAxes
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T03:58:38.23188+00:00
-- url     : https://prove2.me/theorems/676a2779-1f3e-4466-a72c-0f3b6a5399aa
-- title:
--   Eval Power Series Eq One Of Two Axes
-- statement:
--   Definitions and structural lemmas for Eval Power Series Eq One Of Two Axes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/EvalPowerSeriesEqOneOfTwoAxes.lean

import Mathlib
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
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.AlphaPair
section TwoAxes
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {d : ℕ}
end TwoAxes
end GlobalTheory.AlphaPair
end



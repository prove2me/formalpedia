-- Prove2me | Definitions.hex_a2.hex_18.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_ExistsIsDerivAt0Loc
-- name    : Development_WeilBound_CoreStatements_PluriharmonicCharts_ExistsIsDerivAt0Loc
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T12:33:07.009181+00:00
-- url     : https://prove2.me/theorems/a2184573-8862-50c1-9a6f-a33173f18a56
-- title:
--   Exists Is Deriv At0 Loc
-- statement:
--   Definitions and structural lemmas for Exists Is Deriv At0 Loc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/ExistsIsDerivAt0Loc.lean

import Mathlib
import Definitions.hex_f4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_VerticalDerivativeInCoordinates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
noncomputable section
namespace PositivityTheory.Xgp.c_bm_exists_period
open GlobalTheory GlobalTheory.FibreDeriv GlobalTheory.VerticalDeriv
end PositivityTheory.Xgp.c_bm_exists_period



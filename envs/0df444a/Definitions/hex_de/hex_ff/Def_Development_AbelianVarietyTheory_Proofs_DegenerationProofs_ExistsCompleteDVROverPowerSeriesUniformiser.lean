-- Prove2me | Definitions.hex_de.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCompleteDVROverPowerSeriesUniformiser
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCompleteDVROverPowerSeriesUniformiser
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T12:06:27.211041+00:00
-- url     : https://prove2.me/theorems/deff7a8c-7c4e-550b-b1ec-caa5925462c9
-- title:
--   Exists Complete DVROver Power Series Uniformiser
-- statement:
--   Definitions and structural lemmas for Exists Complete DVROver Power Series Uniformiser, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsCompleteDVROverPowerSeriesUniformiser.lean

import Mathlib
import Definitions.hex_1b.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WithISelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex GlobalTheory.Relabel
namespace GlobalTheory.HasFields
end GlobalTheory.HasFields



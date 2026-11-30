-- Prove2me | Definitions.hex_66.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationIsoCommInducedLabelMaps
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationIsoCommInducedLabelMaps
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T08:24:22.238464+00:00
-- url     : https://prove2.me/theorems/6625caa5-f348-5e43-b455-8c1a1ba3e39f
-- title:
--   Degeneration Iso Comm Induced Label Maps
-- statement:
--   Definitions and structural lemmas for Degeneration Iso Comm Induced Label Maps, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/DegenerationIsoCommInducedLabelMaps.lean

import Mathlib
import Definitions.hex_cd.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsStrict
import Definitions.hex_0f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomTransport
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
open GlobalTheory GlobalTheory.Ex
open GlobalTheory.ModelData
namespace GlobalTheory.ModelData
end GlobalTheory.ModelData



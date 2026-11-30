-- Prove2me | Definitions.hex_e1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ValuesIsoRespectsEndomorphismOfTorsionCompatStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ValuesIsoRespectsEndomorphismOfTorsionCompatStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T13:07:00.933284+00:00
-- url     : https://prove2.me/theorems/e135bbb1-a134-5ea4-a00c-b9da288b5edf
-- title:
--   Values Iso Respects Endomorphism Of Torsion Compat Statement
-- statement:
--   Definitions and structural lemmas for Values Iso Respects Endomorphism Of Torsion Compat Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ValuesIsoRespectsEndomorphismOfTorsionCompatStatement.lean

import Mathlib
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ValuesIsoRespectsEndomorphismOfTorsionCompat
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



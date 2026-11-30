-- Prove2me | Definitions.hex_5b.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDegenerationValuesOfStrictPullbackStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDegenerationValuesOfStrictPullbackStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T08:32:29.099249+00:00
-- url     : https://prove2.me/theorems/5bc2e70e-99e5-56ea-9378-7e489dda3959
-- title:
--   Exists Degeneration Values Of Strict Pullback Statement
-- statement:
--   Definitions and structural lemmas for Exists Degeneration Values Of Strict Pullback Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsDegenerationValuesOfStrictPullbackStatement.lean

import Mathlib
import Definitions.hex_2f.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDegenerationValuesOfStrictPullback
import Definitions.hex_cd.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsStrict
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



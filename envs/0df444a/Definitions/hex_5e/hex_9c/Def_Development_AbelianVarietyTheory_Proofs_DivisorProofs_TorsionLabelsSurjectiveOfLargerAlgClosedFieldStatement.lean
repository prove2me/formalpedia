-- Prove2me | Definitions.hex_5e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionLabelsSurjectiveOfLargerAlgClosedFieldStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionLabelsSurjectiveOfLargerAlgClosedFieldStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T16:10:28.848547+00:00
-- url     : https://prove2.me/theorems/5e9caa53-0c7e-563b-80a8-66193e7365ce
-- title:
--   Torsion Labels Surjective Of Larger Alg Closed Field Statement
-- statement:
--   Definitions and structural lemmas for Torsion Labels Surjective Of Larger Alg Closed Field Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionLabelsSurjectiveOfLargerAlgClosedFieldStatement.lean

import Mathlib
import Definitions.hex_48.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionLabelsSurjectiveOfLargerAlgClosedField
import Definitions.hex_67.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FamExt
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
open GlobalTheory.Mum GlobalTheory.Mum.Desc



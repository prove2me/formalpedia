-- Prove2me | Definitions.hex_f6.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorExistsSquareZeroLiftOfFiltrationStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorExistsSquareZeroLiftOfFiltrationStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T03:22:06.019363+00:00
-- url     : https://prove2.me/theorems/f60b8680-ab00-57b0-b6ed-2db174510a85
-- title:
--   Harris Taylor Exists Square Zero Lift Of Filtration Statement
-- statement:
--   Definitions and structural lemmas for Harris Taylor Exists Square Zero Lift Of Filtration Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorExistsSquareZeroLiftOfFiltrationStatement.lean

import Mathlib
import Definitions.hex_38.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorExistsSquareZeroLiftOfFiltration
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrysActApply
import Definitions.hex_5e.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsArtinianRingTsze
import Definitions.hex_28.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupObjectLiftDividedPowers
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
open GlobalTheory.UPel.Sm GlobalTheory.Cris GlobalTheory.DeRham



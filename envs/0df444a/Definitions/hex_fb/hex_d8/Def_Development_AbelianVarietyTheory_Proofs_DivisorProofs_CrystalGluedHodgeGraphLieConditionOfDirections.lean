-- Prove2me | Definitions.hex_fb.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystalGluedHodgeGraphLieConditionOfDirections
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystalGluedHodgeGraphLieConditionOfDirections
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T02:36:16.151328+00:00
-- url     : https://prove2.me/theorems/fbd8866c-5c0d-5d8a-b09d-fe1b2f2e706f
-- title:
--   Crystal Glued Hodge Graph Lie Condition Of Directions
-- statement:
--   Definitions and structural lemmas for Crystal Glued Hodge Graph Lie Condition Of Directions, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CrystalGluedHodgeGraphLieConditionOfDirections.lean

import Mathlib
import Definitions.hex_5e.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsArtinianRingTsze
import Definitions.hex_28.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupObjectLiftDividedPowers
import Definitions.hex_c5.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHodgeFiltrationIffReductionGluedFilHtObject
import Definitions.hex_16.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystalGluedHodgeGraphFiltrationOrderStable
import Definitions.hex_0b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RedPullConstMorVPull
import Definitions.hex_94.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PushSubMemGlueFilIff
import Definitions.hex_7c.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualNumberHodgeSummandEqGraphCoordinatesStatement
import Definitions.hex_07.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComponentsMemOfSumMemDistinctEigencharactersModStatement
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
noncomputable section
namespace GlobalTheory.HTGlueLie
section Core
variable {k : Type} [Field k] {A₀ : Over (Sp k)} [GrpObj A₀]
end Core
end GlobalTheory.HTGlueLie



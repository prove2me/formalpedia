-- Prove2me | Definitions.hex_01.hex_20.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_BetaAtClosedPoint
-- name    : Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_BetaAtClosedPoint
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T07:50:30.936349+00:00
-- url     : https://prove2.me/theorems/0120b34d-f1cf-5678-9b05-9d4abcfc8ef3
-- title:
--   Beta At Closed Point
-- statement:
--   Definitions and structural lemmas for Beta At Closed Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/LevelGroupExamples/BetaAtClosedPoint.lean

import Mathlib
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.PeriodFormEdge
open ReciprocityTheory.ChartRestriction.G.Out Formalism.L2.Pj IsLocalRing
section Local
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
end Local
section At
variable {R : Type} [CommRing R] [IsDomain R] {C : Type} [NormedField C]
end At
section Agree
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PsiCoordLocal
variable {R : Type} [CommRing R] [IsDomain R]
variable [IsDiscreteValuationRing R]
end Agree
end GlobalTheory.PeriodFormEdge



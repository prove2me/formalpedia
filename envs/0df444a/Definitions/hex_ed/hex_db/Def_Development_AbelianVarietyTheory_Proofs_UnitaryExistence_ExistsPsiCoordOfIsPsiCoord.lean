-- Prove2me | Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPsiCoordOfIsPsiCoord
-- name    : Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPsiCoordOfIsPsiCoord
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T07:55:19.077147+00:00
-- url     : https://prove2.me/theorems/eddbb853-99be-502c-818d-c87c661a3a7b
-- title:
--   Exists Psi Coord Of Is Psi Coord
-- statement:
--   Definitions and structural lemmas for Exists Psi Coord Of Is Psi Coord, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsPsiCoordOfIsPsiCoord.lean

import Mathlib
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_fc.hex_a2.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_GeneratorValues
import Definitions.hex_01.hex_20.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_BetaAtClosedPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out IsLocalRing Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.GeneratorValues
namespace GlobalTheory.PeriodFormCompare
variable {R : Type} [CommRing R] [IsDomain R]
section DVR
variable [IsDiscreteValuationRing R]
end DVR
section At
variable [IsLocalRing R] {C : Type} [NormedField C]
def ReadsAt (v : LatticeVal R ℝ) (f : R →+* C) (p : ℕ) : Prop :=
  ∀ (r : R) (h0 : r ≠ 0), f r ≠ 0 → v.toFun (toUnitK r h0) = -Real.logb p ‖f r‖
variable {φ : FractionRing R →+* C}
end At
end GlobalTheory.PeriodFormCompare



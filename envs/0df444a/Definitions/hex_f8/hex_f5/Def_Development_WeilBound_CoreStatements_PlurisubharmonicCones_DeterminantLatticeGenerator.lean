-- Prove2me | Definitions.hex_f8.hex_f5.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_DeterminantLatticeGenerator
-- name    : Development_WeilBound_CoreStatements_PlurisubharmonicCones_DeterminantLatticeGenerator
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T14:40:07.229328+00:00
-- url     : https://prove2.me/theorems/f8f56c31-c05b-55fb-bdb5-be09ae090750
-- title:
--   Determinant Lattice Generator
-- statement:
--   Definitions and structural lemmas for Determinant Lattice Generator, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/DeterminantLatticeGenerator.lean

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Matrix
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
namespace LevelTowerAlt
namespace N1
section
variable {Ω : Type} [Field Ω] {V : Type} [AddCommGroup V] [Module Ω V] {r : ℕ}
end
end N1
open N1
end LevelTowerAlt



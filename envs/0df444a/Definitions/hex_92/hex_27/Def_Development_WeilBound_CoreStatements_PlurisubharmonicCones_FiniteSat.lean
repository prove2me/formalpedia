-- Prove2me | Definitions.hex_92.hex_27.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_FiniteSat
-- name    : Development_WeilBound_CoreStatements_PlurisubharmonicCones_FiniteSat
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T09:23:30.012269+00:00
-- url     : https://prove2.me/theorems/92279f61-2d9d-423b-add0-ece633f80684
-- title:
--   Finite Sat
-- statement:
--   Definitions and structural lemmas for Finite Sat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/FiniteSat.lean

import Mathlib
import Definitions.hex_87.hex_0a.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_UniLatA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
namespace LevelTowerAlt.LocFin
variable {Λ : Type} [AddCommGroup Λ] {N m : ℕ}
noncomputable def coords (e : Module.Basis (Fin N) ℤ Λ) (v : Fin m → Λ) : Matrix (Fin m) (Fin N) ℤ :=
  Matrix.of fun i k => e.repr (v i) k
end LevelTowerAlt.LocFin



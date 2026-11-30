-- Prove2me | Definitions.hex_0c.hex_5f.Def_Development_EtaleCohomology_DivisorCycles_TangentDegree
-- name    : Development_EtaleCohomology_DivisorCycles_TangentDegree
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T18:47:20.286834+00:00
-- url     : https://prove2.me/theorems/0c5f0bbb-761c-58c8-a32f-e9da62a2dc64
-- title:
--   Tangent Degree
-- statement:
--   Definitions and structural lemmas for Tangent Degree, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/TangentDegree.lean

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
namespace LateralTheory.DivDb.TangentDegree
open LateralTheory.DivDb
variable {C : Type} [Field C]
noncomputable def U {N : ℕ} (Y : Mat C N) : Matrix (Fin N) (Fin N) (PowerSeries C) :=
  fun i j => PowerSeries.mk fun k => ((k.factorial : C)⁻¹ • Y ^ k) i j
noncomputable def Z {N : ℕ} (Y : Mat C N) : Matrix (Fin N) (Fin N) (PowerSeries C) :=
  fun i j => PowerSeries.mk fun k => (((k + 1).factorial : C)⁻¹ • Y ^ (k + 1)) i j
end LateralTheory.DivDb.TangentDegree



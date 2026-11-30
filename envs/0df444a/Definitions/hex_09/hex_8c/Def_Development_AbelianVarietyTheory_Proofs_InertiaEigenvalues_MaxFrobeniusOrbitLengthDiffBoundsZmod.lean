-- Prove2me | Definitions.hex_09.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MaxFrobeniusOrbitLengthDiffBoundsZmod
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MaxFrobeniusOrbitLengthDiffBoundsZmod
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T12:49:20.542642+00:00
-- url     : https://prove2.me/theorems/098c20db-37ea-4f6a-bff2-fcd33f789e6f
-- title:
--   Max Frobenius Orbit Length Diff Bounds Zmod
-- statement:
--   Definitions and structural lemmas for Max Frobenius Orbit Length Diff Bounds Zmod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MaxFrobeniusOrbitLengthDiffBoundsZmod.lean

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK Function Finset
namespace GlobalTheory.BK.OrbitBound
variable {e : ℕ} (u : ZMod e)
noncomputable def orb (x : ZMod e) : Finset (ZMod e) :=
  (range (minimalPeriod (fun y => u * y) x)).image fun k => u ^ k * x
variable {a : ℕ} (ha : 0 < a) (hu : u ^ a = 1)
include ha hu
end GlobalTheory.BK.OrbitBound
namespace GlobalTheory.BK
end GlobalTheory.BK



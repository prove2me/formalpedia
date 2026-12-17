-- Prove2me | Definitions.hex_05.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumeEqLintegral
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumeEqLintegral
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T11:23:05.168067+00:00
-- url     : https://prove2.me/theorems/05c83559-5aac-51d8-8dad-8b43ee74abc2
-- title:
--   Volume Eq Lintegral
-- statement:
--   Definitions and structural lemmas for Volume Eq Lintegral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VolumeEqLintegral.lean

import Mathlib
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Filter Topology MeasureTheory GlobalTheory.HSAmp
open scoped ComplexOrder Matrix
namespace GlobalTheory.HSAmp.EllCount
variable {ι : Type} [Fintype ι]
def bf (A : Matrix ι ι ℝ) (x y : ι → ℝ) : ℝ := ∑ i, ∑ j, A i j * x i * y j
end GlobalTheory.HSAmp.EllCount
namespace GlobalTheory.HSAmp
open EllCount
end GlobalTheory.HSAmp



-- Prove2me | Definitions.hex_76.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionDifferentiable
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionDifferentiable
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T13:00:39.060402+00:00
-- url     : https://prove2.me/theorems/76a39126-b825-55fb-b833-66abf33e47be
-- title:
--   Superconnection Differentiable
-- statement:
--   Definitions and structural lemmas for Superconnection Differentiable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnectionDifferentiable.lean

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_c2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormClosedOnCover
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec
open scoped Real ContDiff
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.SuperconnDiff
section General
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W]
end General
section Family
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
variable [FiniteDimensional ℂ E] {m : ℕ}
end Family
end GlobalTheory.SuperconnDiff



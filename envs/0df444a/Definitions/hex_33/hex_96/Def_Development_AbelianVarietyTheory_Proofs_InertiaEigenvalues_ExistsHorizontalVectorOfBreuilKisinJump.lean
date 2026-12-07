-- Prove2me | Definitions.hex_33.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsHorizontalVectorOfBreuilKisinJump
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsHorizontalVectorOfBreuilKisinJump
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T11:18:36.345496+00:00
-- url     : https://prove2.me/theorems/3396ee8e-b78d-5a1a-ae7a-03a2c4c05b21
-- title:
--   Exists Horizontal Vector Of Breuil Kisin Jump
-- statement:
--   Definitions and structural lemmas for Exists Horizontal Vector Of Breuil Kisin Jump, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsHorizontalVectorOfBreuilKisinJump.lean

import Mathlib
import Definitions.hex_37.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EzpowMulEzpowNeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries Matrix GlobalTheory.BK GlobalTheory.BKGal.JumpDR
namespace GlobalTheory.BKGal.JumpDR.Horiz
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K]
  {l e a : ℕ} [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [CompleteSpace K]
  {ι : Type} [Fintype ι] [DecidableEq ι]
end GlobalTheory.BKGal.JumpDR.Horiz
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
namespace GlobalTheory.BKGal.JumpDR.Horiz
end GlobalTheory.BKGal.JumpDR.Horiz



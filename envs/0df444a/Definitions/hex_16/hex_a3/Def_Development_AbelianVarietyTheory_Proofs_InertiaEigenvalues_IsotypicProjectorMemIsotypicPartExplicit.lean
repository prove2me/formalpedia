-- Prove2me | Definitions.hex_16.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsotypicProjectorMemIsotypicPartExplicit
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsotypicProjectorMemIsotypicPartExplicit
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T13:09:11.954033+00:00
-- url     : https://prove2.me/theorems/16a3e038-71a6-51ba-adff-95cedbf195f1
-- title:
--   Isotypic Projector Mem Isotypic Part Explicit
-- statement:
--   Definitions and structural lemmas for Isotypic Projector Mem Isotypic Part Explicit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsotypicProjectorMemIsotypicPartExplicit.lean

import Mathlib
import Definitions.hex_f2.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiagScaleApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CokerL
open PowerSeries GlobalTheory.BK
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a]
end GlobalTheory.CokerL



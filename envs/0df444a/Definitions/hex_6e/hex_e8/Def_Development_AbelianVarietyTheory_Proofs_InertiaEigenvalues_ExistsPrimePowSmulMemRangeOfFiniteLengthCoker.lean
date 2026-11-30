-- Prove2me | Definitions.hex_6e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrimePowSmulMemRangeOfFiniteLengthCoker
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrimePowSmulMemRangeOfFiniteLengthCoker
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T12:47:48.747801+00:00
-- url     : https://prove2.me/theorems/6ee83331-d15e-51f3-aa16-1430f179c8d4
-- title:
--   Exists Prime Pow Smul Mem Range Of Finite Length Coker
-- statement:
--   Definitions and structural lemmas for Exists Prime Pow Smul Mem Range Of Finite Length Coker, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPrimePowSmulMemRangeOfFiniteLengthCoker.lean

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
noncomputable section
namespace GlobalTheory.BK
open PowerSeries
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] (l : ℕ) [Fact l.Prime] [NormedAlgebra ℚ_[l] K]
end GlobalTheory.BK



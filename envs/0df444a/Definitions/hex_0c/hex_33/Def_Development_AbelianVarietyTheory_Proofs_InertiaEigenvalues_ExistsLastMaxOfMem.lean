-- Prove2me | Definitions.hex_0c.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLastMaxOfMem
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLastMaxOfMem
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T12:47:12.261825+00:00
-- url     : https://prove2.me/theorems/0c336900-bff9-505a-a9d5-3b72a5853067
-- title:
--   Exists Last Max Of Mem
-- statement:
--   Definitions and structural lemmas for Exists Last Max Of Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsLastMaxOfMem.lean

import Mathlib
import Definitions.hex_b5.hex_23.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SndDualLiftAlgebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BK PowerSeries Filter Topology
namespace GlobalTheory.BK.HatInj
def LastMax (w : ℕ → ℝ) (d : ℕ) : Prop := (∀ n, w n ≤ w d) ∧ ∀ n, d < n → w n < w d
variable {K : Type} [NormedField K] [IsUltrametricDist K] (l e : ℕ) [Fact l.Prime]
  [NormedAlgebra ℚ_[l] K] [NeZero e]
end GlobalTheory.BK.HatInj
namespace GlobalTheory.BK
end GlobalTheory.BK



-- Prove2me | Definitions.hex_93.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SummableNorm
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SummableNorm
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T13:16:21.1607+00:00
-- url     : https://prove2.me/theorems/93a56ab5-c0ce-57c2-9b73-7ab27e7603a3
-- title:
--   Summable Norm
-- statement:
--   Definitions and structural lemmas for Summable Norm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SummableNorm.lean

import Mathlib
import Definitions.hex_86.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompleteSpaceFinExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.HWL.BanachEval
open PowerSeries Filter Finset GlobalTheory.HWL.Disc
variable {K : Type} [NormedField K] {N : Type} [NormedCommRing N]
def Small (ν : N) : Prop := ∃ C r : ℝ, 0 < r ∧ r < 1 ∧ ∀ k : ℕ, ‖ν ^ k‖ ≤ C * r ^ k
def Bdd (c : K →+* N) : Prop := ∃ C : ℝ, ∀ x, ‖c x‖ ≤ C * ‖x‖
def ev (c : K →+* N) (ν : N) (a : K⟦X⟧) : N := ∑' k : ℕ, c (coeff k a) * ν ^ k
variable {c : K →+* N} {ν : N}
variable [CompleteSpace N]
end GlobalTheory.HWL.BanachEval



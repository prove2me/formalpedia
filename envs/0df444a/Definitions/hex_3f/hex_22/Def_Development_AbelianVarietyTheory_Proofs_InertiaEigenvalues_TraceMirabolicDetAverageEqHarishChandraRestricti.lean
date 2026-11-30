-- Prove2me | Definitions.hex_3f.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TraceMirabolicDetAverageEqHarishChandraRestricti
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TraceMirabolicDetAverageEqHarishChandraRestricti
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T04:31:35.543069+00:00
-- url     : https://prove2.me/theorems/3f22384a-3589-4bff-9d65-b093ae586060
-- title:
--   Trace Mirabolic Det Average Eq Harish Chandra Restricti
-- statement:
--   Definitions and structural lemmas for Trace Mirabolic Det Average Eq Harish Chandra Restricti, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TraceMirabolicDetAverageEqHarishChandraRestricti.lean

import Mathlib
import Definitions.hex_b5.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesKillsAvg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq GlobalTheory.MirAvg Polynomial
namespace GlobalTheory.ResTr
variable {g : ℕ} [Fact g.Prime]
open Formalism.MainNotions.ArithmeticCylinders
def ColsId {n : ℕ} (M : Mt g (n + 1)) : Prop :=
  ∀ i j : Fin (n + 1), j ≠ Fin.last n → M i j = if i = j then 1 else 0
def RowsId {n : ℕ} (M : Mt g (n + 1)) : Prop :=
  ∀ i j : Fin (n + 1), i ≠ 0 → M i j = if i = j then 1 else 0
end GlobalTheory.ResTr



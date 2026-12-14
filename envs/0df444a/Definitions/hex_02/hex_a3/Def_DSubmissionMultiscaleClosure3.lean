-- Prove2me | Definitions.hex_02.hex_a3.Def_DSubmissionMultiscaleClosure3
-- name    : DSubmissionMultiscaleClosure3
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:45:50.415728+00:00
-- url     : https://prove2.me/theorems/02a3604e-4597-5043-b909-0f523670d78e
-- title:
--   D module Submission.Multiscale.Closure
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_10.hex_6f.Def_DSubmissionAdaptiveNativeLinearMiddleOptimalEnvelope3
import Definitions.hex_ac.hex_38.Def_DSubmissionAdaptiveNativeRectangleAxisEnvelope3
import Definitions.hex_f0.hex_0c.Def_DSubmissionAdaptiveNativeAdaptiveRectangleLedger
import Definitions.hex_52.hex_b0.Def_DSubmissionAdaptiveNativeAdaptiveRootFreeDriver
import Definitions.hex_4c.hex_54.Def_DSubmissionAdaptiveNativeLinearMiddleTightMargin

set_option autoImplicit false

/-! # Closing the ledger with an arbitrary setup coefficient

`AdaptiveRootFreeDriver.normalized_bound_for` fixes the ordinary (setup)
coefficient at `5/8`. The multiscale ledger needs a larger one, so this is the
same closure through `AdaptiveWalshRecurrence.closeRepairFree`, with the
setup coefficient as a parameter. -/

namespace Multiscale.Closure
open AdaptiveDFT AdaptiveDFT.AdaptiveRootFreeDriver
open AdaptiveDFT.AdaptiveWalshRecurrence (logWidth squareRootEnvelope closeRepairFree)
open Finset Filter
noncomputable section

theorem normalized_eq' (L : Ledger) (k : ℕ) :
    normalized L k = ((L.ordinary k+entryToll k : ℕ) : ℝ) / scale k +
      ∑ i ∈ range (L.count k), L.weight k i * normalized L (L.width k i) := by
  have hx (i : ℕ) : (fullWork L (L.width k i) : ℝ) / scale k =
      L.weight k i * normalized L (L.width k i) := by
    unfold Ledger.weight normalized
    field_simp [ne_of_gt (scale_pos _)]
  unfold normalized at ⊢
  rw [fullWork_eq, Ledger.charge]
  push_cast
  rw [add_right_comm, add_div, Finset.sum_div]
  apply congrArg (fun y => (((L.ordinary k : ℝ) + (entryToll k : ℝ)) / scale k) + y)
  apply sum_congr rfl
  intro i _
  change _ = L.weight k i * normalized L (L.width k i)
  exact hx i

theorem normalized_bound_gen (L : Ledger) {rho a s C : ℝ}
    (hrho : 0 ≤ rho) (hC : 0 ≤ C) (hSetup : s < C)
    (hMargin : a + C * Real.sqrt rho < C)
    (h : ∀ᶠ k : ℕ in atTop,
      ((L.ordinary k+entryToll k : ℕ) : ℝ) ≤ scale k * squareRootEnvelope s k ∧
      (∀ i < L.count k, logWidth (L.width k i) ≤ rho * logWidth k) ∧
      (∑ i ∈ range (L.count k), L.weight k i) ≤ squareRootEnvelope a k) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ k, normalized L k ≤ M * squareRootEnvelope C k := by
  apply closeRepairFree (normalized L) L.count L.width L.weight rho s a C
    hrho hC hSetup hMargin
  filter_upwards [h] with k hk
  rcases hk with ⟨hOrd,hWidth,hSum⟩
  refine ⟨?_, ?_, hSum⟩
  · rw [normalized_eq']
    have hx : ((L.ordinary k+entryToll k : ℕ) : ℝ) / scale k ≤ squareRootEnvelope s k :=
      (div_le_iff₀ (scale_pos k)).mpr (by rw [mul_comm]; exact hOrd)
    exact add_le_add_left hx _
  · intro i hi
    have hin := mem_range.mp hi
    exact ⟨div_nonneg (scale_pos _).le (scale_pos _).le, L.descends k i hin, hWidth i hin⟩

end
end Multiscale.Closure



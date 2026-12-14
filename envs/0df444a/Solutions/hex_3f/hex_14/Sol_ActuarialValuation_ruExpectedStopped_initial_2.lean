-- Prove2me | solution 2 for ActuarialValuation.ruExpectedStopped_initial
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:20:05.944161+00:00
-- url     : https://prove2.me/submissions/4f14bddb-1691-4299-897e-3908a5424cd9

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Definitions.hex_b3.hex_3a.Def_actuarial_ruExpectedStopped
import Definitions.hex_bd.hex_00.Def_actuarial_ruMean
open ActuarialValuation
theorem solution {m : ℕ} (p : Fin m → ℝ) (X : ℕ → Fin m → ℝ) (τ : Fin m → ℕ) : ruExpectedStopped p X τ 0 = ruMean p (X 0) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold ruExpectedStopped; try unfold ruMean; first | rfl | omega | ring | norm_num | simp_all | grind)

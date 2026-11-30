-- Prove2me | Definitions.hex_e8.hex_a5.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Coefficients
-- name    : V7_Proofs_Stage4AboveTwoFinalTrial_Coefficients
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:54:24.711692+00:00
-- url     : https://prove2.me/theorems/e8a561aa-0427-44b0-ae8c-017c3fd5adea
-- title:
--   Coefficients
-- statement:
--   Definitions and structural lemmas for Coefficients, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwoFinalTrial/Coefficients.lean

import Definitions.hex_a5.hex_b2.Def_V7_Proofs_Stage4AboveTwoDualPhase_AnalyticPrefix
import Definitions.hex_c6.hex_89.Def_V7_Proofs_Stage3BelowTwoS3F_Machine
set_option autoImplicit true
open scoped BigOperators
namespace V7.Stage4AboveTwoFinalTrial
noncomputable def weight (p eta : ℝ) (n : ℕ) : ScalarSeq :=
  Stage4AboveTwoDualPhase.plateauU p eta n
noncomputable def increment (p eta : ℝ) (n : ℕ) : ScalarSeq :=
  Stage4AboveTwoDualPhase.plateauDw p eta n
noncomputable def alpha (p eta : ℝ) (n : ℕ) : ScalarMatrix := fun row i =>
  if h : 0 < row ∧ row ≤ n then
    if i = row - 1 then increment p eta n (row - 1) else 0
  else 0
noncomputable def coeffC (p eta : ℝ) (n : ℕ) : ScalarMatrix
  | 0, i => if i = 0 then 1 else 0
  | k + 1, i =>
      (weight p eta n k / weight p eta n (k + 1)) * coeffC p eta n k i +
      ((increment p eta n (k + 1) + increment p eta n k) /
        weight p eta n (k + 1)) * (if i = k + 1 then 1 else 0) -
      (increment p eta n k / weight p eta n (k + 1)) *
        (if i = k then 1 else 0)
noncomputable def coeffB (p eta : ℝ) (n : ℕ) : ScalarMatrix
  | 0, i => if i = 0 then -1 else 0
  | k + 1, i => coeffC p eta n k i - coeffC p eta n (k + 1) i
end V7.Stage4AboveTwoFinalTrial



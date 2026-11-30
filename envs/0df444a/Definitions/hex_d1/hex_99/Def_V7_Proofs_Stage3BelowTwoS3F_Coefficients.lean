-- Prove2me | Definitions.hex_d1.hex_99.Def_V7_Proofs_Stage3BelowTwoS3F_Coefficients
-- name    : V7_Proofs_Stage3BelowTwoS3F_Coefficients
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T15:07:03.744641+00:00
-- url     : https://prove2.me/theorems/d1994440-0a48-4492-b7ed-f5bebdd93352
-- title:
--   Coefficients
-- statement:
--   Definitions and structural lemmas for Coefficients, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/Coefficients.lean

import Definitions.hex_9a.hex_df.Def_V7_Proofs_Stage3BelowTwoResumeS3E_GuardScaling
set_option autoImplicit true
open scoped BigOperators
namespace V7.Stage3BelowTwoS3F
noncomputable def weight (n k : ℕ) : ℝ :=
  if k < n then (((k : ℝ) + 1) ^ (2 : ℕ)) / 4
  else if k = n then ((n : ℝ) ^ (2 : ℕ)) / 4
  else 0
noncomputable def increment (n k : ℕ) : ℝ :=
  if k < n then weight n k - (if k = 0 then 0 else weight n (k - 1)) else 0
noncomputable def alpha (n : ℕ) : ScalarMatrix := fun row i =>
  if h : 0 < row ∧ row ≤ n then
    if i = row - 1 then increment n (row - 1) else 0
  else 0
noncomputable def coeffC (n : ℕ) : ScalarMatrix
  | 0, i => if i = 0 then 1 else 0
  | k + 1, i =>
      (weight n k / weight n (k + 1)) * coeffC n k i +
      ((increment n (k + 1) + increment n k) / weight n (k + 1)) *
        (if i = k + 1 then 1 else 0) -
      (increment n k / weight n (k + 1)) * (if i = k then 1 else 0)
noncomputable def coeffB (n : ℕ) : ScalarMatrix
  | 0, i => if i = 0 then -1 else 0
  | k + 1, i => coeffC n k i - coeffC n (k + 1) i
end V7.Stage3BelowTwoS3F



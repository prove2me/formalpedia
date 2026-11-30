-- Prove2me | solution 1 for V7.Stage3BelowTwoS3F.calls_first_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:31:35.967869+00:00
-- url     : https://prove2.me/submissions/746872f5-d974-44ff-81d6-799c87b9e871

import Definitions.hex_84.hex_0c.Def_V7_Proofs_Stage3BelowTwoS3F_Contract
import Definitions.hex_3d.hex_d9.Def_V7_Proofs_Stage3BelowTwoS3F_Bounds
import Theorems.hex_af.hex_05.Thm_V7_Stage1E03_fullShape_calls_le
import Theorems.hex_b1.hex_22.Thm_V7_Stage3BelowTwoS3F_fullShape_calls_le


set_option autoImplicit true
open V7 V7.Stage3BelowTwoS3F
namespace V7.Stage3BelowTwoS3F
theorem _root_.solution (hp : 1 < p) (heps : 0 < eps)
    (hM : 0 < M) (hD : 0 < D)
    (hshape : FullShape p eps M D x0 oracle report m₁ m₂) :
    (report.calls : ℝ) ≤
      4 * Real.sqrt (M * D / ((p - 1) * eps)) + 2 := by
  have hcallsNat := fullShape_calls_le hshape
  have hcallsReal : (report.calls : ℝ) ≤
      (2 * horizon p eps M D : ℕ) := by exact_mod_cast hcallsNat
  have hratio : 0 ≤ M * D / ((p - 1) * eps) := by positivity
  have hnlt := Nat.ceil_lt_add_one
    (show 0 ≤ 2 * Real.sqrt (M * D / ((p - 1) * eps)) by positivity)
  change (horizon p eps M D : ℝ) <
    2 * Real.sqrt (M * D / ((p - 1) * eps)) + 1 at hnlt
  push_cast at hcallsReal
  linarith
end V7.Stage3BelowTwoS3F

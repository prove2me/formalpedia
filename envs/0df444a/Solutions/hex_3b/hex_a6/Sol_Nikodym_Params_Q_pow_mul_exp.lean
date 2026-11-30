-- Prove2me | solution 1 for Nikodym.Params.Q_pow_mul_exp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:54:48.525021+00:00
-- url     : https://prove2.me/submissions/0a9e3370-d9db-4b40-bc26-37d9957df244

import Mathlib
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters

set_option autoImplicit true
noncomputable section
open Finset Real
open Nikodym
open Nikodym.Params
variable (n q : ℕ)
variable {n q}
namespace Nikodym.Params
theorem _root_.solution {i j : ℕ} (hji : j ≤ i) :
    Q n q j ^ (n * 2 ^ i) = (Q n q j ^ (n * 2 ^ j)) ^ (2 ^ (i - j)) := by
  rw [← pow_mul]
  congr 1
  calc
    n * 2 ^ i = n * 2 ^ (j + (i - j)) := by rw [Nat.add_sub_of_le hji]
    _ = n * (2 ^ j * 2 ^ (i - j)) := by rw [pow_add]
    _ = n * 2 ^ j * 2 ^ (i - j) := by ring
end Nikodym.Params

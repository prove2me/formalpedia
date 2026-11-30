-- Prove2me | solution 1 for P2M_BN___add_a0_ne_zero_0566909c5143
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:22:30.10541+00:00
-- url     : https://prove2.me/submissions/6287e460-f072-4b51-a43a-f001764b9d8a

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_7b.hex_d8.Def_BN_Kernel_SM
import Mathlib.Tactic


set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)
theorem _root_.solution (γ : ℝ) (hq : ∀ i, 0 < q i) (hγ : 0 < γ) : γ + a0 t q ≠ 0  := by
  have h00 : 𝒜 t q 0 0 = a0 t q := by
    simp [𝒜, a0, m, v, Matrix.sum_apply, Matrix.vecMulVec_apply]
  have : 1 ≤ a0 t q := by
    have : 0 ≤ m t q 0 := Finset.sum_nonneg fun i _ => by simp [(hq i).le]
    unfold a0; linarith
  positivity




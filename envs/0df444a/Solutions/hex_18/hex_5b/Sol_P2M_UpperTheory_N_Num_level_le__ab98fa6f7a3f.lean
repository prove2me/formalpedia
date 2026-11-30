-- Prove2me | solution 1 for P2M_UpperTheory_N_Num_level_le__ab98fa6f7a3f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T23:45:11.633827+00:00
-- url     : https://prove2.me/submissions/a588faa0-cc7c-4510-87c9-22671fbdece5

import Mathlib
import Definitions.hex_2e.hex_ba.Def_Development_AutomorphicArithmetic_ResidueCharacters_NumParameters
import Definitions.hex_d5.hex_cf.Def_Development_AutomorphicArithmetic_ResidueCharacters_NumBounds
import Definitions.hex_3f.hex_65.Def_Development_AutomorphicArithmetic_ResidueCharacters_NumCost
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism Formalism.BasicNotions
open UpperTheory UpperTheory.N UpperTheory.N.Num
variable {D : D7}
namespace UpperTheory.N.Num
theorem _root_.solution (D : D7) {l : ℕ} (hl : l.Prime)
    (hfac : D.host.condN.factorization l = D.host.QS.factorization l) {x C : ℝ} (hx : 1 ≤ Real.log x) (hx0 : 0 < x) (hC : 1 ≤ C)
    (hn : (D.R.n : ℝ) ≤ x ^ C) : ((max 1 (D.host.condN.factorization l) : ℕ) : ℝ) ≤ 3 * C * Real.log x := by
  rw [hfac]
  have hCx : 1 ≤ C * Real.log x := one_le_mul_of_one_le_of_one_le hC hx
  have h1 : 2 ^ D.host.QS.factorization l ≤ D.R.n ^ 2 :=
    (Nat.pow_le_pow_left hl.two_le _).trans
      ((Nat.le_of_dvd D.host.QS_pos (Nat.ordProj_dvd _ _)).trans D.host.QS_le)
  have h2 : (2 : ℝ) ^ D.host.QS.factorization l ≤ (x ^ C) ^ 2 := by
    have : ((2 : ℝ)) ^ D.host.QS.factorization l ≤ (D.R.n : ℝ) ^ 2 := by exact_mod_cast h1
    exact this.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hn 2)
  have h3 := Real.log_le_log (by positivity) h2
  rw [Real.log_pow, Real.log_pow, Real.log_rpow hx0] at h3
  have h4 := Real.log_two_gt_d9
  have h5 : (D.host.QS.factorization l : ℝ) ≤ 3 * C * Real.log x := by
    have h0 : (0 : ℝ) ≤ D.host.QS.factorization l := Nat.cast_nonneg _
    push_cast at h3
    nlinarith
  rw [Nat.cast_max]
  refine max_le ?_ h5
  push_cast
  linarith
end UpperTheory.N.Num

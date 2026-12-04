-- Prove2me | solution 2 for UpperTheory.N.Num.cBL_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:35:33.389831+00:00
-- url     : https://prove2.me/submissions/476a6cef-bd59-4e3b-a8e0-defb64153ef3

import Definitions.hex_9f.hex_9d.Def_Development_AutomorphicArithmetic_ResidueCharacters_InvariantsKilledOverCyclotomicAlt
import Definitions.hex_d5.hex_cf.Def_Development_AutomorphicArithmetic_ResidueCharacters_NumBounds
import Definitions.hex_46.hex_f0.Def_Development_AutomorphicArithmetic_ResidueCharacters_CyclotomicWeightExponentLe
import Theorems.hex_e7.hex_ab.Thm_UpperTheory_N_Num_lamN_le
import Theorems.hex_5a.hex_d8.Thm_UpperTheory_N_Num_one_le_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.N UpperTheory.N.Num
variable {l N h : ℕ} {y : ℝ}
namespace UpperTheory.N.Num
theorem _root_.solution (hl : 2 ≤ l) (hy : 1 ≤ y) (hh : (h : ℝ) ≤ 4 * y) (hN : (N : ℝ) ≤ 8 * y) {n t : ℕ} {a : ℝ}
    (ha : 1 ≤ a) (hn : (n : ℝ) ≤ 2 * a) (ht : 1 ≤ t) :
    (cBL l N h n t : ℝ) ≤ 1000 * t * a * lam l (sN l N) y := by
  have h1 := lamN_le hl hy hh hN
  have hΛ := one_le_lam (s := sN l N) hl hy
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  unfold cBL
  push_cast
  calc (40 : ℝ) * (t + 1) * (n + 1) * lamN l N h ≤ 40 * (2 * t) * (3 * a) * (3 * lam l (sN l N) y) := by
        gcongr <;> linarith
    _ = 720 * (t * a * lam l (sN l N) y) := by ring
    _ ≤ 1000 * (t * a * lam l (sN l N) y) := by gcongr; norm_num
    _ = _ := by ring
end UpperTheory.N.Num

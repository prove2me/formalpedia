-- Prove2me | solution 1 for AesGcmDebianAll.Bs.ev_var_bs
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T08:35:38.778382+00:00
-- url     : https://prove2.me/submissions/53f5d5a4-f982-45af-8864-3de439462bba

import Mathlib.Tactic.IntervalCases
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_78.hex_c0.Def_BsD000

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MathLin
/-! # A symbolic GF(2)-linear evaluator for the vector segments

Each register bit is tracked as an optional linear form: a `Nat` whose set bits name the
variables XORed together (variable `128 n + i` is bit `i` of the input register `n`, variable
`4096 + 128 j + i` is bit `i` of the environment entry `j`, variable `CI` is the constant `1`).
`none` means "unknown".  `symRun` is computed by the kernel; `symRun_sound` relates it to
`runOps`. -/

set_option autoImplicit false

namespace AesGcmDebianAll.Bs

open AesGcmDebian AesGcmDebian.Fips197

theorem evalF_pow (σ : Nat → Bool) (N v : Nat) : evalF σ N (2 ^ v) = (decide (v < N) && σ v) := by
  induction N with
  | zero => simp [evalF]
  | succ N ih =>
    simp only [evalF, ih, Nat.testBit_two_pow]
    by_cases h : v = N
    · subst h; simp
    · have : ¬ N = v := fun e => h e.symm
      by_cases h2 : v < N
      · simp [h2, h, show v < N + 1 by omega]
      · simp [h2, h, show ¬ v < N + 1 by omega]

theorem ev_var_bs_oai (V0 : VF) (env : Nat → BitVec 128) (n i : Nat) (hn : n < 32) (hi : i < 128) :
    ev V0 env (2 ^ (128 * n + i)) = (V0 n).getLsbD i := by
  simp only [ev, evalF_pow, sig, NV, CI]
  have h1 : 128 * n + i < 8192 := by omega
  have h2 : ¬ 128 * n + i = 8000 := by omega
  have h3 : 128 * n + i < 4096 := by omega
  have h4 : (128 * n + i) / 128 = n := by omega
  have h5 : (128 * n + i) % 128 = i := by omega
  simp [h1, h2, h3, h4, h5]

/-! ## The symbolic operations -/

/-! ## Soundness -/

/-! ## Initial states -/

end AesGcmDebianAll.Bs
end

theorem solution : type_of% @AesGcmDebianAll.Bs.ev_var_bs_oai := @AesGcmDebianAll.Bs.ev_var_bs_oai

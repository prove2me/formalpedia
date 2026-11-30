-- Prove2me | solution 1 for GlobalTheory.HookSchur.map_hs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:58:33.620565+00:00
-- url     : https://prove2.me/submissions/8ced148c-d2c6-44ec-a4cb-ee45dea1a44b

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_f0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookDeterminantRatio
import Theorems.hex_70.hex_a0.Thm_GlobalTheory_HookSchur_hs_zero_length
import Theorems.hex_8d.hex_82.Thm_GlobalTheory_HookSchur_hs_zero_variables
import Theorems.hex_04.hex_9b.Thm_GlobalTheory_HookSchur_hs_succ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.DegreeFormula
open GlobalTheory GlobalTheory.HookSchur
variable {R : Type} [CommRing R] (x : ℕ → R)
namespace GlobalTheory.HookSchur
theorem _root_.solution {T : Type} [CommRing T] (f : R →+* T) (N : ℕ) (hx : ∀ i < N, f (x i) = 1) :
    ∀ a r, f (hs x N a r) = (((N + a - 1).choose (a + r) * (a + r - 1).choose r : ℕ) : T) := by
  have base : ∀ N r, f (hs x N 0 r) =
      (((N + 0 - 1).choose (0 + r) * (0 + r - 1).choose r : ℕ) : T) := by
    intro N r
    rw [hs_zero_length]
    split_ifs with h
    · subst h; simp
    · rw [Nat.choose_eq_zero_of_lt (n := 0 + r - 1) (by omega)]; simp
  induction N with
  | zero =>
    intro a r
    cases a with
    | zero => exact base _ _
    | succ a => rw [hs_zero_variables, Nat.choose_eq_zero_of_lt (n := 0 + (a + 1) - 1) (by omega)]; simp
  | succ N ih =>
    intro a r
    have ih' := ih fun i hi => hx i (by omega)
    have hN := hx N (by omega)
    induction a with
    | zero => exact base _ _
    | succ a iha =>
      rw [hs_succ, map_add, map_add, map_mul, iha, ih', hN]
      have e1 : N + 1 + a - 1 = N + a := by omega
      have e2 : N + (a + 1) - 1 = N + a := by omega
      have e3 : N + 1 + (a + 1) - 1 = N + a + 1 := by omega
      have e4 : a + 1 + r = a + r + 1 := by omega
      rw [e1, e2, e3, e4, Nat.choose_succ_succ' (N + a) (a + r), Nat.add_sub_cancel]
      cases r with
      | zero => simp
      | succ r =>
        rw [if_neg (Nat.succ_ne_zero r), map_mul, ih', hN, e2]
        have e5 : a + 1 + (r + 1 - 1) = a + (r + 1) := by omega
        have e6 : a + (r + 1) - 1 = a + r := by omega
        have e7 : (a + (r + 1)).choose (r + 1) = (a + r).choose r + (a + r).choose (r + 1) :=
          Nat.choose_succ_succ' (a + r) r
        rw [e5, e6, e7, Nat.add_sub_cancel]
        push_cast; ring
end GlobalTheory.HookSchur

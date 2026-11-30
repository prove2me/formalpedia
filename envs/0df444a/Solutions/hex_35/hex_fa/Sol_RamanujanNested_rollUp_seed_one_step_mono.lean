-- Prove2me | solution 1 for RamanujanNested.rollUp_seed_one_step_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T06:57:15.489491+00:00
-- url     : https://prove2.me/submissions/ddd93be5-743e-4852-80c6-26f00f26e962

module
public import Definitions.hex_20.hex_47.Def_RamanujanNested_Defs
public import Definitions.hex_5f.hex_11.Def_RamanujanNested_Monotone
public import Theorems.hex_bc.hex_36.Thm_RamanujanNested_rollUp_succ


set_option autoImplicit true
@[expose] public section
open RamanujanNested
namespace RamanujanNested
theorem _root_.solution :
    ∀ (N : ℕ) (a : ℕ → ℝ), (∀ k, 0 ≤ a k) → rollUp a 1 N ≤ rollUp a 1 (N + 1) := by
  intro N
  induction N with
  | zero =>
    intro a ha
    rw [rollUp_succ]
    have h1 : rollUp (fun k => a (k + 1)) 1 0 = (1 : ℝ) := rfl
    rw [h1]
    have ha1 : 0 ≤ a 1 := ha 1
    have hle : (1 : ℝ) ≤ 1 + a 1 * 1 := by nlinarith
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + a 1 * 1) := Real.sqrt_le_sqrt hle
  | succ n ih =>
    intro a ha
    have ha_shift : ∀ k, 0 ≤ (fun k => a (k + 1)) k := fun k => ha (k + 1)
    have ih_shift := ih (fun k => a (k + 1)) ha_shift
    rw [rollUp_succ, rollUp_succ]
    have ha1 : 0 ≤ a 1 := ha 1
    have hstep : 1 + a 1 * rollUp (fun k => a (k + 1)) 1 n ≤
        1 + a 1 * rollUp (fun k => a (k + 1)) 1 (n + 1) := by
      have := mul_le_mul_of_nonneg_left ih_shift ha1
      linarith
    exact Real.sqrt_le_sqrt hstep
end RamanujanNested

-- Prove2me | solution 1 for RamanujanNested.rollUp_mono_seed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T06:57:15.940082+00:00
-- url     : https://prove2.me/submissions/5c716ec8-4ec9-4ddd-9338-5b6d38751c5a

module
public import Definitions.hex_20.hex_47.Def_RamanujanNested_Defs
public import Definitions.hex_5f.hex_11.Def_RamanujanNested_Monotone
public import Theorems.hex_bc.hex_36.Thm_RamanujanNested_rollUp_succ


set_option autoImplicit true
@[expose] public section
open RamanujanNested
namespace RamanujanNested
theorem _root_.solution :
    ∀ (d : ℕ) (a : ℕ → ℝ), (∀ k, 0 ≤ a k) → ∀ (T1 T2 : ℝ), T1 ≤ T2 →
      rollUp a T1 d ≤ rollUp a T2 d := by
  intro d
  induction d with
  | zero => intro a _ T1 T2 hT; exact hT
  | succ n ih =>
    intro a ha T1 T2 hT
    rw [rollUp_succ, rollUp_succ]
    have ha_shift : ∀ k, 0 ≤ (fun k => a (k + 1)) k := fun k => ha (k + 1)
    have ih_shift := ih (fun k => a (k + 1)) ha_shift T1 T2 hT
    have ha1 : 0 ≤ a 1 := ha 1
    have hmul : a 1 * rollUp (fun k => a (k + 1)) T1 n ≤
        a 1 * rollUp (fun k => a (k + 1)) T2 n :=
      mul_le_mul_of_nonneg_left ih_shift ha1
    exact Real.sqrt_le_sqrt (by linarith [hmul])
end RamanujanNested

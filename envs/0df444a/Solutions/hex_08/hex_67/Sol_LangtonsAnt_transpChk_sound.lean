-- Prove2me | solution 1 for LangtonsAnt.transpChk_sound
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:33:28.591859+00:00
-- url     : https://prove2.me/submissions/876c7e14-a035-4178-bb42-5afcb5873dfa

import Definitions.hex_35.hex_f6.Def_LangtonsAnt_CheckerMany
import Theorems.hex_7c.hex_9f.Thm_LangtonsAnt_Perp_scaled
import Theorems.hex_ef.hex_ba.Thm_LangtonsAnt_SDrift_opp_of_oppB
import Theorems.hex_83.hex_2a.Thm_LangtonsAnt_Transp_above
import Theorems.hex_4a.hex_61.Thm_LangtonsAnt_Transp_below
import Theorems.hex_f9.hex_6f.Thm_LangtonsAnt_Transp_perp
import Theorems.hex_6e.hex_64.Thm_LangtonsAnt_perp_of_dot

/-
A checker for guards of stacks of stretches (`StretchMany.lean`).

`Checker.lean` tests the guards of one stretch and of two stretches. Here the number of stretches
is arbitrary, and two of them may have opposite directions. The function `checkL` reads the
stretches (the drift and the white interval of each, the outermost first), the black cells of the
base state and a guard (the drift of the final highway, the number of the block of the
certificate, and the rules with the numbers of their blocks), and tests every hypothesis of every
rule of `GuardedL`. Soundness (`checkL_sound`): if the function returns `true`, every member of
the family reaches the highway, whatever the numbers of periods of the stretches are.

The tests of the single rules are those of `Checker.lean`, in the form of `Lanes.lean`: for a block of
any length, and for a stretch by several periods at a time (an `SDrift`). What is new are the tests
of the mutual position of the stretches: `transpChk` (transparency), `stackedChk`, `safeChk` and
`sideChk`. Two stretches may be perpendicular, with any numbers of periods; equal, as drifts and in
the number of periods; or opposite, if both are stretches by one period.
-/

namespace LangtonsAnt

/-! ### Stretches, as the checker sees them -/

/-! ### The mutual position of two stretches -/

theorem SDrift.perp_of_perpB {a b : SDrift} (h : a.perpB b = true) : Perp a.lvl b.lvl :=
  (perp_of_dot (of_decide_eq_true h)).scaled a.p_pos b.p_pos

section

variable {q : Nat} {b : Block} {τ : State} (hb : b.OkQ q τ)

include hb

end

/-! ### The rules -/

section Rules

variable {b : Block} {τ : State} (hb : b.Ok τ) (ν : Nat → Nat) {σ : State} {As₀ : List Layer} {K : Nat}
  {bs : List Spec} {a : Spec} {inner : List Spec} {t : Int}

include hb

end Rules

/-! ### The loop -/

/-! ### Families -/

end LangtonsAnt

open LangtonsAnt in
theorem solution {d : SDrift} {lo hi : Int} {c : Spec} (ν : Nat → Nat)
    (h : transpChk d lo hi c = true) : Transp d.lvl lo hi (c.layer ν) := by
  unfold transpChk at h
  by_cases h1 : d.perpB c.d = true
  · exact Transp.perp (A := c.layer ν) (SDrift.perp_of_perpB h1) lo hi
  · rw [if_neg h1] at h
    by_cases h2 : d = c.d
    · rw [if_pos h2] at h
      have h' := of_decide_eq_true h
      subst h2
      exact Transp.above (A := c.layer ν) h'.1 h'.2
    · rw [if_neg h2, Bool.and_eq_true] at h
      have h' := of_decide_eq_true h.2
      exact Transp.below (A := c.layer ν) (SDrift.opp_of_oppB h.1) h'.1 h'.2

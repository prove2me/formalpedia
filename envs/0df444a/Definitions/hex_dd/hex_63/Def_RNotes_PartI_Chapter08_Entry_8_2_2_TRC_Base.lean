-- Prove2me | Definitions.hex_dd.hex_63.Def_RNotes_PartI_Chapter08_Entry_8_2_2_TRC_Base
-- name    : RNotes_PartI_Chapter08_Entry_8_2_2_TRC_Base
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T23:32:45.884985+00:00
-- url     : https://prove2.me/theorems/dd63edd8-7f24-5ed2-bec9-9f6cf724c37c
-- title:
--   Lost Notebook formalization support module PartI.Chapter08.Entry_8_2_2_TRC_Base
-- statement:
--   Support module `RNotes.PartI.Chapter08.Entry_8_2_2_TRC_Base` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 4 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter08.Entry_8_2_2_TRC_Base of the rnote repository at 10f18208.

import Definitions.hex_c8.hex_8b.Def_RNotes_PartI_Chapter08_Entry_8_2_2_Continuant
import Definitions.hex_9f.hex_15.Def_RNotes_PartI_Chapter08_Entry_8_3_1_EventualRegular
import Definitions.hex_96.hex_ea.Def_RNotes_PartI_Chapter08_Entry_8_2_2_Omega

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Entry 8.2.2: cycle-free copy of the terminal row (base)

`Entry_8_2_2_EventualRegularGeneral.terminalRow_eventually_ne` was proved downstream
(`Entry_8_2_2_TerminalRowSmallJ.terminalRow_eventually_ne'`), but that chain imports
`Entry_8_2_2_EventualRegularGeneral` itself, so the statement file could not use it.
This file and the `Entry_8_2_2_TRC_TerminalRow*` files are verbatim copies of that chain
(namespaces renamed `TerminalRow* ↦ TRC_TerminalRow*`), rebased on this file, which contains a
verbatim copy of the definition `terminalRow` and of its three identities from
`Entry_8_2_2_EventualRegularGeneral`. The copied `terminalRow` has the identical body, so the
final result applies to the original definition by unfolding.
-/

namespace RNotes.PartI.Chapter08.Entry_8_2_2_TRC_Base

open Filter Topology
open RNotes.PartI.Chapter08.Entry_8_2_2
open RNotes.PartI.Chapter08.Entry_8_2_2_Continuant
open RNotes.PartI.Chapter08.Entry_8_3_1_EventualRegular
open scoped BigOperators

noncomputable def terminalRow (q a : ℂ) (m j : ℕ) : ℂ :=
  U rVal q j * Vt q a (m + 1) - V sVal q j * Ut q a (m + 1)

/-! ## Terminal row identities -/

/-- The terminal row satisfies the continuant recurrence in j. -/
theorem terminalRow_recurrence
    (q a : ℂ) (hq : ‖q‖ < 1) (m j : ℕ) :
    terminalRow q a m (j + 2) =
      (1 + q ^ (j + 1)) * terminalRow q a m (j + 1) -
        terminalRow q a m j := by
  unfold terminalRow
  rw [U_recurrence_all rVal q rVal_ne_zero hq rVal_norm_one rVal_poly j,
      V_recurrence_all sVal q sVal_ne_zero hq sVal_norm_one sVal_poly j]
  ring

/-- At j = m, the terminal row equals the Casoratian value sVal - rVal. -/
theorem terminalRow_at_m
    (q a : ℂ) (hq : ‖q‖ < 1) (m : ℕ) :
    terminalRow q a m m = sVal - rVal := by
  unfold terminalRow Ut Vt
  -- Simplify (m + 1 - 1) to m
  simp [Nat.add_sub_cancel]
  -- terminalRow q a m m = U(rVal, m) * Vt(q,a,m+1) - V(sVal, m) * Ut(q,a,m+1)
  --                   = U(rVal, m) * (V(sVal, m+1) + a * V(sVal, m))
  --                   - V(sVal, m) * (U(rVal, m+1) + a * U(rVal, m))
  --                   = U(rVal, m) * V(sVal, m+1) + a * U(rVal, m) * V(sVal, m)
  --                   - V(sVal, m) * U(rVal, m+1) - a * V(sVal, m) * U(rVal, m)
  --                   = U(rVal, m) * V(sVal, m+1) - V(sVal, m) * U(rVal, m+1)
  --                   = casoratian(U, V)(m+1)
  --                   = UV_casoratian q = sVal - rVal
  have h1 : U rVal q m * (V sVal q (m + 1) + a * V sVal q m) -
            V sVal q m * (U rVal q (m + 1) + a * U rVal q m) =
        U rVal q m * V sVal q (m + 1) - V sVal q m * U rVal q (m + 1) := by
    ring
  rw [h1]
  -- Now we have U(rVal, m) * V(sVal, m+1) - V(sVal, m) * U(rVal, m+1)
  -- This is casoratian(U, V)(m+1) = UV_casoratian q
  -- casoratian X Y N = X (N-1) * Y N - X N * Y (N-1)
  -- So casoratian (U rVal q) (V sVal q) (m+1) = U(rVal, m) * V(sVal, m+1) - U(rVal, m+1) * V(sVal, m)
  have h2 : U rVal q m * V sVal q (m + 1) - V sVal q m * U rVal q (m + 1) =
      U rVal q m * V sVal q (m + 1) - U rVal q (m + 1) * V sVal q m := by
    ring
  rw [h2]
  have h3 : U rVal q m * V sVal q (m + 1) - U rVal q (m + 1) * V sVal q m =
      casoratian (U rVal q) (V sVal q) (m + 1) := by
    unfold casoratian
    simp [Nat.add_sub_cancel]
  rw [h3]
  -- The Casoratian is constant, so casoratian(U, V)(m+1) = casoratian(U, V)(1) = UV_casoratian q
  have h4 : casoratian (U rVal q) (V sVal q) (m + 1) = UV_casoratian q := by
    simp [UV_casoratian]
    -- Use UV_casoratian_constant to show casoratian is constant
    have h_const : ∀ N, casoratian (U rVal q) (V sVal q) (N + 1) = casoratian (U rVal q) (V sVal q) 1 := by
      intro N
      induction N with
      | zero => rfl
      | succ N ih =>
        change casoratian (U rVal q) (V sVal q) (N + 2) = _
        rw [UV_casoratian_constant q hq N, ih]
    rw [h_const m]
  rw [h4]
  -- UV_casoratian q = sVal - rVal
  rw [UV_casoratian_eq q hq]

/-- At j = m+1, the terminal row equals -a times the value at j = m. -/
theorem terminalRow_terminal
    (q a : ℂ) (hq : ‖q‖ < 1) (m : ℕ) :
    terminalRow q a m (m + 1) = -a * terminalRow q a m m := by
  unfold terminalRow Ut Vt
  -- terminalRow q a m (m+1) = U(rVal, m+1) * Vt(q,a,m+1) - V(sVal, m+1) * Ut(q,a,m+1)
  --                         = U(rVal, m+1) * (V(sVal, m+1) + a * V(sVal, m))
  --                         - V(sVal, m+1) * (U(rVal, m+1) + a * U(rVal, m))
  -- Simplify to: -a * (U(rVal, m) * V(sVal, m+1) - V(sVal, m) * U(rVal, m+1))
  have h1 : U rVal q (m + 1) * (V sVal q (m + 1) + a * V sVal q (m + 1 - 1)) -
            V sVal q (m + 1) * (U rVal q (m + 1) + a * U rVal q (m + 1 - 1)) =
        -a * (U rVal q m * V sVal q (m + 1) - V sVal q m * U rVal q (m + 1)) := by
    simp only [Nat.add_sub_cancel]
    ring
  rw [h1]
  -- Now show that (U(rVal, m) * V(sVal, m+1) - V(sVal, m) * U(rVal, m+1))
  -- equals terminalRow q a m m
  have h2 : terminalRow q a m m =
        U rVal q m * V sVal q (m + 1) - V sVal q m * U rVal q (m + 1) := by
    unfold terminalRow Ut Vt
    simp only [Nat.add_sub_cancel]
    ring
  rw [←h2]
  unfold terminalRow Ut Vt at *
  simp only [Nat.add_sub_cancel]

end RNotes.PartI.Chapter08.Entry_8_2_2_TRC_Base



-- Prove2me | Definitions.hex_a7.hex_30.Def_RNotes_PartI_Chapter08_Entry_8_2_2_TRC_TerminalRowLargeJ
-- name    : RNotes_PartI_Chapter08_Entry_8_2_2_TRC_TerminalRowLargeJ
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T23:39:22.677134+00:00
-- url     : https://prove2.me/theorems/a7305fda-7b53-5c54-b253-1efffbb714a7
-- title:
--   Lost Notebook formalization support module PartI.Chapter08.Entry_8_2_2_TRC_TerminalRowLargeJ
-- statement:
--   Support module `RNotes.PartI.Chapter08.Entry_8_2_2_TRC_TerminalRowLargeJ` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 3 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter08.Entry_8_2_2_TRC_TerminalRowLargeJ of the rnote repository at 10f18208.

import Definitions.hex_ad.hex_ce.Def_RNotes_PartI_Chapter08_Entry_8_2_2_TRC_TerminalRowBound
import Definitions.hex_d9.hex_a7.Def_RNotes_PartI_Chapter08_Entry_8_2_2_TRC_TerminalRowNegOne
import Definitions.hex_6f.hex_87.Def_RNotes_PartI_Chapter08_Entry_8_2_2_TRC_TerminalRowFixed

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Entry 8.2.2: large-`j` regime for every parameter `a`

Combines the generic, `a = 0` and `a = -1` large-`j` results; for `a = -1` the finitely
many small gaps `k < K₀` are handled by the fixed-gap lemma `tp_eventually_ne_fixed`.
-/

open Filter Topology

namespace RNotes.PartI.Chapter08.Entry_8_2_2_TRC_TerminalRowLargeJ

open RNotes.PartI.Chapter08.Entry_8_2_2_TRC_TerminalRow
open RNotes.PartI.Chapter08.Entry_8_2_2_TRC_TerminalRowBound
open RNotes.PartI.Chapter08.Entry_8_2_2_TRC_TerminalRowExceptional

/-- `a = -1`: eventually in `j`, every gap `k` is nonzero. -/
theorem tp_eventually_ne_negone (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    ∀ᶠ j : ℕ in atTop, ∀ k : ℕ, tp q (-1) k (q ^ j) ≠ 0 := by
  obtain ⟨K₀, hK⟩ := tp_eventually_ne_negone_large q hq hq0
  have hsmall : ∀ᶠ j : ℕ in atTop, ∀ k ∈ Finset.range K₀, tp q (-1) k (q ^ j) ≠ 0 :=
    (Finset.eventually_all (Finset.range K₀)).2 fun k _ => tp_eventually_ne_fixed q (-1) hq hq0 k
  filter_upwards [hK, hsmall] with j hj1 hj2 k
  by_cases hk : K₀ ≤ k
  · exact hj1 k hk
  · exact hj2 k (Finset.mem_range.2 (by omega))

/-- Large-`j` regime for every `a`. -/
theorem tp_eventually_ne_large_j (q a : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    ∀ᶠ j : ℕ in atTop, ∀ k : ℕ, tp q a k (q ^ j) ≠ 0 := by
  by_cases ha0 : a = 0
  · subst ha0; exact tp_eventually_ne_zero_param q hq hq0
  by_cases ha1 : a = -1
  · subst ha1; exact tp_eventually_ne_negone q hq hq0
  exact tp_eventually_ne_generic q a hq ha0 ha1

/-- Existential form. -/
theorem tp_large_j_exists (q a : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    ∃ J : ℕ, ∀ j ≥ J, ∀ k : ℕ, tp q a k (q ^ j) ≠ 0 :=
  (eventually_atTop.1 (tp_eventually_ne_large_j q a hq hq0))

end RNotes.PartI.Chapter08.Entry_8_2_2_TRC_TerminalRowLargeJ



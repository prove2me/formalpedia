-- Prove2me | solution 1 for Montgomery.Dense.pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:31:32.150219+00:00
-- url     : https://prove2.me/submissions/de7f9aa0-b7d2-4365-a399-01fab8f4ac0a

module
public import Definitions.hex_ef.hex_6e.Def_Montgomery_Basic
public import Definitions.hex_91.hex_aa.Def_Montgomery_Counting

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
namespace Dense
theorem _root_.solution {n : ℕ} {δ : ℝ} (hD : Dense G part n δ) (x : V) : 0 < n := by
  rw [← hD.card_part (part x)]
  exact card_pos.2 ⟨x, by simp [P]⟩
end Dense
end Montgomery

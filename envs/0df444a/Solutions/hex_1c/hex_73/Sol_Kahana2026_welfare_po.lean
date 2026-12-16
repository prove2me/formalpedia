-- Prove2me | solution 1 for Kahana2026.welfare_po
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T22:21:48.200597+00:00
-- url     : https://prove2.me/submissions/4af6f1cf-9d11-4786-86c7-592e606c4b75

import Definitions.hex_c4.hex_d7.Def_Kahana2026_Defs
import Mathlib
namespace Kahana2026

open Finset

theorem _root_.solution {I : Type} [Fintype I] {m : ℕ} {A : Fin m → Type}
    [∀ t, Fintype (A t)] [∀ t, Nonempty (A t)] (u : I → (t : Fin m) → A t → ℝ)
    (c : Outcome A) (hc : Eligible u c)
    (hmax : ∀ b, Eligible u b → welfare u b ≤ welfare u c) : PO u c := by
  rintro ⟨c', hle, i, hlt⟩
  have he : Eligible u c' := fun j => (hc j).trans (hle j)
  have h1 := hmax c' he
  have h2 : welfare u c < welfare u c' :=
    Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ _, hlt⟩
  linarith

end Kahana2026


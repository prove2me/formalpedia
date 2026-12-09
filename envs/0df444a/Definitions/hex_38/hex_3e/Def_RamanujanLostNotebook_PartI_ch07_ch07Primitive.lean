-- Prove2me | Definitions.hex_38.hex_3e.Def_RamanujanLostNotebook_PartI_ch07_ch07Primitive
-- name    : RamanujanLostNotebook_PartI_ch07_ch07Primitive
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T04:54:19.210587+00:00
-- url     : https://prove2.me/theorems/383e209f-0e3f-4d0c-859a-199dc9986741
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 7: ch07Primitive
-- statement:
--   A real nonprincipal primitive character. Nonprincipality means -1 occurs on a unit. Primitivity excludes induction from every proper positive divisor: induction means equality on the integers coprime to k, not equality at the removed zero values.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 7.

import Mathlib
import Definitions.hex_7a.hex_45.Def_RamanujanLostNotebook_PartI_ch07_ch07Character

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- A real nonprincipal primitive character. Nonprincipality means -1 occurs on a unit. Primitivity excludes induction from every proper positive divisor: induction means equality on the integers coprime to k, not equality at the removed zero values. -/
def ch07Primitive (k : ℕ) (χ : ℕ → ℝ) : Prop :=
  ch07Character k χ ∧ (∃ n, Nat.gcd n k = 1 ∧ χ n = -1) ∧
  ∀ d : ℕ, d ∣ k → 0 < d → d < k →
    ¬ ∃ ψ : ℕ → ℝ, ch07Character d ψ ∧
      ∀ n, Nat.gcd n k = 1 → ψ n = χ n

end RamanujanLostNotebook.PartI

end



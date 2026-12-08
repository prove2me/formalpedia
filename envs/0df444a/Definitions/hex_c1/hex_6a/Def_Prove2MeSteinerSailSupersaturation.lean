-- Prove2me | Definitions.hex_c1.hex_6a.Def_Prove2MeSteinerSailSupersaturation
-- name    : Prove2MeSteinerSailSupersaturation
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T03:30:15.185744+00:00
-- url     : https://prove2.me/theorems/c16a9551-59e9-5ed3-a152-a553ef3f3ee1
-- title:
--   Monochromatic sails in all two-colored Steiner triple systems — definitions
-- statement:
--   Each pair lies in a unique three-point block. A center outside a transversal and its three spoke blocks determine a sail. Count each center–transversal pair once when all four blocks have the transversal color.
-- source:
--   Granath, Gyárfás, Hardee, Watson and Wu, pp. 3 and 9, and Gyárfás Question 2.8, https://users.renyi.hu/~gyarfas/Cikkek/182_jcd1.pdf

import Mathlib

namespace Prove2MeSteinerSailSupersaturation

def SteinerSystem {n : ℕ} (blocks : Finset (Finset (Fin n))) : Prop :=
  (∀ B ∈ blocks, B.card = 3) ∧
  ∀ x y : Fin n, x ≠ y → ∃! B : Finset (Fin n), B ∈ blocks ∧ x ∈ B ∧ y ∈ B

noncomputable def sailCount {n : ℕ} (blocks : Finset (Finset (Fin n)))
    (color : Finset (Fin n) → Bool) : ℕ := by
  classical
  exact ∑ p : Fin n, (blocks.filter (fun B => p ∉ B ∧
    ∀ q ∈ B, ∃ C ∈ blocks, p ∈ C ∧ q ∈ C ∧ color C = color B)).card

end Prove2MeSteinerSailSupersaturation



-- Prove2me | Definitions.hex_f4.hex_b9.Def_Prove2MeFtzGamma
-- name    : Prove2MeFtzGamma
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T03:24:36.869789+00:00
-- url     : https://prove2.me/theorems/f4b9c72c-2537-57a1-b095-6172c031934f
-- title:
--   Derangements, excedances and the gamma expansion
-- statement:
--   Count fixed-point-free permutations without an increasing subsequence of length three by their number of excedances. Express the resulting integer polynomial in the degree-indexed gamma basis. [Original question](https://arxiv.org/abs/1805.08945) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/3dea54fb7c73a22ef50892cfe9905f10eac717c4/results/fu-tang-han-zeng-gamma/PROOF.md) · [Verification](https://github.com/1337isnot1337/solved-conjectures/blob/3dea54fb7c73a22ef50892cfe9905f10eac717c4/results/fu-tang-han-zeng-gamma/verification/receipt.json) · [Lean development](https://github.com/1337isnot1337/solved-conjectures/blob/3dea54fb7c73a22ef50892cfe9905f10eac717c4/lean/Conjectures/FuTangHanZengGamma.lean)
-- source:
--   Fu, Tang, Han and Zeng, Conjecture 5.11, https://arxiv.org/abs/1805.08945

/- Adapted from Yassine Smara (Krabs-dev), https://github.com/Krabs-dev/ftz123-gamma-lean.
   Licensed under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
   Changes: platform namespace and removal of documentation comments. -/
import Mathlib

namespace Prove2MeFtzGamma

open Polynomial

def Contains123 {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ∃ i j k : Fin n, i < j ∧ j < k ∧ π i < π j ∧ π j < π k

def exc {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (fun i => i < π i)).card

open Classical in

noncomputable def G (n : ℕ) : ℤ[X] :=
  ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => (∀ i, π i ≠ i) ∧ ¬ Contains123 π),
    (X : ℤ[X]) ^ exc π

def Conjecture : Prop :=
  ∀ n : ℕ, ∃ γ : ℕ → ℕ,
    G n = ∑ j ∈ Finset.range (n / 2 + 1), (γ j : ℤ[X]) * X ^ j * (1 + X) ^ (n - 2 * j) ∧
    (Even n → 2 ≤ n → 0 < γ (n / 2))

end Prove2MeFtzGamma



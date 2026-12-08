-- Prove2me | Definitions.hex_38.hex_d8.Def_Prove2MeGilmoreWeightedMatchings
-- name    : Prove2MeGilmoreWeightedMatchings
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:40:25.435135+00:00
-- url     : https://prove2.me/theorems/38d8a030-93ca-5a60-9322-2895a39c2202
-- title:
--   Gilmore’s crossing, nesting and alignment polynomial in the tree matrix — definitions
-- statement:
--   Each triangular factor begins after an identity block of size i+1. The fold multiplies factors from the left in increasing i. Perfect matchings are fixed-point-free involutions, with each pair of arcs counted once in start-index order.
-- source:
--   Gilmore, Trees, forests, and total positivity I, published Conjecture 6.16 and arXiv v2 Conjecture 6.11, https://arxiv.org/abs/2106.00656v2

import Mathlib

namespace Prove2MeGilmoreWeightedMatchings

def rsInteger {R : Type} [CommSemiring R] (r s : R) (h : ℕ) : R :=
  ∑ j ∈ Finset.range h, r^(h-1-j)*s^j

def factor {R : Type} [CommSemiring R] (n i : ℕ) (r s mu : R) :
    Matrix (Fin (n+1)) (Fin (n+1)) R :=
  fun a b => if i < a.val ∧ i < b.val then
    if b.val ≤ a.val then
      (mu^i)^(a.val-b.val) *
        ∏ j ∈ Finset.Icc (b.val-i) (a.val-(i+1)), rsInteger r s j
    else 0
  else if a = b then 1 else 0

noncomputable def firstColumn {R : Type} [CommSemiring R] (n : ℕ) (hn : 2 ≤ n)
    (r s mu : R) : R :=
  let M : Matrix (Fin (n+1)) (Fin (n+1)) R :=
    (List.range n).foldl (fun M i => factor n i r s mu * M) 1
  M ⟨n, by omega⟩ ⟨1, by omega⟩

def arcs {n : ℕ} (f : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun ac => ac.1 < f ac.1 ∧ ac.2 < f ac.2 ∧ ac.1 < ac.2)

def weight {R : Type} [CommSemiring R] {n : ℕ} (r s mu : R) (f : Equiv.Perm (Fin n)) : R :=
  ∏ ac ∈ arcs f,
    (if f ac.1 < ac.2 then mu else if f ac.1 < f ac.2 then r else s)

noncomputable def matchingWeight {R : Type} [CommSemiring R] (n : ℕ) (r s mu : R) : R := by
  classical
  exact ∑ f ∈ Finset.univ.filter (fun f : Equiv.Perm (Fin n) =>
      ∀ i : Fin n, f (f i) = i ∧ f i ≠ i), weight r s mu f

end Prove2MeGilmoreWeightedMatchings



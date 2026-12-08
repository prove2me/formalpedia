-- Prove2me | Definitions.hex_e5.hex_69.Def_Prove2MeLiChromaticCoefficient
-- name    : Prove2MeLiChromaticCoefficient
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T06:15:29.468046+00:00
-- url     : https://prove2.me/theorems/e5693c6d-0be1-5b99-b255-9d1bd11be304
-- title:
--   A non-spider tree with unexpected elementary coefficient and eight triple-plus-pairs partitions — definitions
-- statement:
--   The literal tree is built from the five source paths. A connected partition has nonempty blocks covering each vertex exactly once, with each induced block connected. The chromatic polynomial sums over all actual proper colorings. For every alphabet of size at least 31, its expansion into products of elementary symmetric polynomials uses the same integer coefficient map.
-- source:
--   Ethan Y. H. Li, Problems 4.6 first question and 4.9, https://arxiv.org/abs/2503.09484v2

import Mathlib

namespace Prove2MeLiChromaticCoefficient

def edge (u v : ℕ) : Prop :=
  (u=0 ∧ (v=1 ∨ v=2 ∨ v=4 ∨ v=16)) ∨ (u=2 ∧ v=3) ∨
  (4 ≤ u ∧ u < 14 ∧ v=u+1) ∨ (u=8 ∧ v=15) ∨
  (16 ≤ u ∧ u < 30 ∧ v=u+1)

def witness : SimpleGraph (Fin 31) where
  Adj u v := u ≠ v ∧ edge (min u.val v.val) (max u.val v.val)
  symm := ⟨by intro u v h; simpa only [ne_comm, min_comm, max_comm] using h⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

noncomputable def degree (v : Fin 31) : ℕ := Set.ncard (witness.neighborSet v)

def ConnectedPartition (P : Finset (Finset (Fin 31))) : Prop :=
  (∀ v : Fin 31, ∃! B : Finset (Fin 31), B ∈ P ∧ v ∈ B) ∧
  ∀ B ∈ P, B.Nonempty ∧ (witness.induce (B : Set (Fin 31))).Connected

def sizes (P : Finset (Finset (Fin 31))) : Multiset ℕ := P.val.map Finset.card

def triplePairs : Multiset ℕ := ↑(3::List.replicate 14 2)
def eightPairsFiveTriples : Multiset ℕ := ((List.replicate 8 2 ++ List.replicate 5 3 : List ℕ) : Multiset ℕ)

noncomputable def chromatic (q : ℕ) : MvPolynomial (Fin q) ℤ := by
  classical
  exact ∑ c : Fin 31 → Fin q, if (∀ u v, witness.Adj u v → c u ≠ c v) then
    (∏ v : Fin 31, MvPolynomial.X (c v)) else 0

noncomputable def elementary (q k : ℕ) : MvPolynomial (Fin q) ℤ :=
  ∑ S ∈ (Finset.univ : Finset (Fin q)).powersetCard k, ∏ i ∈ S, MvPolynomial.X i

def Expansion (c : Multiset ℕ →₀ ℤ) : Prop :=
  (∀ shape ∈ c.support, shape.sum=31 ∧ ∀ k ∈ shape, 0 < k) ∧
  ∀ q : ℕ, 31 ≤ q → chromatic q =
    ∑ shape ∈ c.support, MvPolynomial.C (c shape)*((shape.map (elementary q)).prod)

end Prove2MeLiChromaticCoefficient



-- Prove2me | Definitions.hex_0e.hex_28.Def_CreativeOwnership_Radon_Number
-- name    : CreativeOwnership_Radon_Number
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:52:52.077825+00:00
-- url     : https://prove2.me/theorems/0e289512-587e-55fd-9290-6676b4292bbd
-- title:
--   Radon number $R(g)\in\mathbb N\cup\{\infty\}$ of a generator (Definition 5)
-- statement:
--   $R(g)$ is the least $k\in\mathbb N$ such that every corpus $C$ with $|C|\ge k$ (cardinality `Set.encard`, infinite corpora included) contains disjoint nonempty $A,B\subseteq C$ with $g(A)\cap g(B)\ne\emptyset$; $R(g)=\infty$ if no such $k$ exists (Definition 5, p. 17).
-- source:
--   Liang and Lu, Creative Ownership in the Age of AI, arXiv:2602.12270v1, p. 17, Definition 5

import Mathlib
import Definitions.hex_3d.hex_0e.Def_CreativeOwnership_Core_Generator

namespace CreativeOwnership

variable {E : Type*}

/-- Definition 5 (p. 17), the property used there: the corpus `C` contains two disjoint nonempty
subsets `A, B ⊆ C` with `g(A) ∩ g(B) ≠ ∅`. -/
def HasRadonPartition (g : Generator E) (C : Set E) : Prop :=
  ∃ A B : Set E, A ⊆ C ∧ B ⊆ C ∧ Disjoint A B ∧ A.Nonempty ∧ B.Nonempty ∧ (g A ∩ g B).Nonempty

/-- Definition 5 (Radon number, p. 17): the smallest natural number `k` such that every corpus `C`
of size at least `k` (sizes are `Set.encard`, so infinite corpora have size `⊤` and are included)
has a Radon partition; `R(g) = ∞` (`⊤ : ℕ∞`, the infimum of the empty family) if no such `k`
exists. -/
noncomputable def radonNumber (g : Generator E) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : ∀ C : Set E, (k : ℕ∞) ≤ C.encard → HasRadonPartition g C), (k : ℕ∞)

end CreativeOwnership



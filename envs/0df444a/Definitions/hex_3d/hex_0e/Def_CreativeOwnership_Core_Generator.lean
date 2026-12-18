-- Prove2me | Definitions.hex_3d.hex_0e.Def_CreativeOwnership_Core_Generator
-- name    : CreativeOwnership_Core_Generator
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:51:47.386486+00:00
-- url     : https://prove2.me/theorems/3d0e7fef-a27b-503d-98da-ce0f441646e1
-- title:
--   Generators (closure operators), the convex hull generator and convex-valuedness (Definitions 1–2, Example 4)
-- statement:
--   A **creation** is a point of $\mathbb R^d$ (`Creation d = EuclideanSpace ℝ (Fin d)`), a **corpus** a subset. A **generator** (Definition 1, p. 9) is a map $g$ on subsets with preservation $C\subseteq g(C)$, monotonicity and idempotence: a closure operator on all subsets (`ClosureOperator (Set E)`). The **convex hull generator** is $g_{conv}(C)=\operatorname{conv}(C)$ (Example 4, p. 9); $g$ is **convex-valued** if every $g(C)$ is convex (Definition 2, p. 11). Convention: every subset is a corpus (the paper says Borel; see the theorem items).
-- source:
--   Liang and Lu, Creative Ownership in the Age of AI, arXiv:2602.12270v1, p. 9, Definition 1; Example 4; p. 11, Definition 2

import Mathlib

namespace CreativeOwnership

/-- §2.1 (arXiv:2602.12270v1, p. 8): a creation is a vector of `ℝ^d`; we take the Euclidean space
`EuclideanSpace ℝ (Fin d)`, so `‖·‖` is the Euclidean norm and `volume` is Lebesgue measure.
A corpus is a subset of creations (`Set (Creation d)`). -/
abbrev Creation (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Definition 1 (p. 9): a generator on corpora of a type `E` is a map `g` from sets of `E` to sets
of `E` with (1) preservation `C ⊆ g C`, (2) monotonicity `C ⊆ D → g C ⊆ g D`, and
(3) idempotence `g (g C) = g C`, for all corpora `C, D`. This is exactly Mathlib's
`ClosureOperator (Set E)` (its extra field `IsClosed` is determined by `isClosed_iff` and adds no
condition). Every subset is a corpus (see the moderation notes on the paper's "Borel" remark). -/
abbrev Generator (E : Type*) := ClosureOperator (Set E)

/-- Example 4 (p. 9): the convex hull generator `g_conv(C) := conv(C)` (`convexHull ℝ`, itself a
closure operator in Mathlib). -/
noncomputable def gConv (E : Type*) [AddCommGroup E] [Module ℝ E] : Generator E :=
  convexHull ℝ

/-- Definition 2 (p. 11): a generator `g` is convex-valued if `g C` is convex for every corpus
`C`. -/
def IsConvexValued {E : Type*} [AddCommGroup E] [Module ℝ E] (g : Generator E) : Prop :=
  ∀ C : Set E, Convex ℝ (g C)

end CreativeOwnership



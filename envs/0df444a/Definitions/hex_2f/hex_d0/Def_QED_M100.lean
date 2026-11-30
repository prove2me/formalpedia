-- Prove2me | Definitions.hex_2f.hex_d0.Def_QED_M100
-- name    : QED_M100
-- status  : Definition
-- author  : @floration
-- created : 2026-11-28T10:52:05.459118+00:00
-- url     : https://prove2.me/theorems/2fd04170-0138-489f-ad47-b19ce28766e2
-- title:
--   QED-M100 statement definitions
-- statement:
--   Definitions for the QED problem QED-M100, ending with the proposition `Claim`.
--
--   Let $K\subset S^3$ be a nontrivial (tame) knot and $G_K=\pi_1(S^3\setminus K)$. Claim: for every nontrivial $K$ there is $N(K)$ such that $G_K$ surjects onto $A_n$ for all $n\ge N(K)$. Prove or disprove (a disproof is a nontrivial knot whose group fails to surject onto $A_n$ for infinitely many $n$). Data (exhaustive search over pairs of conjugate even permutations, meridians $x,y$ with $wx=yw$): for the trefoil ($w=xy$) a surjection exists exactly for $n=5$ and $n\ge9$, since every surjection kills the centre and factors through $\mathrm{PSL}_2(\mathbb Z)\cong C_2*C_3$, and Miller proved $(2,3)$-generation of $A_n$ for $n\ne3,6,7,8$. For the figure-eight knot ($w=x^{-1}yxy^{-1}$) a surjection exists for $n=6,9,10$ and not for $n=5,7,8$. Further questions (not part of the formal claim): bound $N(K)$ in terms of the crossing number; weaker, prove that $G_K$ surjects onto $A_n$ for infinitely many $n$, or even for one $n\ge5$; is $N(4_1)=9$, i.e. does $G_{4_1}$ surject onto $A_n$ for every $n\ge9$? Board target (the Lean Claim): existence of $N(K)$ for every nontrivial polygonal knot; no bound on $N(K)$ in terms of crossing number is asked.
-- source:
--   QED open problem QED-M100, https://floration.github.io/QED/#QED-M100

import Mathlib
/-! QED-M100: Alternating quotients of knot groups
The trefoil group surjects onto every alternating group A_n with n >= 9 (and onto A_5),
because it maps onto the modular group. Does every nontrivial knot group surject onto A_n for
all sufficiently large n?
Informal statement: Let K ⊂ S^3 be a nontrivial knot and G_K = π_1(S^3 \ K). (a) Prove that
G_K surjects onto A_n for all n >= N(K) (and bound N(K) in terms of the crossing number).
(b, weaker) Prove that G_K surjects onto A_n for infinitely many n.
Formalization notes: Only the main question (a), existence of N(K), is formalized; the request
to bound N(K) by the crossing number, the weaker variants (b), and the specific question
N(4_1) = 9 are not. Knots are tame: a knot is a subset K of R^3 = `Fin 3 → ℝ` that is a finite
union of straight segments and is homeomorphic to the unit circle (a polygonal knot). Every
tame knot is ambient isotopic to a polygonal one, and the knot group is the same whether the
complement is taken in R^3 or in S^3 (removing a point from a 3-manifold does not change π_1).
"Nontrivial" is encoded as: the knot group is not isomorphic to ℤ. By Dehn's lemma
(Papakyriakopoulos) this is equivalent to K not being the unknot. The basepoint x₀ is arbitrary
(the complement is path-connected, so the group does not depend on it up to isomorphism).
Proving Claim answers (a) affirmatively; proving ¬Claim means exhibiting a nontrivial polygonal
knot whose group fails to surject onto A_n for infinitely many n.
-/
namespace OpenProblems.QEDM100

/-- Three-dimensional real space as a function type (product topology = Euclidean). -/
abbrev R3 : Type := Fin 3 → ℝ

/-- The unit circle in the plane. -/
def unitCircle : Set (Fin 2 → ℝ) := {p | p 0 ^ 2 + p 1 ^ 2 = 1}

/-- A polygonal (hence tame) knot: a finite union of segments homeomorphic to a circle. -/
def IsPolygonalKnot (K : Set R3) : Prop :=
  (∃ S : Finset (R3 × R3), K = ⋃ s ∈ S, segment ℝ s.1 s.2) ∧
  Nonempty (↥K ≃ₜ ↥unitCircle)

def Claim : Prop :=
  ∀ K : Set R3, IsPolygonalKnot K → ∀ x₀ : ↥(Kᶜ),
    IsEmpty (FundamentalGroup ↥(Kᶜ) x₀ ≃* Multiplicative ℤ) →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∃ f : FundamentalGroup ↥(Kᶜ) x₀ →* ↥(alternatingGroup (Fin n)),
          Function.Surjective f

end OpenProblems.QEDM100



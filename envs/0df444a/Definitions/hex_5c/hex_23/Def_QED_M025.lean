-- Prove2me | Definitions.hex_5c.hex_23.Def_QED_M025
-- name    : QED_M025
-- status  : Definition
-- author  : @floration
-- created : 2026-11-28T08:41:27.273226+00:00
-- url     : https://prove2.me/theorems/5c234e27-3ccb-5985-b3ec-88e591844f17
-- title:
--   QED-M025 statement definitions
-- statement:
--   Definitions for the QED problem QED-M025, ending with the proposition `Claim`.
--
--   For finite symmetric $D\subset\mathbb Z^2\setminus\{0\}$ let $G_D=\mathrm{Cay}(\mathbb Z^2,D)$ with $\chi(G_D)=k<\infty$. Must $G_D$ have a proper $k$-colouring invariant under a finite-index subgroup of $\mathbb Z^2$? Equivalently, does the $k$-colouring subshift $X_{D,k}\subset\{1..k\}^{\mathbb Z^2}$ always contain a periodic point? (A yes makes $\{(D,k):\chi(G_D)\le k\}$ decidable via compactness plus enumeration of periodic colourings. A no gives the first weakly aperiodic colouring subshift on $\mathbb Z^2$.) Same question for $\mathbb Z^d$, $d\ge3$.
-- source:
--   QED open problem QED-M025, https://floration.github.io/QED/#QED-M025

import Mathlib
/-! QED-M025: Periodic optimal colourings of Cayley graphs of Z^2
Join two points of ℤ² when their difference lies in a fixed finite set D. If this graph can be
properly coloured with k colours, can it always be properly coloured with k colours in a doubly
periodic pattern?
Informal statement: For finite symmetric D ⊂ ℤ² \ {0} let G_D = Cay(ℤ², D) with χ(G_D) = k.
Must G_D have a proper k-colouring invariant under a finite-index subgroup of ℤ²?
(Equivalently, does the k-colouring subshift X_{D,k} always contain a periodic point?)
Formalization notes:
* A proper k-colouring is `c : ℤ × ℤ → Fin k` with `c (v + d) ≠ c v` for all v and d ∈ D.
* Invariance under a finite-index subgroup Λ ≤ ℤ² is equivalent to invariance under N·ℤ² for
  some N ≥ 1 (every finite-index subgroup contains N·ℤ², N = index), which is what
  `IsPeriodicColouring` states.
* The claim is stated for every k admitting a proper k-colouring rather than only k = χ(G_D);
  this is equivalent: k = χ is a special case, and a periodic χ-colouring is a periodic
  k-colouring for every k ≥ χ. (χ(G_D) is always finite for finite D.)
* Proving `Claim`: every such colouring problem on ℤ² that is solvable has a periodic solution.
  Proving `¬Claim`: some D, k admit proper k-colourings but no periodic one.
* Only the ℤ² question is formalized (the ℤ^d, d ≥ 3, version is a follow-up).
-/
namespace OpenProblems.QEDM025

/-- `c` is a proper colouring of `Cay(ℤ², D)` with `k` colours. -/
def IsProperColouring (D : Finset (ℤ × ℤ)) (k : ℕ) (c : ℤ × ℤ → Fin k) : Prop :=
  ∀ v : ℤ × ℤ, ∀ d : ℤ × ℤ, d ∈ D → c (v + d) ≠ c v

/-- `c` is invariant under translation by `N·ℤ²` for some `N ≥ 1`. -/
def IsPeriodicColouring {k : ℕ} (c : ℤ × ℤ → Fin k) : Prop :=
  ∃ N : ℕ, 0 < N ∧ ∀ v : ℤ × ℤ,
    c (v + ((N : ℤ), (0 : ℤ))) = c v ∧ c (v + ((0 : ℤ), (N : ℤ))) = c v

def Claim : Prop :=
  ∀ D : Finset (ℤ × ℤ), (0 : ℤ × ℤ) ∉ D → (∀ d : ℤ × ℤ, d ∈ D → -d ∈ D) →
    ∀ k : ℕ, (∃ c : ℤ × ℤ → Fin k, IsProperColouring D k c) →
      ∃ c : ℤ × ℤ → Fin k, IsProperColouring D k c ∧ IsPeriodicColouring c

end OpenProblems.QEDM025



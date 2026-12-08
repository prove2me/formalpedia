-- Prove2me | Definitions.hex_0c.hex_19.Def_QBehNSA_LocalSet
-- name    : QBehNSA_LocalSet
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:12:54.402931+00:00
-- url     : https://prove2.me/theorems/0c1916c3-8c65-5da7-bfab-164af90a4eb0
-- title:
--   Bell local behaviors and binary correlators
-- statement:
--   A **deterministic behavior** of response functions $f:X\to[m_A]$, $g:Y\to[m_B]$ is $p(a,b\mid i,j)=[a=f(i)]\,[b=g(j)]$. The **Bell local set** is the convex hull of the deterministic behaviors (convex combinations of deterministic response functions). For binary outputs the **correlators** are $C_{ij}(p)=\sum_{a,b}(-1)^{a+b}p(a,b\mid i,j)$.
-- source:
--   Gao, Ji, Liu, Quantum Behaviors Are Not Semialgebraic, arXiv:2609.18865v1, proof of Proposition S13, p. 12; Eq. (14), p. 3

import Mathlib
import Definitions.hex_38.hex_ef.Def_QBehNSA_Models

namespace QBehNSA

/-!
# Bell local behaviors and binary correlators

Gao, Ji, Liu, *Quantum Behaviors Are Not Semialgebraic*, arXiv:2609.18865v1, Proposition S13 and
its proof, pp. 11–12; Eq. (14), p. 3.

* `detBehavior f g` is the deterministic behavior `p(a,b|i,j) = [a = f(i)]·[b = g(j)]` of the
  response functions `f : X → Fin mA`, `g : Y → Fin mB`.
* `LocalSet X Y mA mB` (Bell local behaviors) is the convex hull of the deterministic behaviors:
  "a convex combination of deterministic response functions" (p. 12). Shared randomness over
  finitely many deterministic strategies gives exactly these convex combinations.
* `correlator p i j = C_ij(p) = Σ_{a,b} (−1)^{a+b} p(a,b|i,j)` for binary outputs (Eq. (14)).
-/

/-- The deterministic behavior `p(a,b|i,j) = [a = f(i)]·[b = g(j)]`. -/
noncomputable def detBehavior {X Y : Type} {mA mB : ℕ} (f : X → Fin mA) (g : Y → Fin mB) :
    Behavior X Y mA mB := fun x =>
  if x.1 = f x.2.2.1 ∧ x.2.1 = g x.2.2.2 then 1 else 0

/-- The Bell local set: convex combinations of deterministic response functions
(arXiv:2609.18865v1, proof of Proposition S13, p. 12). -/
def LocalSet (X Y : Type) (mA mB : ℕ) : Set (Behavior X Y mA mB) :=
  convexHull ℝ (Set.range fun fg : (X → Fin mA) × (Y → Fin mB) => detBehavior fg.1 fg.2)

/-- The binary correlator `C_ij(p) = Σ_{a,b} (−1)^{a+b} p(a,b|i,j)` (arXiv:2609.18865v1,
Eq. (14), p. 3). -/
def correlator {X Y : Type} (p : Behavior X Y 2 2) (i : X) (j : Y) : ℝ :=
  ∑ a : Fin 2, ∑ b : Fin 2, (-1 : ℝ) ^ (a.val + b.val) * p (a, b, i, j)

end QBehNSA



-- Prove2me | Definitions.hex_4e.hex_0c.Def_FourBlockIP350_CV_Spec
-- name    : FourBlockIP350_CV_Spec
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T17:40:00.249102+00:00
-- url     : https://prove2.me/theorems/4e0cac5b-f24a-45cf-8cf6-348a545cdeec
-- title:
--   Specification of a polynomial-time discrete convic minimizer on a ball
-- statement:
--   Specification of a polynomial-time minimizer of a discrete convic function over the lattice points of a Euclidean ball, used to state Theorem 2.9 (VGZC20) in the binary `Automatic.Poly` calculus.
--
--   1. The padding requirement is $\mathrm{convNeed}(d)=2^{2^{4d+16}}$, which pays for the $2^{O(d^2\log d)}$ dependence of the algorithm on the dimension $d$.
--   2. For maps $d,\rho:\beta\to\mathbb N$ (dimension and radius of a context), an evaluation map $J:\beta\times\mathbb Z^{*}\to\mathbb Z$ and a candidate algorithm $m:\beta\times\{()\}^{*}\to\mathbb Z^{*}$, the predicate $\mathrm{CMSpec}(d,\rho,J,m)$ says: for every context $c$ and every padding word $p$ with $d(c)>0$ and $|p|\ge\mathrm{convNeed}(d(c))$, if the function $w\mapsto J(c,w)$ is discrete convic on
--   $$D=\{w\in\mathbb Z^{d(c)}:\ \|w\|_2\le\rho(c)\},$$
--   then $m(c,p)$ is (the list of coordinates of) a point $z\in D$ with $J(c,z)\le J(c,w)$ for every $w\in D$.
--
--   **Formalization Note** `DiscreteConvic` and `BallLattice` are the mission's definitions (Definition 2.4 of the paper and the closed Euclidean ball of lattice points).
-- source:
--   Jansen, Ohnesorge, Wambsganz, A Fixed-Parameter Algorithm for 4-Block Integer Programming, Theorem 2.9 (p. 6), citing Veselov-Gribanov-Zolotykh-Chirkov 2020, arXiv:2011.00598, Theorem 1

import Mathlib
import Definitions.hex_e8.hex_b6.Def_FourBlockIP350_Main_OracleMachine

namespace FourBlockIP350.CV
open FourBlockIP350.Main

def convNeed (d : ℕ) : ℕ := 2 ^ (2 ^ (4 * d + 16))

def CMSpec {β : Type} (d ρ : β → ℕ) (J : β × List ℤ → ℤ) (m : β × List Unit → List ℤ) : Prop :=
  ∀ (ctx : β) (pad : List Unit), 0 < d ctx → convNeed (d ctx) ≤ pad.length →
    DiscreteConvic (BallLattice (d ctx) (ρ ctx)) (fun w => ((J (ctx, List.ofFn w) : ℤ) : ℝ)) →
    ∃ z : ZVec (d ctx), m (ctx, pad) = List.ofFn z ∧ z ∈ BallLattice (d ctx) (ρ ctx) ∧
      ∀ w ∈ BallLattice (d ctx) (ρ ctx), J (ctx, List.ofFn z) ≤ J (ctx, List.ofFn w)

end FourBlockIP350.CV



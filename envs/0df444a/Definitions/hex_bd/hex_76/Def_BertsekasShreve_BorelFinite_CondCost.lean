-- Prove2me | Definitions.hex_bd.hex_76.Def_BertsekasShreve_BorelFinite_CondCost
-- name    : BertsekasShreve_BorelFinite_CondCost
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T08:10:10.660772+00:00
-- url     : https://prove2.me/theorems/bd76fd52-281a-4bf7-bc26-bb66e00724c9
-- title:
--   Conditional cost-to-go $V_j^\pi(h_n)$ of a policy given a history
-- statement:
--   Fix a finite horizon model and a policy $\pi=(\mu_0,\dots,\mu_{N-1})$. For a history $h_n=(x_0,u_0,\dots,x_{n-1},u_{n-1},x_n)$ of length $n$ and a number $j\ge 0$ of remaining stages, the **conditional cost** $V_j^\pi(h_n)$ is the expected cost of stages $n,n+1,\dots,n+j-1$ given $h_n$, defined by the backward recursion
--   $$
--   V_0^\pi(h_n)=0,\qquad
--   V_{j+1}^\pi(h_n)=\int_C\Big[\alpha^n g(x_n,u)+\int_S V_j^\pi(h_n,u,x')\,t(dx'\mid x_n,u)\Big]\,\mu_n(du\mid h_n).
--   $$
--   Both integrals are extended integrals $\int f=\int f^+-\int f^-$ with $\infty-\infty=\infty$ (Eq. (43) of Chapter 7), and the sum uses the convention $-\infty+\infty=+\infty$ (Eq. (42)).
--
--   The quantity $V_K^\pi(x)$ (history of length $0$) is the right-hand side of the iterated integral (4) of Chapter 8 written as a recursion over stages; under (F⁺) or (F⁻) it equals the $K$-stage cost $J_{K,\pi}(x)$. For a Markov policy it reduces to the composition $T_{\mu_0}\cdots T_{\mu_{K-1}}(J_0)$, and for every policy it dominates $T^K(J_0)$, which makes it the bridge between path integrals and the dynamic programming operators.
--
--   **Formalization Note** `condCost M π j n h` uses `π.kernel n h` (the kernel $\mu_n$ evaluated at the history), `M.t` for the transition kernel, `extInt` for the extended integral and `badd` for the sum.
-- source:
--   D. P. Bertsekas and S. E. Shreve, Stochastic Optimal Control: The Discrete-Time Case (1978), Chapter 8, Eq. (4) (p. 191) and Definition 8.4 (p. 194); the recursion rewrites the iterated integral (4) stage by stage

import Mathlib
import Definitions.hex_02.hex_1c.Def_BertsekasShreve_BorelFinite_Model
import Definitions.hex_4c.hex_ad.Def_BertsekasShreve_BorelFinite_Policy

namespace BertsekasShreve.BorelFinite

open MeasureTheory

variable {S C W : Type*} [TopologicalSpace S] [MeasurableSpace S]
    [TopologicalSpace C] [MeasurableSpace C] [MeasurableSpace W]

/-- The conditional expected cost of stages `n, n+1, …, n+j-1` under the policy `π`, given the
history `h = (x₀,u₀,…,x_{n-1},u_{n-1},x_n)` (cf. the iterated integral (4) of Chapter 8):
`condCost π 0 n h = 0` and
`condCost π (j+1) n h = ∫_C [α^n g(x_n,u) + ∫_S condCost π j (n+1) (h,u,x′) t(dx′|x_n,u)] μ_n(du|h)`,
all integrals in the extended sense (43) of Chapter 7 and sums with the convention (42). -/
noncomputable def condCost (M : Model S C W) (π : Policy M) : (j n : ℕ) → Hist S C n → EReal
  | 0, _, _ => 0
  | j + 1, n, h =>
      extInt (fun φ => ∫⁻ u, φ u ∂(π.kernel n h))
        (fun u => BertsekasShreve.FiniteHorizon.badd (((M.α ^ n : ℝ) : EReal) * M.g (h.2, u))
          (extInt (fun φ => ∫⁻ y, φ y ∂(M.t (h.2, u)))
            (fun y => condCost M π j (n + 1)
              ((Fin.snoc (α := fun _ => S × C) h.1 (h.2, u), y) : Hist S C (n + 1)))))

end BertsekasShreve.BorelFinite



-- Prove2me | Definitions.hex_34.hex_f1.Def_MoriSovereignty_Sovereignty
-- name    : MoriSovereignty_Sovereignty
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:56:42.543855+00:00
-- url     : https://prove2.me/theorems/34f19741-564c-52b1-9237-b4e895193b5c
-- title:
--   Mutual independence (Definition 1), individual sovereignty (Definition 2), subutility indices, positive linear combinations
-- statement:
--   **Definition 1.** $\succsim_i$ satisfies *mutual independence of $X_i$ and $X_{-i}$* if $P \sim_i Q$ for all $P, Q \in \Delta(X)$ with $P_i = Q_i$ and $P_{-i} = Q_{-i}$.
--
--   **Subutility indices.** $u_i(x) = u_{i,i}(x_i) + u_{i,-i}(x_{-i})$ for all $x \in X$; $u_{i,i}$ is $i$'s self-regarding utility, $u_{i,-i}$ the other-regarding one.
--
--   **Definition 2.** $\succsim_0$ satisfies *(individual) sovereignty* if for any $i \in I$ and $P, Q \in \Delta(X)$ with $P_{-i} = Q_{-i}$, $P \succsim_0 Q \iff P \succsim_i Q$.
--
--   **Positive linear combination.** $u_0$ is a positive linear combination of $\{u_{i,i}\}$ if $u_0(x) = c + \sum_i a_i u_{i,i}(x_i)$ with every $a_i > 0$.
--
--   **Formalization Note** The constant $c$ is explicit: $u_0$ is unique only up to positive affine transformations and the paper drops $c$ for that reason (pp. 24, 31).
-- source:
--   Mori, Individual Sovereignty and Other-Regarding Preferences, arXiv:2606.25904v2, Definitions 1–2, pp. 5–7

import Mathlib
import Definitions.hex_d9.hex_29.Def_MoriSovereignty_Outcomes
import Definitions.hex_b8.hex_62.Def_MoriSovereignty_Lottery

namespace MoriSovereignty

variable {ι : Type*} {X : ι → Type*}

/-- **Definition 1 (mutual independence of `X_i` and `X_{-i}`)** (arXiv:2606.25904v2, Definition 1,
p. 5): `≿` is indifferent between any two lotteries `P, Q ∈ Δ(X)` with `P_i = Q_i` and
`P_{-i} = Q_{-i}`. -/
def MutualIndep (r : Pref (∀ j, X j)) (i : ι) : Prop :=
  ∀ P Q : Lottery (∀ j, X j), P.map (fun x => x i) = Q.map (fun x => x i) →
    P.map (projOthers i) = Q.map (projOthers i) → Indiff r P Q

/-- **Definition 2 (individual sovereignty)** (arXiv:2606.25904v2, Definition 2, p. 6): for every
individual `i` and lotteries `P, Q ∈ Δ(X)` with `P_{-i} = Q_{-i}`, `P ≿_0 Q` iff `P ≿_i Q`. -/
def Sovereign (r0 : Pref (∀ j, X j)) (r : ι → Pref (∀ j, X j)) : Prop :=
  ∀ (i : ι) (P Q : Lottery (∀ j, X j)), P.map (projOthers i) = Q.map (projOthers i) →
    (r0 P Q ↔ r i P Q)

/-- **Self-regarding and other-regarding subutility indices** (arXiv:2606.25904v2, §2, p. 6):
`u(x) = u_{i,i}(x_i) + u_{i,-i}(x_{-i})` for every `x ∈ X`; `u_{i,i}` is `i`'s self-regarding
utility and `u_{i,-i}` the other-regarding one. -/
def IsSubutilityDecomp (u : (∀ j, X j) → ℝ) (i : ι) (uii : X i → ℝ) (uio : Others X i → ℝ) :
    Prop :=
  ∀ x : ∀ j, X j, u x = uii (x i) + uio (projOthers i x)

/-- **`u_0` is a positive linear combination of `{u_{i,i}}_{i ∈ I}`** (arXiv:2606.25904v2,
Theorem 1, p. 7): `u_0(x) = c + Σ_i a_i u_{i,i}(x_i)` with every `a_i > 0`.

**Formalization Note** The additive constant `c` is explicit: `u_0` is a utility index, unique only
up to positive affine transformations, and the paper drops `c` for that reason ("The c can be
dropped since u0 is unique up to positive affine transformation", pp. 24, 31). -/
def IsPosLinComb [Fintype ι] (u0 : (∀ j, X j) → ℝ) (v : ∀ i, X i → ℝ) : Prop :=
  ∃ (c : ℝ) (a : ι → ℝ), (∀ i, 0 < a i) ∧ ∀ x : ∀ j, X j, u0 x = c + ∑ i, a i * v i (x i)

end MoriSovereignty



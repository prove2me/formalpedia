-- Prove2me | Definitions.hex_ed.hex_e8.Def_MoriSovereignty_Constrained
-- name    : MoriSovereignty_Constrained
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:56:40.205714+00:00
-- url     : https://prove2.me/theorems/ede84913-b6c8-599a-98c4-b331ad324d95
-- title:
--   Constrained outcomes $Y\subseteq X$: sovereignty on $\Delta(Y)$, $C_i$-chains, $I$-connected and connected $Y$
-- statement:
--   $Y \subseteq X$ is the set of feasible outcomes and preferences are vNM-rational on $\Delta(Y)$. Mutual independence of $Y_i$ and $Y_{-i}$, sovereignty and subutility indices are as on $X$, for lotteries over $Y$ and $x \in Y$. $u_0$ is a positive linear combination of $\{u_{i,i}\}$ on $Y$ if $u_0(x) = c + \sum_i b_i u_{i,i}(x_i)$ for all $x \in Y$, $b_i > 0$.
--
--   $x\,C_i\,y$ if a finite sequence in $Y$ from $x$ to $y$ has adjacent outcomes sharing $x_i$ or sharing $x_{-i}$; $Y$ is **$i$-connected** if $x\,C_i\,y$ for all $x, y \in Y$, and **$I$-connected** if $i$-connected for all $i$. $x\,C\,y$ if a finite sequence in $Y$ has adjacent outcomes with $x^k_{-j} = x^{k+1}_{-j}$ for some $j$; $Y$ is **connected** if $x\,C\,y$ for all $x, y \in Y$.
--
--   **Formalization Note** Lotteries over $Y$ live on the subtype $\uparrow Y$; marginals are pushed into $X_i$, $X_{-i}$; chains are `Relation.ReflTransGen` of the one-step relation on $\uparrow Y$.
-- source:
--   Mori, Individual Sovereignty and Other-Regarding Preferences, arXiv:2606.25904v2, §4, pp. 14–16

import Mathlib
import Definitions.hex_d9.hex_29.Def_MoriSovereignty_Outcomes
import Definitions.hex_b8.hex_62.Def_MoriSovereignty_Lottery

namespace MoriSovereignty

variable {ι : Type*} {X : ι → Type*}

/-- **Mutual independence of `Y_i` and `Y_{-i}`** for a preference on `Δ(Y)`
(arXiv:2606.25904v2, §4, p. 14): indifference between lotteries over `Y` with the same marginal on
individual `i`'s outcome and the same marginal on the others' outcomes.

**Formalization Note** `Y ⊆ X` is a set and lotteries over `Y` are lotteries on the subtype `↥Y`.
Marginals are pushed forward into `X_i` and `X_{-i}`; they are supported on `Y_i` and `Y_{-i}`, so
equality of these pushforwards is equality of the marginals on `Y_i` and `Y_{-i}`. -/
def MutualIndepOn (Y : Set (∀ j, X j)) (r : Pref Y) (i : ι) : Prop :=
  ∀ P Q : Lottery Y, P.map (fun y => y.1 i) = Q.map (fun y => y.1 i) →
    P.map (fun y => projOthers i y.1) = Q.map (fun y => projOthers i y.1) → Indiff r P Q

/-- **Individual sovereignty on `Δ(Y)`** (arXiv:2606.25904v2, §4, p. 15): for any `i` and
`P, Q ∈ Δ(Y)` with `P_{-i} = Q_{-i}`, `P ≿_0 Q` iff `P ≿_i Q`. -/
def SovereignOn (Y : Set (∀ j, X j)) (r0 : Pref Y) (r : ι → Pref Y) : Prop :=
  ∀ (i : ι) (P Q : Lottery Y), P.map (fun y => projOthers i y.1) = Q.map (fun y => projOthers i y.1) →
    (r0 P Q ↔ r i P Q)

/-- **Subutility indices on `Y`** (arXiv:2606.25904v2, Proposition 2, p. 14):
`u(x) = u_{i,i}(x_i) + u_{i,-i}(x_{-i})` for every `x ∈ Y`.

**Formalization Note** `u_{i,i} : Y_i → ℝ` and `u_{i,-i} : Y_{-i} → ℝ` are given as functions on
`X_i` and `X_{-i}`; only their values on `Y_i`, `Y_{-i}` enter, and every function on `Y_i`
(resp. `Y_{-i}`) extends to `X_i` (resp. `X_{-i}`). -/
def IsSubutilityDecompOn (Y : Set (∀ j, X j)) (u : Y → ℝ) (i : ι) (uii : X i → ℝ)
    (uio : Others X i → ℝ) : Prop :=
  ∀ y : Y, u y = uii (y.1 i) + uio (projOthers i y.1)

/-- **`u_0` is a positive linear combination of `{u_{i,i}}` on `Y`** (arXiv:2606.25904v2,
Theorem 3, p. 16): `u_0(x) = c + Σ_i b_i u_{i,i}(x_i)` for every `x ∈ Y`, every `b_i > 0`.

**Formalization Note** The constant `c` is explicit, as in `IsPosLinComb` (the paper drops it,
p. 31). -/
def IsPosLinCombOn [Fintype ι] (Y : Set (∀ j, X j)) (u0 : Y → ℝ) (v : ∀ i, X i → ℝ) : Prop :=
  ∃ (c : ℝ) (b : ι → ℝ), (∀ i, 0 < b i) ∧ ∀ y : Y, u0 y = c + ∑ i, b i * v i (y.1 i)

/-- One step of a `C_i`-chain (arXiv:2606.25904v2, §4, p. 15): adjacent outcomes in `Y` share
individual `i`'s outcome or share the others' outcomes. -/
def CiStep (Y : Set (∀ j, X j)) (i : ι) (x y : Y) : Prop :=
  x.1 i = y.1 i ∨ projOthers i x.1 = projOthers i y.1

/-- **`Y` is `i`-connected** (arXiv:2606.25904v2, §4, p. 15): any `x, y ∈ Y` are joined by a finite
sequence in `Y` whose adjacent outcomes share `x_i` or share `x_{-i}` (`x C_i y`), i.e. `B_i` is a
single block. -/
def IConnectedAt (Y : Set (∀ j, X j)) (i : ι) : Prop :=
  ∀ x y : Y, Relation.ReflTransGen (CiStep Y i) x y

/-- **`Y` is `I`-connected** (arXiv:2606.25904v2, §4, p. 15): `Y` is `i`-connected for every `i`. -/
def IConnected (Y : Set (∀ j, X j)) : Prop :=
  ∀ i : ι, IConnectedAt Y i

/-- One step of a `C`-chain (arXiv:2606.25904v2, §4, p. 16): adjacent outcomes in `Y` differ only
in the outcome of a single individual (`x_{-j} = y_{-j}` for some `j`). -/
def OneStep (Y : Set (∀ j, X j)) (x y : Y) : Prop :=
  ∃ j : ι, projOthers j x.1 = projOthers j y.1

/-- **`Y` is connected** (arXiv:2606.25904v2, §4, p. 16): any `x, y ∈ Y` are joined by a finite
sequence in `Y` changing one individual's outcome at a time (`x C y`). -/
def IsConnected (Y : Set (∀ j, X j)) : Prop :=
  ∀ x y : Y, Relation.ReflTransGen (OneStep Y) x y

end MoriSovereignty



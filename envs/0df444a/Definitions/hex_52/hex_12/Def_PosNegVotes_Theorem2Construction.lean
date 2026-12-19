-- Prove2me | Definitions.hex_52.hex_12.Def_PosNegVotes_Theorem2Construction
-- name    : PosNegVotes_Theorem2Construction
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T17:32:35.173904+00:00
-- url     : https://prove2.me/theorems/52124338-c789-5511-a2f4-0f3b2819a258
-- title:
--   The swap construction of the proof of Theorem 2 and the loss term $\Delta_{N\setminus S}$
-- statement:
--   Fix a group $S$, a committee $W$ ($W^+ = W$, $W^- = \neg(C \setminus W)$), a set $A^+ \subseteq A_S$, $a = |A^+ \cap W^+|$ and $k' = k - a$. Label the candidates of $A^+ \setminus W^+$ as $a_0, \dots, a_{|A^+|-a-1}$ and those of $W^+ \setminus A^+$ as $b_0, \dots, b_{k'-1}$, and let $\phi_j(a_t) = b_{(t+j) \bmod k'}$ for $j = 0, \dots, k'-1$. Let $T(\phi_j)$ be the set of $\neg c \in \neg D_S$ with $c = \phi_j(a)$ for some $a$. With $A = \neg D_S \cup A^+$, the swaps $\mathcal E(\phi_j)$ (add $X$, remove $Y$) are:
--   1. $(\{x\},\{x\})$ for $x \in A \cap P(W)$;
--   2. $(\{\neg x\},\{x\})$ for $\neg x \in (\neg D_S \setminus P(W)) \setminus T(\phi_j)$;
--   3. $(\{x, \neg\phi_j(x)\},\{\neg x, \phi_j(x)\})$ for $x \in A^+ \setminus W^+$ with $\neg\phi_j(x) \in T(\phi_j)$;
--   4. $(\{x\},\{\neg x, \phi_j(x)\})$ for $x \in A^+ \setminus W^+$ with $\neg\phi_j(x) \notin T(\phi_j)$.
--
--   With $w_i = |U_i \cap P(W)|$, the loss term is
--   $$\Delta_{N\setminus S} = -\sum_{j=0}^{k'-1}\sum_{(X,Y) \in \mathcal E(\phi_j)}\Big(\sum_{i \in N\setminus S,\ |U_i \cap Y| = 2}\Big(\frac{1}{w_i} + \frac{1}{w_i - 1}\Big) + \sum_{i \in N\setminus S,\ |U_i \cap Y| = 1}\frac{1}{w_i}\Big).$$
--
--   **Formalization Note** Rule (2) is printed with $D_S$; the negative candidates $\neg D_S$ are meant (notation repair, as in Figure 1). The labellings are functions on $\{0, 1, \dots\}$ whose first values enumerate the two sets.
-- source:
--   Kraiczy, Papasotiropoulos, Pierczyński, Skowron, Proportional Committee Elections with Positive and Negative Votes, arXiv:2503.01985v2, proof of Theorem 2, PDF pp. 8–10

import Mathlib
import Definitions.hex_04.hex_03.Def_PosNegVotes_SymmetricUtility

namespace PosNegVotes

namespace Election

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
variable (E : Election V C)

/-- The swaps `E(φ_j)` of the proof of Theorem 2 (PDF p. 9) for the `j`-th cyclic injection.

Setting (PDF pp. 8–9): `W` is the committee (`W⁺ = W`, `W⁻ = ¬(C ∖ W)`), `A⁺ ⊆ A_S` (`Aplus`),
`a = |A⁺ ∩ W⁺|`, `k' = k − a`; the candidates of `A⁺ ∖ W⁺` are labelled `a_0, …, a_{d⁺−a−1}`
(`al 0, …, al (|A⁺| − a − 1)`) and those of `W⁺ ∖ A⁺` are labelled `b_0, …, b_{k'−1}`
(`bl 0, …, bl (k'−1)`); `φ_j(a_t) = b_{(t+j) mod k'}`. `T(φ_j)` is the set of `¬c ∈ ¬D_S` with
`c = φ_j(a)` for some `a ∈ A⁺ ∖ W⁺`. A swap `(X, Y)` adds `X` and removes `Y`:

1. `({x}, {x})` for `x ∈ A ∩ W`, `A = ¬D_S ∪ A⁺` (`x ∈ A⁺ ∩ W⁺`, or `x = ¬c` with `c ∈ D_S ∖ W⁺`);
2. `({¬x}, {x})` for `¬x ∈ (¬D_S ∖ W) ∖ T(φ_j)` (i.e. `x ∈ D_S ∩ W⁺`, `¬x ∉ T(φ_j)`);
3. `({x, ¬φ_j(x)}, {¬x, φ_j(x)})` for `x ∈ A⁺ ∖ W⁺` with `¬φ_j(x) ∈ T(φ_j)`;
4. `({x}, {¬x, φ_j(x)})` for `x ∈ A⁺ ∖ W⁺` with `¬φ_j(x) ∉ T(φ_j)`.

**Formalization Note** Items of `C ∪ ¬C` are `C ⊕ C` (`Sum.inr c = ¬c`). Rule (2) is printed
with `D_S` where the negative candidates `¬D_S` are meant (notation repair). `¬φ_j(x) ∈ T(φ_j)`
holds iff `φ_j(x) ∈ D_S`. -/
def swaps (S : Finset V) (W Aplus : Finset C) (al bl : ℕ → C) (j : ℕ) :
    Finset (Finset (C ⊕ C) × Finset (C ⊕ C)) :=
  let a := (Aplus ∩ W).card
  let p := Aplus.card - a
  let k' := E.k - a
  let DS := E.commonDisapproved S
  let φ : ℕ → C := fun t => bl ((t + j) % k')
  let Tφ : Finset C := ((Finset.range p).image φ).filter (· ∈ DS)
  let swaps1 : Finset (Finset (C ⊕ C) × Finset (C ⊕ C)) :=
    (Aplus ∩ W).image (fun x => ({Sum.inl x}, {Sum.inl x}))
  let swaps1' : Finset (Finset (C ⊕ C) × Finset (C ⊕ C)) :=
    (DS \ W).image (fun c => ({Sum.inr c}, {Sum.inr c}))
  let swaps2 : Finset (Finset (C ⊕ C) × Finset (C ⊕ C)) :=
    ((DS ∩ W) \ Tφ).image (fun c => ({Sum.inr c}, {Sum.inl c}))
  let swaps3 : Finset (Finset (C ⊕ C) × Finset (C ⊕ C)) :=
    ((Finset.range p).filter (fun t => φ t ∈ DS)).image
      (fun t => ({Sum.inl (al t), Sum.inr (φ t)}, {Sum.inr (al t), Sum.inl (φ t)}))
  let swaps4 : Finset (Finset (C ⊕ C) × Finset (C ⊕ C)) :=
    ((Finset.range p).filter (fun t => φ t ∉ DS)).image
      (fun t => ({Sum.inl (al t)}, {Sum.inr (al t), Sum.inl (φ t)}))
  swaps1 ∪ swaps1' ∪ swaps2 ∪ swaps3 ∪ swaps4

/-- The loss term of the proof of Theorem 2 (PDF p. 10), with `w_i = |U_i ∩ W|`:
`Δ_{N∖S} = − ∑_{j=0}^{k'−1} ∑_{(X,Y) ∈ E(φ_j)} ( ∑_{i ∈ N∖S, |U_i ∩ Y| = 2} (1/w_i + 1/(w_i − 1))
  + ∑_{i ∈ N∖S, |U_i ∩ Y| = 1} 1/w_i )`. -/
noncomputable def swapLoss (S : Finset V) (W Aplus : Finset C) (al bl : ℕ → C) : ℝ :=
  -∑ j ∈ Finset.range (E.k - (Aplus ∩ W).card), ∑ XY ∈ E.swaps S W Aplus al bl j, ∑ i ∈ (Finset.univ \ S),
      (if (E.ballotItems i ∩ XY.2).card = 2 then
          1 / (E.utility i W : ℝ) + 1 / ((E.utility i W : ℝ) - 1)
        else if (E.ballotItems i ∩ XY.2).card = 1 then 1 / (E.utility i W : ℝ) else 0)

end Election

end PosNegVotes



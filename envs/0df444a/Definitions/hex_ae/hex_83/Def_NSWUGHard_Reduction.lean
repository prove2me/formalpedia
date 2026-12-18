-- Prove2me | Definitions.hex_ae.hex_83.Def_NSWUGHard_Reduction
-- name    : NSWUGHard_Reduction
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:59:38.094492+00:00
-- url     : https://prove2.me/theorems/ae83d862-7dfc-5c33-8452-ad4f737c1231
-- title:
--   The reduction instance of Theorem 4.1 and the functions f_a
-- statement:
--   From a unique games instance $(A\cup B,E,\Pi,[R])$, $\varepsilon$, $\delta$ and a large-good value $\lambda$: agents $(a,x)$ for $a\in A$, $x\in\{0,1,2\}^R$; one small good $(b,(a^1,x^1),\dots,(a^4,x^4))$ for every $b\in B$, ordered neighbours $a^1,\dots,a^4\in\mathrm{Nbd}(b)$ (with repetition) and $x^1,\dots,x^4$, valued
--   $$q=\frac{p_\varepsilon(x^1\circ\pi_{b,a^1},\dots,x^4\circ\pi_{b,a^4})}{|B|\,\delta_B^4}$$
--   by the agents $(a^1,x^1),\dots,(a^4,x^4)$ and $0$ by the others, where $x\circ\pi=(x_{\pi(1)},\dots,x_{\pi(R)})$, $\pi_{b,a}=\pi_{a,b}^{-1}$ and $\delta_B=|\mathrm{Nbd}(b)|$; $2\cdot3^{R-1}$ large goods for each $a$, valued $\lambda$ by the agents $(a,x)$ and $0$ by the others ($\lambda=1/\varepsilon$ in Theorem 4.1); and $\lfloor\delta|A|\rfloor3^{R-1}$ dummy goods valued $(1-\varepsilon)/(|A|3^{R-1})$ by every agent. For an allocation $X$, $f_a(x)=1$ if $(a,x)$ is allocated one of the large goods of $a$, else $0$.
-- source:
--   Vignesh Viswanathan, Improved Hardness Results for Nash Social Welfare, Budgeted Allocation and GAP via the Unique Games Conjecture, arXiv:2605.27098v2, Section 4.1, p. 14 (PDF 14); f_a, p. 17 (PDF 17)

import Mathlib
import Definitions.hex_2f.hex_d4.Def_NSWUGHard_Allocation
import Definitions.hex_b0.hex_52.Def_NSWUGHard_UniqueGames
import Definitions.hex_2b.hex_56.Def_NSWUGHard_PEps

noncomputable section
open Classical

namespace NSWUGHard

namespace UGInstance

variable (L : UGInstance)

/-- Agents of the reduction (arXiv:2605.27098v2, Section 4.1, p. 14): one agent `(a, x)` for every
`a ∈ A` and `x ∈ {0, 1, 2}^R`. -/
abbrev RAgent : Type := Fin L.nA × (Fin L.R → Fin 3)

/-- Small goods: one good `(b, (a¹, x¹), …, (a⁴, x⁴))` for every `b ∈ B`, every ordered quadruple of
(not necessarily distinct) neighbours `a¹, …, a⁴ ∈ Nbd(b)` and every `x¹, …, x⁴ ∈ {0,1,2}^R`. -/
abbrev SmallGood : Type :=
  {s : Fin L.nB × (Fin 4 → L.RAgent) // ∀ j, ((s.2 j).1, s.1) ∈ L.E}

/-- Large goods: `2·3^{R−1}` for every `a ∈ A`; `(a, k)` is the `k`-th large good of `a`. -/
abbrev LargeGood : Type := Fin L.nA × Fin (2 * 3 ^ (L.R - 1))

/-- Dummy goods: `⌊δ|A|⌋·3^{R−1}` of them. -/
abbrev DummyGood (δ : ℝ) : Type := Fin (⌊δ * (L.nA : ℝ)⌋₊ * 3 ^ (L.R - 1))

/-- All goods of the reduction instance. -/
abbrev RGood (δ : ℝ) : Type := L.SmallGood ⊕ L.LargeGood ⊕ L.DummyGood δ

/-- The value `q(b, (a¹,x¹), …, (a⁴,x⁴)) = p_ε(x¹∘π_{b,a¹}, …, x⁴∘π_{b,a⁴}) / (|B|·δ_B⁴)` of a small
good (p. 14), where `x∘π = (x_{π(1)}, …, x_{π(R)})`, `π_{b,a} = π_{a,b}⁻¹` and `δ_B = |Nbd(b)|`
(the common right degree of a right-regular graph). -/
def smallValue (ε : ℝ) (s : L.SmallGood) : ℝ :=
  pEps L.R ε (fun j => (s.1.2 j).2 ∘ ⇑(L.perm ((s.1.2 j).1, s.1.1))⁻¹) /
    ((L.nB : ℝ) * (L.degB s.1.1 : ℝ) ^ 4)

/-- **The reduction instance of Theorem 4.1** (Section 4.1, p. 14), with the large-good value as a
parameter (`1/ε` in Theorem 4.1, `c/(|A|3^R)` in the GAP instance of Theorem 1.3): the small good
`(b, (a¹,x¹), …, (a⁴,x⁴))` is valued at `q(…)` by the agents `(a¹,x¹), …, (a⁴,x⁴)` (once by an agent
that occurs several times) and `0` by the others; the large goods of `a` are valued at
`largeVal` by the agents `(a, x)` and `0` by the others; every dummy good is valued at
`(1 − ε)/(|A|·3^{R−1})` by every agent. -/
def redVal (ε δ largeVal : ℝ) (u : L.RAgent) : L.RGood δ → ℝ
  | Sum.inl s => if ∃ j, s.1.2 j = u then L.smallValue ε s else 0
  | Sum.inr (Sum.inl g) => if g.1 = u.1 then largeVal else 0
  | Sum.inr (Sum.inr _) => (1 - ε) / ((L.nA : ℝ) * 3 ^ (L.R - 1))

/-- `(a, x)` is allocated, in `X`, one of the large goods of `a` (the large goods it values
positively). -/
def OwnLargeRecipient {δ : ℝ} (X : Allocation L.RAgent (L.RGood δ)) (u : L.RAgent) : Prop :=
  ∃ k, X (Sum.inr (Sum.inl (u.1, k))) = some u

/-- `f_a(x) = 1` if `(a, x)` is allocated a large good (of `a`) in `X`, else `0` (p. 17). -/
def fA {δ : ℝ} (X : Allocation L.RAgent (L.RGood δ)) (a : Fin L.nA) (x : Fin L.R → Fin 3) : ℝ :=
  if L.OwnLargeRecipient X (a, x) then 1 else 0

end UGInstance

end NSWUGHard



-- Prove2me | Definitions.hex_47.hex_d7.Def_Turing1936_Defines
-- name    : Turing1936_Defines
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:24:26.389803+00:00
-- url     : https://prove2.me/theorems/47d76eff-098b-5525-8981-cc651924d069
-- title:
--   Sequences defined by axioms (§9 II) and the two definitions of a computable function of an integral variable (§10)
-- statement:
--   * $P$ = $(\exists u)N(u)\ \&\ (x)(N(x)\to(\exists y)F(x,y))\ \&\ (x)(y)(F(x,y)\to N(y))$; $F^{(n)}$ = $F(u,u')\ \&\cdots\&\ F(u^{(n-1)},u^{(n)})$.
--   * $\mathfrak A$ **defines** the sequence $\alpha$ (§9 II): $\mathfrak A\to P$ is provable, $-\mathfrak A$ is not provable, and for every $n\ge0$, $(A_n)\ \mathfrak A\ \&\ F^{(n)}\to G_\alpha(u^{(n)})$ is provable exactly when the $n$-th figure of $\alpha$ is $1$, and $(B_n)\ \mathfrak A\ \&\ F^{(n)}\to(-G_\alpha(u^{(n)}))$ exactly when it is $0$.
--   * $\gamma(\alpha,n)$ is the number of figures 1 between the $n$-th and $(n+1)$-th figure 0 of $\alpha$ (the 0-th 0 being the start); $\varphi$ is **computable** (first definition) if $\varphi(n)=\gamma(\alpha,n)$ for all $n$, for a computable $\alpha$ with infinitely many 0s.
--   * $\mathfrak A$ is **contradiction-free** if no $\mathfrak A\ \&\ F^{(N)}$ is refutable. $\varphi$ is computable in the **second (axiomatic) sense** if some contradiction-free $\mathfrak A_\varphi$ with $\mathfrak A_\varphi\to P$ provable proves, for each $n$, some $\mathfrak A_\varphi\ \&\ F^{(N)}\to H(u^{(n)},u^{(\varphi(n))})$ and, for each $m\ne\varphi(n)$, some $\mathfrak A_\varphi\ \&\ F^{(N')}\to(-H(u^{(n)},u^{(m)}))$; for two variables the same with $K(x,y,z)$ meaning $\varphi(x,y)=z$ (proof of (ii)).
--
--   **Formalization Note** Two corrections, disclosed in the items that use them: (1) in "𝔄 defines α" the formula of the other figure must be unprovable (with only "one of $(A_n)$, $(B_n)$ provable", $P\ \&\ -F(u,u')\ \&\ G_\alpha(u)$ defines every sequence beginning with 1); (2) "contradiction-free" excludes refutable $\mathfrak A\ \&\ F^{(N)}$ (otherwise $P\ \&\ -F(u,u')$ makes every function computable).
-- source:
--   Turing, Proc. London Math. Soc. (2) 42 (1937) 230–265 and (2) 43 (1937) 544–546; §9 II pp. 252–253; §10 p. 254, p. 257

import Mathlib
import Definitions.hex_7f.hex_c3.Def_Turing1936_UnM

/-!
# Sequences defined by axioms (§9 II) and the two definitions of a computable function (§10)

Turing, Proc. London Math. Soc. (2) 42, §9 II (pp. 252–253) and §10 (p. 254; proof of (ii),
p. 257).

* `P` is the part of the Peano axioms used by Turing,
  `(∃u)N(u) & (x)(N(x) → (∃y)F(x,y)) & (x)(y)(F(x,y) → N(y))` (the free `x, y` of the printed
  last conjunct are read universally, as Hilbert–Ackermann read the free variables of an axiom).
* `F⁽ⁿ⁾` is `F(u,u′) & F(u′,u″) & … & F(u⁽ⁿ⁻¹⁾,u⁽ⁿ⁾)`; `𝔄 & F⁽⁰⁾` is `𝔄`.
* **"𝔄 defines α" (correction, §9 II).** The paper asks that `−𝔄` be unprovable and that, for
  each `n`, one of `(Aₙ)`, `(Bₙ)` be provable. With only that, `𝔄 = P & −F(u,u′) & G_α(u)`
  "defines" every sequence beginning with `1` (for `n ≥ 1` both `(Aₙ)` and `(Bₙ)` follow from
  `F(u,u′) & −F(u,u′)`), including non-computable ones. Here `𝔄` defines `α` when `(Aₙ)` is
  provable exactly when the `n`-th figure is `1` and `(Bₙ)` exactly when it is `0`, i.e. the
  formula of the other figure is not provable (the property the machine `𝒦_α` of p. 253 uses).
* **Contradiction-free (correction, §10).** An axiom `𝔄_φ` is used only together with `F⁽ᴺ⁾`;
  "contradiction-free" is taken as: no `𝔄 & F⁽ᴺ⁾` is refutable (for `N = 0`: `−𝔄` is not
  provable, the paper's condition). With only `−𝔄` unprovable, the axiom `P & −F(u,u′)` would
  make every function computable in the second sense.
* The figures of the sequence defined by `𝔄` are indexed from `0`: the `x`-th figure, for
  `x = 0, 1, 2, …` the non-negative integers `u, u′, u″, …`, is `1` when `G_α(u⁽ˣ⁾)` and `0`
  when `−G_α(u⁽ˣ⁾)`.
-/

namespace Turing1936

open Formula

/-- The part `P` of the Peano axioms (§9 II, p. 252). -/
def axP : Formula :=
  conjList (ex (uVar 0) (pN (uVar 0)))
    [all vx (imp (pN vx) (ex vy (pF vx vy))), all vx (all vy (imp (pF vx vy) (pN vy)))]

/-- `𝔄 & F⁽ⁿ⁾ = 𝔄 & F(u,u′) & … & F(u⁽ⁿ⁻¹⁾,u⁽ⁿ⁾)` (§9 II, p. 252). -/
def withChain (A : Formula) (n : ℕ) : Formula :=
  conjList A ((List.range n).map (fun r => pF (uVar r) (uVar (r + 1))))

/-- `𝔄` is contradiction-free: no `𝔄 & F⁽ᴺ⁾` is refutable (see the module note). -/
def ContradictionFree (A : Formula) : Prop := ∀ N : ℕ, ¬ Provable (neg (withChain A N))

/-- `𝔄` defines the sequence `α` (§9 II, pp. 252–253, with the correction of the module note):
`𝔄 → P` is provable (the terms of `𝔄` include `P`), `−𝔄` is not provable, and for each `n`
`(Aₙ) 𝔄 & F⁽ⁿ⁾ → G_α(u⁽ⁿ⁾)` is provable exactly when the `n`-th figure of `α` is `1`, and
`(Bₙ) 𝔄 & F⁽ⁿ⁾ → (−G_α(u⁽ⁿ⁾))` is provable exactly when it is `0` (figures indexed from
`n = 0`, the figure at the first non-negative integer `u`). The clause `¬ ⊢ −𝔄` is the paper's;
it also follows from the last clause. -/
def DefinesSeq (A : Formula) (α : ℕ → Bool) : Prop :=
  Provable (imp A axP) ∧ ¬ Provable (neg A) ∧
    ∀ n : ℕ, (Provable (imp (withChain A n) (pGa (uVar n))) ↔ α n = true) ∧
      (Provable (imp (withChain A n) (neg (pGa (uVar n)))) ↔ α n = false)

/-! ### Computable functions of an integral variable (§10, p. 254) -/

/-- `γ(α, n)`: the number of figures `1` between the `n`-th and the `(n+1)`-th figure `0` of
`α`, the `0`-th figure `0` being the start of `α` (so `γ(α,0)` counts the `1`s before the first
`0`). Meant for `α` with infinitely many `0`s. -/
noncomputable def gammaFn (α : ℕ → Bool) (n : ℕ) : ℕ :=
  match n with
  | 0 => Nat.nth (fun i => α i = false) 0
  | n + 1 => Nat.nth (fun i => α i = false) (n + 1) - Nat.nth (fun i => α i = false) n - 1

/-- First definition (§10, p. 254): `φ` is computable if `φ(n) = γ(α, n)` for all `n`, for some
computable sequence `α` in which `0` appears infinitely often. -/
def CompFn (φ : ℕ → ℕ) : Prop :=
  ∃ α : ℕ → Bool, ComputableSeq α ∧ (∀ N, ∃ i, N ≤ i ∧ α i = false) ∧ ∀ n, φ n = gammaFn α n

/-- Second definition (§10, p. 254): with `H(x,y)` meaning `φ(x) = y`, there is a
contradiction-free axiom `𝔄_φ` with `𝔄_φ → P` provable such that for each `n` some
`𝔄_φ & F⁽ᴺ⁾ → H(u⁽ⁿ⁾, u⁽φ⁽ⁿ⁾⁾)` is provable, and for each `m ≠ φ(n)` some
`𝔄_φ & F⁽ᴺ'⁾ → (−H(u⁽ⁿ⁾, u⁽ᵐ⁾))` is provable. -/
def CompFnAx (φ : ℕ → ℕ) : Prop :=
  ∃ A : Formula, ContradictionFree A ∧ Provable (imp A axP) ∧
    (∀ n, ∃ N, Provable (imp (withChain A N) (pH (uVar n) (uVar (φ n))))) ∧
    (∀ n m, m ≠ φ n → ∃ N', Provable (imp (withChain A N') (neg (pH (uVar n) (uVar m)))))

/-- A computable function of two integral variables (§10; the axiomatic form used in the proof
of (ii), p. 257, with `K(x,y,z)` meaning `φ(x,y) = z`). -/
def CompFn2Ax (φ : ℕ → ℕ → ℕ) : Prop :=
  ∃ A : Formula, ContradictionFree A ∧ Provable (imp A axP) ∧
    (∀ a b, ∃ N, Provable (imp (withChain A N) (pK3 (uVar a) (uVar b) (uVar (φ a b))))) ∧
    (∀ a b p, p ≠ φ a b → ∃ N',
      Provable (imp (withChain A N') (neg (pK3 (uVar a) (uVar b) (uVar p)))))

end Turing1936



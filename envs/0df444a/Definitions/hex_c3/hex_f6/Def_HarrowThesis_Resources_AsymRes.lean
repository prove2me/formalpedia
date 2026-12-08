-- Prove2me | Definitions.hex_c3.hex_f6.Def_HarrowThesis_Resources_AsymRes
-- name    : HarrowThesis_Resources_AsymRes
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:19:18.710619+00:00
-- url     : https://prove2.me/theorems/c3f6d33a-45d5-5379-89df-725c13a79cc7
-- title:
--   Asymptotic resources $\mathcal R$ (Definition 1.15), resource inequalities $\alpha\ge\beta$ (Definition 1.16), addition, scaling, equivalence and $o$ terms
-- statement:
--   **Definition 1.15** (p. 35). An asymptotic resource $\alpha$ is a sequence $(\alpha_n)_n$ of finite depth-$\ell$ resources $\alpha_n=((\mathcal N_{n,1}:\omega_{n,1}),\dots,(\mathcal N_{n,\ell}:\omega_{n,\ell}))$ (fixed depth $\ell$, genuine operations and test states) such that (1.10) $\alpha_n\overset{*}{\ge}\alpha_{n-1}$ for all $n\ge1$, and (1.11) for any $\delta>0$, any integer $k\ge1$ and all sufficiently large $n$, $\alpha_{\lfloor n(1+\delta)\rfloor}\overset{*}{\ge}(\alpha_{\lfloor n/k\rfloor})^{\otimes k}\overset{*}{\ge}\alpha_{\lfloor n(1-\delta)\rfloor}$ ("quasi-i.i.d."). $\mathcal R$ is the set of asymptotic resources (`AsymRes.InR`).
--
--   **Definition 1.16** (p. 35). $\alpha\ge\beta$ if for any $\delta>0$ there is an integer $k\ge1$ such that for any $\varepsilon>0$ there is $N$ such that for all $n\ge N$ there is an $\varepsilon$-valid elementary protocol $\mathbf P^{(n)}$ on $(\alpha_{\lfloor n/k\rfloor})^{\times k}$ ($k$ sequential uses of $\alpha_{\lfloor n/k\rfloor}$) with $\|\mathbf P^{(n)}[(\alpha_{\lfloor n/k\rfloor})^{\times k}]-\mathbf S[\beta_{\lfloor(1-\delta)n\rfloor}]\|\le\varepsilon$.
--
--   **Definition 1.19** (p. 37): $\alpha+\beta=(\gamma_n)_n$, $\gamma_n=(\alpha_n,\beta_n)$ (concatenation, depth $\ell+\ell'$). **Definition 1.20** (p. 37): $z\alpha=(\alpha_{\lfloor zn\rfloor})_n$ for a positive real $z$. **Definition 1.23** (p. 39): $\alpha\equiv\beta$ iff $\alpha\ge\beta$ and $\beta\ge\alpha$. **Definition 1.33** (p. 41): $\alpha+o\gamma\ge\beta$ if $\alpha+w\gamma\ge\beta$ for every $w>0$. **Definition 1.18** (p. 36): the i.i.d. resource $\langle\mathcal N:\omega\rangle$ has $\alpha_n=(\mathcal N^{\otimes n}:\omega^{\otimes n})$. Finite sums of resources are iterated additions (the empty sum is the null resource of depth 0). A finite resource is **one-way** (Lemma 1.17) if it is static (no inputs) or leaves nothing on Alice's side and takes no input from Bob (like $\mathcal N^{A'\to BE}$); a resource is one-way if all its finite resources are.
--
--   **Formalization Note** Floors of nonnegative reals are `Nat.floor` and $\lfloor n/k\rfloor$ is natural-number division. The book's sequences start at $n=1$; $\alpha_0$ is part of the data because (1.10) at $n=1$ and $z\alpha$ for $zn<1$ refer to it. "Any integer $k$" in (1.11) and "an integer $k$" in Definition 1.16 are read as $k\ge1$ ($\lfloor n/k\rfloor$ and "$k$ sequential uses" need $k\ne0$). For $\delta\ge1$, $\lfloor n(1-\delta)\rfloor$ is $0$; these cases follow from the small-$\delta$ ones through (1.10), so nothing changes.
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, Definitions 1.15–1.16, p. 35; Definitions 1.18–1.20, pp. 36–37; Definition 1.23, p. 39; Definition 1.33, p. 41

import Mathlib
import Definitions.hex_7e.hex_50.Def_HarrowThesis_Resources_Protocol

/-!
# Asymptotic resources and resource inequalities (Harrow, Definitions 1.15–1.20, 1.23, 1.33)

Harrow, arXiv:quant-ph/0512255v1, §1.2.3, pp. 35–37, Definition 1.23 (p. 39) and Definition 1.33
(p. 41). Floors `⌊x⌋` of nonnegative reals are `Nat.floor`; `⌊n/k⌋` for integers is `n / k`.
-/

open scoped Matrix ComplexOrder MatrixMap

namespace HarrowThesis.Resources

/-- A sequence `(α_n)_n` of finite depth-ℓ resources (Definition 1.15, p. 35): `seq n` is
`α_n = ((N_{n,1} : ω_{n,1}), …, (N_{n,ℓ} : ω_{n,ℓ}))`, as a list, and `depth = ℓ`. The book indexes
from `n = 1`; `α_0` is also part of the data because (1.10) at `n = 1` and `zα = (α_{⌊zn⌋})_n` for
`zn < 1` refer to it. Membership in `R` is `AsymRes.InR`. -/
structure AsymRes where
  /-- The depth `ℓ`. -/
  depth : ℕ
  /-- The finite depth-ℓ resources `α_n`. -/
  seq : ℕ → List FinRes

/-- **Asymptotic resources** `α ∈ R`, Harrow, arXiv:quant-ph/0512255v1, Definition 1.15, p. 35:
every `α_n` is a depth-ℓ resource of genuine finite resources (Definition 1.5: CPTP operations,
test states), and

* (1.10) `α_n *≥ α_{n−1}` for all `n ≥ 1`;
* (1.11) (quasi-i.i.d.) for any `δ > 0`, any integer `k ≥ 1` and all sufficiently large `n`,
  `α_{⌊n(1+δ)⌋} *≥ (α_{⌊n/k⌋})^{⊗k} *≥ α_{⌊n(1−δ)⌋}`. -/
def AsymRes.InR (α : AsymRes) : Prop :=
  (∀ n, (α.seq n).length = α.depth) ∧
  (∀ n, ∀ r ∈ α.seq n, r.IsValid) ∧
  (∀ n : ℕ, 1 ≤ n → ListReduces (α.seq n) (α.seq (n - 1))) ∧
  (∀ δ : ℝ, 0 < δ → ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n ≥ N,
    ListReduces (α.seq ⌊(n : ℝ) * (1 + δ)⌋₊) (listTensorPow (α.seq (n / k)) k) ∧
    ListReduces (listTensorPow (α.seq (n / k)) k) (α.seq ⌊(n : ℝ) * (1 - δ)⌋₊))

/-- **Asymptotic resource inequality** `α ≥ β`, Harrow, arXiv:quant-ph/0512255v1,
Definition 1.16, p. 35: for any `δ > 0` there exists an integer `k ≥ 1` such that for any `ε > 0`
there exists `N` such that for all `n ≥ N` there is an `ε`-valid elementary protocol `P^{(n)}` on
`(α_{⌊n/k⌋})^{×k}` (`k` sequential uses of `α_{⌊n/k⌋}`) with
`‖P^{(n)}[(α_{⌊n/k⌋})^{×k}] − S[β_{⌊(1−δ)n⌋}]‖ ≤ ε`. -/
def AsymRes.Ge (α β : AsymRes) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ k : ℕ, 1 ≤ k ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
    Achieves (listTimes (α.seq (n / k)) k) (standardProtocol (β.seq ⌊(1 - δ) * (n : ℝ)⌋₊)) ε ε

/-- **Addition** of resources, Definition 1.19, p. 37: `α + β = (γ_n)_n`,
`γ_n = (α_n, β_n)` (concatenation; depth `ℓ + ℓ′`). -/
def AsymRes.add (α β : AsymRes) : AsymRes where
  depth := α.depth + β.depth
  seq n := α.seq n ++ β.seq n

instance : Add AsymRes := ⟨AsymRes.add⟩

/-- **Multiplication** by a real number, Definition 1.20, p. 37: `zα = (α_{⌊zn⌋})_n`. The book
defines it for positive real `z` (`R × R₊ → R`); every statement using it assumes `0 < z`. -/
noncomputable def AsymRes.smul (z : ℝ) (α : AsymRes) : AsymRes where
  depth := α.depth
  seq n := α.seq ⌊z * (n : ℝ)⌋₊

noncomputable instance : SMul ℝ AsymRes := ⟨AsymRes.smul⟩

/-- **Equivalent resources**, Definition 1.23, p. 39: `α ≡ β` iff `α ≥ β` and `β ≥ α`. -/
def AsymRes.Equiv (α β : AsymRes) : Prop :=
  α.Ge β ∧ β.Ge α

/-- **Sublinear o terms**, Definition 1.33, p. 41: `α + oγ ≥ β` if `α + wγ ≥ β` for every `w > 0`. -/
def AsymRes.GePlusO (α γ β : AsymRes) : Prop :=
  ∀ w : ℝ, 0 < w → (α + w • γ).Ge β

/-- The **i.i.d. resource** `⟨N : ω⟩`, Definition 1.18, p. 36: `α_n = (N^{⊗n} : ω^{⊗n})`
(depth 1). -/
noncomputable def AsymRes.iid (r : FinRes) : AsymRes where
  depth := 1
  seq n := [r.tensorPow n]

/-- A **one-way** finite resource (Lemma 1.17, p. 36): a static resource `A_ρ` (no inputs on either
side) or a dynamic resource which leaves nothing on Alice's side and takes no input from Bob, like
`N^{A′→BE}` (trivial = one-dimensional system). -/
def FinRes.IsOneWay (r : FinRes) : Prop :=
  (Fintype.card r.slot.Ain = 1 ∧ Fintype.card r.slot.Bin = 1) ∨
    (Fintype.card r.slot.Aout = 1 ∧ Fintype.card r.slot.Bin = 1)

/-- A **one-way** asymptotic resource (Lemma 1.17): it consists entirely of one-way finite
resources. -/
def AsymRes.IsOneWay (α : AsymRes) : Prop :=
  ∀ n, ∀ r ∈ α.seq n, r.IsOneWay

/-- The null resource (depth 0): the empty sum of resources. -/
def AsymRes.zero : AsymRes where
  depth := 0
  seq _ := []

/-- A finite sum `α₁ + ⋯ + α_m` of resources (Definition 1.19 iterated; the empty sum is the null
resource). -/
def AsymRes.sum : List AsymRes → AsymRes
  | [] => AsymRes.zero
  | α :: l => α + AsymRes.sum l

end HarrowThesis.Resources



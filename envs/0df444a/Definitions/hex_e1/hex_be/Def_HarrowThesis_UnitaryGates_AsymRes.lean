-- Prove2me | Definitions.hex_e1.hex_be.Def_HarrowThesis_UnitaryGates_AsymRes
-- name    : HarrowThesis_UnitaryGates_AsymRes
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T14:35:06.49997+00:00
-- url     : https://prove2.me/theorems/e1bebfd5-6cbe-59c3-be33-574625ce32ea
-- title:
--   Asymptotic resources, the resource inequality $\alpha\ge\beta$, sums and scalar multiples (Definitions 1.15–1.20)
-- statement:
--   An asymptotic resource is a sequence $(\alpha_n)_n$ of depth-$\ell$ finite resources (Definition 1.15, p. 35; membership in $\mathcal R$ is `AsymRes.InR`). **Definition 1.16** (p. 35): $\alpha\ge\beta$ iff for every $\delta>0$ there is an integer $k\ge1$ such that for every $\varepsilon>0$ and all large $n$ some $\varepsilon$-valid protocol on $(\alpha_{\lfloor n/k\rfloor})^{\times k}$ outputs a resource $\varepsilon$-close to $S[\beta_{\lfloor(1-\delta)n\rfloor}]$. Sum $\alpha+\beta=(\alpha_n,\beta_n)_n$ (Definition 1.19), scalar multiple $z\alpha=(\alpha_{\lfloor zn\rfloor})_n$ (Definition 1.20, used for $z>0$), the i.i.d. resource $\langle\mathcal N:\omega\rangle=((\mathcal N:\omega)^{\otimes n})_n$ (Definition 1.18) and the null resource. This module duplicates, unchanged, the corresponding module of the Chapter 1 draft (`HarrowThesis.Resources`, mission 01, not yet published; drafts cannot import drafts).
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, Definitions 1.15, 1.16, 1.18–1.20, pp. 35–37

import Mathlib
import Definitions.hex_28.hex_04.Def_HarrowThesis_UnitaryGates_Protocol

/-!
# Asymptotic resources and resource inequalities (Harrow, Definitions 1.15–1.20, 1.23, 1.33)

Harrow, arXiv:quant-ph/0512255v1, §1.2.3, pp. 35–37, Definition 1.23 (p. 39) and Definition 1.33
(p. 41). Floors `⌊x⌋` of nonnegative reals are `Nat.floor`; `⌊n/k⌋` for integers is `n / k`.

This module duplicates the Chapter 1 draft `HarrowThesis.Resources` (chunk 01, not yet published:
drafts cannot import drafts) in the Chapter 2 sub-namespace, unchanged except where noted.
-/

open scoped Matrix ComplexOrder MatrixMap

namespace HarrowThesis.UnitaryGates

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

end HarrowThesis.UnitaryGates



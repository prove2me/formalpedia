-- Prove2me | Definitions.hex_91.hex_01.Def_SmoothVDCP_Algebra
-- name    : SmoothVDCP_Algebra
-- status  : Definition
-- author  : @agupte
-- created : 2026-12-12T06:44:01.6138+00:00
-- url     : https://prove2.me/theorems/9101b34a-f05a-5b31-a559-43ae5d0c7523
-- title:
--   Binomial basis, label functions and $p$-ary Fourier samples
-- statement:
--   This file collects the algebraic notions used throughout the mission. Let $p$ be a natural number (prime in all applications) and write $\mathbb Z_p=\mathbb Z/p\mathbb Z$.
--
--   1. **Binomial polynomials.** For $x\in\mathbb Z_p$ and $d\in\mathbb N$, $\binom{x}{d}\in\mathbb Z_p$ is the residue of the integer binomial coefficient $\binom{\bar x}{d}$, where $\bar x\in\{0,\dots,p-1\}$ is the canonical representative of $x$.
--   2. **Finite-difference coefficients.** For $g:\mathbb Z_p\to M$ with $M$ a $\mathbb Z_p$-module,
--   $$a^{(d)}(g)=\sum_{x=0}^{d}(-1)^{d-x}\binom{d}{x}\,g(x).$$
--   These are the coefficients of $g$ in the binomial basis (Lemma 3.5).
--   3. **Label functions.** $\mathrm{Vanishing}(p,L)$ is the set of functions $f:\mathbb Z_p\to L$ with $f(0)=0$.
--   4. **Combined label.** For $f_1,\dots,f_\ell:\mathbb Z_p\to L$ and $\mathbf u,\mathbf z\in\mathbb Z_p^\ell$,
--   $$g(t)=\sum_{i=1}^{\ell}\bigl(f_i(z_i+tu_i)-f_i(z_i)\bigr),$$
--   the label produced by the state combination procedure (Lemma 4.5, equation (5)); it vanishes at $t=0$.
--   5. **Fourier sample amplitudes.** For a finite abelian group $H$, a label $f:\mathbb Z_p\to\widehat H$ into the group of complex characters of $H$, and $s\in H$, the $p$-ary Fourier sample is
--   $$|\varphi^{f,s}_H\rangle=\frac1{\sqrt p}\sum_{x\in\mathbb F_p}\chi_s(f(x))\,|x\rangle,\qquad \chi_s(a)=a(s),$$
--   and $\mathrm{fourierAmp}(f,s,x)=\chi_s(f(x))/\sqrt p$ is the amplitude of $|x\rangle$ (Notation 4.1).
--   6. **Annihilator.** For a subgroup $A\le\widehat H$, $A^\perp=\{h\in H: a(h)=1\text{ for all }a\in A\}$ (Definition 3.10, read through the canonical isomorphism $H\cong\widehat{\widehat H}$).
--
--   **Formalization Note** The dual group $\widehat H$ is Mathlib's `AddChar H ℂ`, whose group law is pointwise multiplication of characters; $\chi_s(a)=a(s)$ is the canonical double-dual pairing.
-- source:
--   A. Gupte, A Quasipolynomial Quantum Algorithm for the Vector Dihedral Coset Problem with Smooth Modulus, arXiv:2611.18857v1 (13 Nov 2026), https://arxiv.org/abs/2611.18857v1, §3.2 (Lemma 3.5), §3.3 (Definitions 3.8, 3.10), §4 (Notation 4.1, Lemma 4.5 eq. (5))

import Mathlib

/-!
# Binomial basis, label functions and Fourier samples

Algebraic conventions for the formalization of
A. Gupte, *A Quasipolynomial Quantum Algorithm for the Vector Dihedral Coset Problem with
Smooth Modulus*, arXiv:2611.18857v1 (2026), Sections 3.2, 3.3 and 4.

* `binom x d`: the binomial polynomial `\binom{x}{d}` evaluated at `x ∈ ℤ_p`, i.e. the residue
  of `\binom{x.val}{d}` modulo `p` (Section 3.2).
* `binomCoeff g d`: the finite-difference coefficient
  `∑_{x=0}^{d} (-1)^{d-x} \binom{d}{x} g(x)` of Lemma 3.5.
* `Vanishing p L`: label functions `f : 𝔽_p → L` with `f 0 = 0` (Notation 4.1, Lemma 4.3).
* `combine f u z`: the label `g(t) = ∑_i (f_i(z_i + t u_i) - f_i(z_i))` produced by the state
  combination procedure (Lemma 4.5, equation (5)).
* `fourierAmp f s x`: the amplitude `χ_s(f(x)) / √p` of the `p`-ary Fourier sample
  `|φ^{f,s}_H⟩` (Notation 4.1), with `χ_s(a) = a(s)` for a character `a ∈ Ĥ`.
* `annihilator A`: `A^⊥ = {h ∈ H : a(h) = 1 for all a ∈ A}` for `A ≤ Ĥ` (Definition 3.10,
  read through the canonical isomorphism `H ≅ \hat{\hat H}`).
-/

namespace SmoothVDCP

open scoped BigOperators

/-- The binomial polynomial `\binom{x}{d}` evaluated at `x ∈ ℤ_p`: the residue modulo `p` of the
natural-number binomial coefficient `\binom{x.val}{d}`, where `x.val ∈ {0, …, p-1}` is the
canonical representative. -/
def binom {p : ℕ} (x : ZMod p) (d : ℕ) : ZMod p :=
  (Nat.choose x.val d : ZMod p)

/-- The finite-difference coefficient of Lemma 3.5:
`binomCoeff g d = ∑_{x=0}^{d} (-1)^{d-x} \binom{d}{x} g(x)`, for `g : ℤ_p → M` valued in a
`ℤ_p`-module `M` (the natural number `x` is read in `ℤ_p`). -/
def binomCoeff {p : ℕ} {M : Type*} [AddCommGroup M] [Module (ZMod p) M]
    (g : ZMod p → M) (d : ℕ) : M :=
  ∑ x ∈ Finset.range (d + 1), ((-1 : ZMod p) ^ (d - x) * (Nat.choose d x : ZMod p)) • g (x : ZMod p)

/-- Label functions `f : 𝔽_p → L` that vanish at `0`. -/
abbrev Vanishing (p : ℕ) (L : Type*) [Zero L] : Type _ :=
  {f : ZMod p → L // f 0 = 0}

instance Vanishing.instNonempty (p : ℕ) (L : Type*) [Zero L] : Nonempty (Vanishing p L) :=
  ⟨⟨0, rfl⟩⟩

/-- The label of the combined sample in Lemma 4.5, equation (5):
`g(t) = ∑_{i} (f_i(z_i + t u_i) - f_i(z_i))`; it vanishes at `t = 0`. -/
def combine {p ℓ : ℕ} {L : Type*} [AddCommGroup L]
    (f : Fin ℓ → ZMod p → L) (u z : Fin ℓ → ZMod p) : Vanishing p L :=
  ⟨fun t => ∑ i, (f i (z i + t * u i) - f i (z i)), by simp⟩

/-- The amplitude of the basis vector `|x⟩` in the `p`-ary Fourier sample
`|φ^{f,s}_H⟩ = p^{-1/2} ∑_{x ∈ 𝔽_p} χ_s(f(x)) |x⟩` (Notation 4.1), where the label `f` takes
values in the dual group `Ĥ` (complex characters of `H`) and `χ_s(a) = a(s)`. -/
noncomputable def fourierAmp {p : ℕ} {H : Type*} [AddCommGroup H]
    (f : ZMod p → AddChar H ℂ) (s : H) (x : ZMod p) : ℂ :=
  (1 / Real.sqrt p : ℂ) * f x s

/-- The annihilator `A^⊥ = {h ∈ H : a(h) = 1 for every a ∈ A}` of a subgroup `A ≤ Ĥ` of the
character group (Definition 3.10, transported along `H ≅ \hat{\hat H}`). -/
def annihilator {H : Type*} [AddCommGroup H] (A : AddSubgroup (AddChar H ℂ)) : AddSubgroup H where
  carrier := {h | ∀ a ∈ A, a h = 1}
  add_mem' := by
    intro x y hx hy a ha
    simp [AddChar.map_add_eq_mul, hx a ha, hy a ha]
  zero_mem' := by
    intro a _
    simp
  neg_mem' := by
    intro x hx a ha
    simp [AddChar.map_neg_eq_inv, hx a ha]

end SmoothVDCP



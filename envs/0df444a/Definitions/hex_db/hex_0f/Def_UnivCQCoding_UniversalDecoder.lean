-- Prove2me | Definitions.hex_db.hex_0f.Def_UnivCQCoding_UniversalDecoder
-- name    : UnivCQCoding_UniversalDecoder
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:17:04.973794+00:00
-- url     : https://prove2.me/theorems/db0f4add-f31a-5566-ad6d-c4948fe3131a
-- title:
--   Good sets and codebooks (Definitions S.10, S.11), the quotient operator and decoder, and $T_Y$, $\bar T_Y$, $\hat T_Y$, $p_{n,P}$
-- statement:
--   * $V$-shells (A17): for $x^n\in T^n_P$ and a conditional type $V$ compatible with $P$, $T_V(x^n)=\{y^n:|\{i:(x_i,y_i)=(a,b)\}|=nP(a)V(b|a)\ \forall a,b\}$ (here $\mathcal Y=\mathcal X$).
--   * **Definition S.10.** For an $n$-type $P$, a positive number $R<H(P)$ and $\delta>0$, a set $L\subseteq T^n_P$ is a $(P,R,\delta)$-good set for $x^n$ if $|L|=e^{nR-\delta}$ and $|T_V(x^n)\cap L|\le|T_V|e^{-n(H(P)-R)}$ for every conditional $n$-type $V$.
--   * **Definition S.11.** $\mathcal M\subseteq T^n_P$ is a $(P,R,\delta)$-good codebook if $\mathcal M\setminus\{x^n\}$ is a $(P,R,\delta)$-good set for $x^n$ for every $x^n\in\mathcal M$.
--   * Quotient operator (C5): for $A\ge0$, $B>0$, $\frac AB=\int_0^\infty(B+\lambda I)^{-1}A(B+\lambda I)^{-1}d\lambda$; quotient decoder (C6): $\Lambda_m=S_{x^n(m)}\big/\sum_{m'}S_{x^n(m')}$.
--   * (C40): $T_Y(x^n)=\bigotimes_iY_{x_i}$, $\bar T_Y=|T^n_P|^{-1}\sum_{x^n\in T^n_P}T_Y(x^n)$, $\hat T_Y(x^n)=T_Y(x^n)/\|\bar T_Y\|$; $p_{n,P}=P^{\otimes n}(T^n_P)$.
--
--   **Formalization Note** A conditional type is determined on the support of $P$ by the joint counts $N(a,b)=nP(a)V(b|a)\in\mathbb Z_{\ge0}$, so the $V$-shells of $x^n$ are exactly the nonempty sets $\{y^n:\forall a,b,\ |\{i:x_i=a,y_i=b\}|=N(a,b)\}$; the condition is required for every count matrix $N$, which adds only empty shells, where it holds trivially. $|T_V|$ is $|T_V(x^n)|$. The size condition is kept as printed (a cardinality equal to the real number $e^{nR-\delta}$; for a given set this fixes $\delta$). The quotient is the entrywise Bochner integral over $\lambda\in(0,\infty)$; for $B>0$ the integrand is integrable. $\|\cdot\|$ is the operator norm.
-- source:
--   Watanabe, Hayashi, Matsuura, Cheng, Universality Sacrifices Reliability in Classical-Quantum Channel Coding, arXiv:2610.01941v1, Definitions S.10 and S.11, p. 18; (A16)-(A17), p. 11; (C5)-(C6), p. 19; (C40), p. 24

import Mathlib
import Definitions.hex_fc.hex_6a.Def_UnivCQCoding_Basic
import Definitions.hex_55.hex_d1.Def_UnivCQCoding_Divergences

open Matrix
open scoped ComplexOrder

namespace UnivCQCoding

/-!
# Good sets and codebooks, the quotient decoder, and the operators `T_Y`, `T̄_Y`, `T̂_Y`

arXiv:2610.01941v1, Appendix A.2, p. 11 ((A16)-(A17), conditional types and `V`-shells);
Appendix C: Definitions S.10 and S.11 (p. 18), the quotient operator and decoder (C5)-(C6)
(p. 19), and (C40) with `p_{n,P}` (p. 24).

* `V`-shells (A17). For `xⁿ ∈ T^n_P` and a conditional type `V` compatible with `P`, the `V`-shell
  `T_V(xⁿ)` is the set of `yⁿ` with `|{i : (xᵢ, yᵢ) = (a, b)}| = n P(a) V(b|a)` for all `(a, b)`.
  Here `Y = X`. A conditional type is determined (on the support of `P`) by the joint counts
  `N(a,b) = n P(a) V(b|a) ∈ ℤ_{≥0}`, so the `V`-shells of `xⁿ` are exactly the nonempty sets
  `jointShell xⁿ N = {yⁿ : ∀ a b, |{i : xᵢ = a ∧ yᵢ = b}| = N(a,b)}`, `N : X → X → ℕ`; every
  other `N` gives the empty set, for which (C2) holds trivially.
* Definition S.10: for an `n`-type `P`, `0 < R < H(P)` and `δ > 0`, a set `L ⊆ T^n_P` is a
  `(P,R,δ)`-good set for `xⁿ` if `|L| = e^{nR−δ}` and `|T_V(xⁿ) ∩ L| ≤ |T_V(xⁿ)| e^{−n(H(P)−R)}`
  for every conditional `n`-type `V`. (The size condition is as printed: a cardinality equal to
  the real number `e^{nR−δ}`; since `δ` is a free parameter, every size `|L| ≥ 1` is of this
  form for one `δ`.)
* Definition S.11: `C ⊆ T^n_P` is a `(P,R,δ)`-good codebook if `C ∖ {xⁿ}` is a `(P,R,δ)`-good
  set for `xⁿ`, for every `xⁿ ∈ C`.
* The quotient operator (C5): for `A ≥ 0`, `B > 0`,
  `A/B := D log(B)[A] = ∫₀^∞ (B + λI)⁻¹ A (B + λI)⁻¹ dλ`, here taken entrywise (the Bochner
  integral of each matrix entry over `λ ∈ (0, ∞)`; for `B > 0` the integrand is integrable).
* The quotient decoder (C6): `Λₘ = S_{xⁿ(m)} / ∑_{m'} S_{xⁿ(m')}`.
* (C40): `T_Y(xⁿ) = ⊗ᵢ Y_{xᵢ}`, `T̄_Y = |T^n_P|⁻¹ ∑_{xⁿ ∈ T^n_P} T_Y(xⁿ)`,
  `T̂_Y(xⁿ) = T_Y(xⁿ)/‖T̄_Y‖` (operator norm); `p_{n,P} = P^{⊗n}(T^n_P)`.
-/

/-- The joint-type shell `{yⁿ : ∀ a b, |{i : xᵢ = a ∧ yᵢ = b}| = N(a,b)}` of `xⁿ`; for the
counts `N(a,b) = n P(a) V(b|a)` of a conditional type `V` this is the `V`-shell `T_V(xⁿ)` (A17). -/
noncomputable def jointShell {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ} (x : Fin n → X)
    (N : X → X → ℕ) : Finset (Fin n → X) :=
  Finset.univ.filter fun y => ∀ a b, (Finset.univ.filter fun i => x i = a ∧ y i = b).card = N a b

/-- Definition S.10: `L ⊆ T^n_P` is a `(P,R,δ)`-good set for `xⁿ`: `|L| = e^{nR−δ}` and
`|T_V(xⁿ) ∩ L| ≤ |T_V(xⁿ)| e^{−n(H(P)−R)}` for every conditional `n`-type `V`. -/
def IsGoodSet {X : Type*} [Fintype X] [DecidableEq X] (n : ℕ) (P : X → ℝ) (R δ : ℝ)
    (x : Fin n → X) (L : Finset (Fin n → X)) : Prop :=
  L ⊆ typeClass n P ∧
    ((L.card : ℕ) : ℝ) = Real.exp (n * R - δ) ∧
    ∀ N : X → X → ℕ, (((jointShell x N ∩ L).card : ℕ) : ℝ) ≤
      ((jointShell x N).card : ℝ) * Real.exp (-(n * (shannon P - R)))

/-- Definition S.11: `C ⊆ T^n_P` is a `(P,R,δ)`-good codebook: for every `xⁿ ∈ C`, `C ∖ {xⁿ}` is
a `(P,R,δ)`-good set for `xⁿ`. -/
def IsGoodCodebook {X : Type*} [Fintype X] [DecidableEq X] (n : ℕ) (P : X → ℝ) (R δ : ℝ)
    (C : Finset (Fin n → X)) : Prop :=
  C ⊆ typeClass n P ∧ ∀ x ∈ C, IsGoodSet n P R δ x (C.erase x)

/-- The quotient operator (C5), `A/B = ∫₀^∞ (B + λI)⁻¹ A (B + λI)⁻¹ dλ`, entrywise. -/
noncomputable def quotientOp {H : Type*} [Fintype H] [DecidableEq H] (A B : Matrix H H ℂ) :
    Matrix H H ℂ :=
  Matrix.of fun i j =>
    ∫ t in Set.Ioi (0 : ℝ), ((B + (t : ℂ) • (1 : Matrix H H ℂ))⁻¹ * A *
      (B + (t : ℂ) • (1 : Matrix H H ℂ))⁻¹) i j

/-- The quotient decoder (C6): `Λₘ = S_{xⁿ(m)} / ∑_{m'} S_{xⁿ(m')}` for a family `S` of operators
indexed by strings and a list of codewords. -/
noncomputable def quotientDecoder {X H : Type*} [Fintype H] [DecidableEq H] {n M : ℕ}
    (S : (Fin n → X) → Matrix (Fin n → H) (Fin n → H) ℂ) (word : Fin M → Fin n → X) :
    Fin M → Matrix (Fin n → H) (Fin n → H) ℂ :=
  fun m => quotientOp (S (word m)) (∑ m', S (word m'))

/-- `T_Y(xⁿ) = Y_{x₁} ⊗ ⋯ ⊗ Y_{xₙ}` (C40). -/
def opT {X H : Type*} {n : ℕ} (Y : X → Matrix H H ℂ) (x : Fin n → X) :
    Matrix (Fin n → H) (Fin n → H) ℂ :=
  prodOp (fun i => Y (x i))

/-- `T̄_Y = |T^n_P|⁻¹ ∑_{xⁿ ∈ T^n_P} T_Y(xⁿ)` (C40). -/
noncomputable def opTbar {X H : Type*} [Fintype X] [DecidableEq X] (n : ℕ) (P : X → ℝ)
    (Y : X → Matrix H H ℂ) : Matrix (Fin n → H) (Fin n → H) ℂ :=
  ((1 / ((typeClass n P).card : ℝ) : ℝ) : ℂ) • ∑ x ∈ typeClass n P, opT Y x

/-- `T̂_Y(xⁿ) = T_Y(xⁿ) / ‖T̄_Y‖` (C40), operator norm. -/
noncomputable def opThat {X H : Type*} [Fintype X] [DecidableEq X] [Fintype H] [DecidableEq H]
    (n : ℕ) (P : X → ℝ) (Y : X → Matrix H H ℂ) (x : Fin n → X) :
    Matrix (Fin n → H) (Fin n → H) ℂ :=
  ((1 / opNorm (opTbar n P Y) : ℝ) : ℂ) • opT Y x

/-- `p_{n,P} = P^{⊗n}(T^n_P) = ∑_{xⁿ ∈ T^n_P} ∏ᵢ P(xᵢ)` (Proposition S.16). -/
noncomputable def typeProb {X : Type*} [Fintype X] [DecidableEq X] (n : ℕ) (P : X → ℝ) : ℝ :=
  ∑ x ∈ typeClass n P, ∏ i, P (x i)

end UnivCQCoding



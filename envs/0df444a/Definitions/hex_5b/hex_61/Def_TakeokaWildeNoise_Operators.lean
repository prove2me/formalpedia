-- Prove2me | Definitions.hex_5b.hex_61.Def_TakeokaWildeNoise_Operators
-- name    : TakeokaWildeNoise_Operators
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:21:33.687722+00:00
-- url     : https://prove2.me/theorems/5b61a237-6503-52be-a790-45835fbc7390
-- title:
--   Operator toolkit on $\ell^2(I)$: products, traces, partial actions, tensor powers, classical states, spectral calculus
-- statement:
--   Operators on a Hilbert space with orthonormal basis indexed by $I$ (any type) are coefficient arrays $X_{ij}=\langle i|X|j\rangle$; there is no dimension cutoff.
--
--   1. $\mathrm{matMul}(A,B)_{ik}=\sum_jA_{ij}B_{jk}$, $\mathrm{traceMul}(A,B)=\operatorname{Tr}[AB]=\sum_i\sum_jA_{ij}B_{ji}$, $(Xv)_k=\sum_lX_{kl}v_l$.
--   2. $\mathrm{applySecond}\,N\,X=(\mathrm{id}_R\otimes N)(X)$: the map $N$ acts on every block $(X_{(r,a),(s,a')})_{a,a'}$.
--   3. $\mathrm{matConj}\,U\,X=UXU^\dagger$, $(UXU^\dagger)_{pq}=\sum_r\sum_sU_{pr}X_{rs}\overline{U_{qs}}$.
--   4. $\theta^{\otimes M}$ on $\ell^2(\mathrm{Fin}\,M\to E)$: $\langle a|\theta^{\otimes M}|b\rangle=\prod_k\theta_{a_kb_k}$.
--   5. $\mathrm{diagState}\,p=\sum_xp(x)|x\rangle\langle x|$, the classical state of a law $p$.
--   6. A complete eigenbasis of $X$: a Hilbert basis $(b_i)$ of $\ell^2(I)$ with $Xb_i=\lambda_ib_i$. Then $f(X)=\sum_if(\lambda_i)|b_i\rangle\langle b_i|$ (for a chosen eigenbasis; $0$ if none) and $\operatorname{Tr}f(X)=\sum_if(\lambda_i)\in[0,\infty]$ for $f\ge0$ (infimum over eigenbases, all equal; $+\infty$ if none). Positive trace-class operators always have such a basis (spectral theorem for compact self-adjoint operators, kernel included).
-- source:
--   M. Takeoka, M. M. Wilde, Optimal estimation and discrimination of excess noise in thermal and amplifier channels, arXiv:1611.09165v1, pp. 1-4 (operators entering Eqs. (1), (2), (8)-(21))

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_17.hex_43.Def_QAlgorithms_Papers_Independent_Frontier18_P01

/-!
# Operator toolkit on `ℓ²(I)`: products, traces, partial actions, tensor powers, spectral calculus

Takeoka and Wilde, *Optimal estimation and discrimination of excess noise in thermal and
amplifier channels*, arXiv:1611.09165v1, pp. 1-4 (the operators entering Eqs. (1), (2), (8)-(21)).

A Hilbert space with an orthonormal basis indexed by `I` is `ℓ²(I)` (`Hilbert I`), and an operator
is its coefficient array `X : Matrix I I ℂ`, `X i j = ⟨i|X|j⟩` (the index type may be infinite, of
any cardinality; no finite-dimensional cutoff). States (`State I`), trace class, channels
(`Channel I J`), `productCoeff` (`X ⊗ Y` on `ℓ²(I × J)`), partial traces and conjugation by a
bounded map are the published `Dependency50.P33` / `Frontier18.P01` objects.

* `matMul A B`: the product `(AB)ᵢⱼ = ∑ₖ Aᵢₖ Bₖⱼ`.
* `traceMul A B = Tr[AB] = ∑ᵢ ∑ⱼ Aᵢⱼ Bⱼᵢ`.
* `matApply X v`: the vector `Xv`, `(Xv)ₖ = ∑ₗ Xₖₗ vₗ`.
* `applySecond N X = (id ⊗ N)(X)`: a map `N` on the second tensor factor, applied blockwise.
* `matConj U X = U X U†` for a coefficient array `U` of a bounded map `ℓ²(I) → ℓ²(J)`.
* `tensorPowMat θ M = θ^{⊗M}` on `ℓ²(Fin M → E)`.
* `diagState p = ∑ₓ p(x)|x⟩⟨x|`, the classical (diagonal) state of a law `p` on `ℓ²(X)`.
* `IsEigenbasis X b lam`: the Hilbert basis `b` of `ℓ²(I)` consists of eigenvectors of `X`,
  `X bᵢ = lamᵢ bᵢ` (a complete spectral decomposition; it exists for every positive
  trace-class `X`, i.e. every compact self-adjoint operator, kernel included).
* `matFun f X = f(X) = ∑ᵢ f(lamᵢ)|bᵢ⟩⟨bᵢ|` for the chosen eigenbasis (`0` if `X` has none; on
  operators with an eigenbasis the value does not depend on the choice).
* `traceFun f X = Tr f(X) = ∑ᵢ f(lamᵢ) ∈ [0, ∞]` for `f ≥ 0` (infimum over eigenbases, all of
  which give the same value; `⊤` if there is none).
-/

noncomputable section

open scoped ENNReal ComplexConjugate
open QAlgorithms.RealRegisters (Hilbert)

namespace TakeokaWildeNoise

attribute [local instance] Classical.propDecidable

/-- Matrix product of coefficient arrays: `(AB)ᵢⱼ = ∑ₖ Aᵢₖ Bₖⱼ`. -/
def matMul {I J K : Type} (A : Matrix I J ℂ) (B : Matrix J K ℂ) : Matrix I K ℂ :=
  fun i k => ∑' j, A i j * B j k

/-- `Tr[AB] = ∑ᵢ ∑ⱼ Aᵢⱼ Bⱼᵢ` (absolutely convergent when one factor is trace class and the other
bounded). -/
def traceMul {I : Type} (A B : Matrix I I ℂ) : ℂ := ∑' i, ∑' j, A i j * B j i

/-- The vector `Xv`: `(Xv)ₖ = ∑ₗ Xₖₗ vₗ`. -/
def matApply {I : Type} (X : Matrix I I ℂ) (v : I → ℂ) : I → ℂ := fun k => ∑' l, X k l * v l

/-- `(id_R ⊗ N)(X)` for `X` on `ℓ²(R × A)`: the map `N` acts on every block
`X^{rs} = (X_{(r,a),(s,a')})_{a,a'}`. -/
def applySecond {R A B : Type} (N : Matrix A A ℂ → Matrix B B ℂ)
    (X : Matrix (R × A) (R × A) ℂ) : Matrix (R × B) (R × B) ℂ :=
  fun p q => N (fun a a' => X (p.1, a) (q.1, a')) p.2 q.2

/-- Conjugation `U X U†` by the coefficient array `U` (`U p r = ⟨p|U|r⟩`) of a bounded map
`ℓ²(I) → ℓ²(J)`: `(UXU†)_{pq} = ∑ᵣ ∑ₛ U_{pr} X_{rs} conj(U_{qs})`. -/
def matConj {I J : Type} (U : Matrix J I ℂ) (X : Matrix I I ℂ) : Matrix J J ℂ :=
  fun p q => ∑' r, ∑' s, U p r * X r s * conj (U q s)

/-- The tensor power `θ^{⊗M}` on `ℓ²(Fin M → E)`: `⟨a|θ^{⊗M}|b⟩ = ∏ₖ θ_{aₖ bₖ}`. -/
def tensorPowMat {E : Type} (θ : Matrix E E ℂ) (M : ℕ) :
    Matrix (Fin M → E) (Fin M → E) ℂ :=
  fun a b => ∏ k, θ (a k) (b k)

/-- The classical state `∑ₓ p(x)|x⟩⟨x|` of a law `p` on the outcome set `X`. -/
def diagState {X : Type} (p : X → ℝ) : Matrix X X ℂ :=
  fun x y => if x = y then (p x : ℂ) else 0

/-- `b` is a Hilbert basis of `ℓ²(I)` of eigenvectors of `X` with eigenvalues `lam`:
`X bᵢ = lamᵢ bᵢ` for every `i`. -/
def IsEigenbasis {I : Type} (X : Matrix I I ℂ) (b : HilbertBasis I ℂ (Hilbert I))
    (lam : I → ℝ) : Prop :=
  ∀ i, matApply X (fun k => b i k) = fun k => (lam i : ℂ) * b i k

/-- The operator `∑ᵢ cᵢ |bᵢ⟩⟨bᵢ|` in coefficients: `∑ᵢ cᵢ (bᵢ)ₖ conj((bᵢ)ₗ)`. -/
def specMat {I : Type} (b : HilbertBasis I ℂ (Hilbert I)) (c : I → ℂ) : Matrix I I ℂ :=
  fun k l => ∑' i, c i * b i k * conj (b i l)

/-- Functional calculus `f(X) = ∑ᵢ f(lamᵢ)|bᵢ⟩⟨bᵢ|` for a chosen complete eigenbasis of `X`
(`0` when `X` has none; never used on such `X`). -/
def matFun {I : Type} (f : ℝ → ℝ) (X : Matrix I I ℂ) : Matrix I I ℂ :=
  if h : ∃ p : HilbertBasis I ℂ (Hilbert I) × (I → ℝ), IsEigenbasis X p.1 p.2 then
    specMat (Classical.choose h).1 (fun i => (f ((Classical.choose h).2 i) : ℂ))
  else 0

/-- `Tr f(X) = ∑ᵢ f(lamᵢ) ∈ [0, ∞]` for a nonnegative function `f` (negative values are read as
`0`), over any complete eigenbasis of `X` (all give the same value; `⊤` if `X` has none). -/
def traceFun {I : Type} (f : ℝ → ℝ) (X : Matrix I I ℂ) : ℝ≥0∞ :=
  ⨅ (b : HilbertBasis I ℂ (Hilbert I)) (lam : I → ℝ) (_ : IsEigenbasis X b lam),
    ∑' i, ENNReal.ofReal (f (lam i))

end TakeokaWildeNoise



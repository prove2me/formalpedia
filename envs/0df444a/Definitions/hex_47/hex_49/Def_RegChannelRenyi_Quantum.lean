-- Prove2me | Definitions.hex_47.hex_49.Def_RegChannelRenyi_Quantum
-- name    : RegChannelRenyi_Quantum
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:38:42.639306+00:00
-- url     : https://prove2.me/theorems/4749e37b-f587-5b97-9429-bee1e8605e75
-- title:
--   Finite-dimensional systems, density matrices, CP/CPTP/CPTN maps, E_R, adjoints, tensor powers, the Choi matrix, partial trace and functional calculus
-- statement:
--   All Hilbert spaces are finite-dimensional: a system with orthonormal basis indexed by a finite set $a$ is $\mathbb C^a$, operators are complex $a\times a$ matrices, the composite system $RA$ is indexed by $r\times a$, and a finite reference system of unrestricted dimension is $\mathbb C^{k+1}$, $k\in\mathbb N$.
--
--   - $S(H)$: density matrices (positive semidefinite, trace one); a pure state is $|\psi\rangle\langle\psi|$ for a unit vector $\psi$.
--   - $\mathrm{CPTP}(A,B)$: completely positive and trace preserving linear maps; $\mathrm{CPTN}(A,B)$: completely positive maps with $\operatorname{tr}E(X)\le\operatorname{tr}X$ for $X\ge0$.
--   - $E_R:=\mathcal I_R\otimes E$; the adjoint $E^*$ with respect to the Hilbert–Schmidt inner product, $\operatorname{tr}[E(X)^\dagger Y]=\operatorname{tr}[X^\dagger E^*(Y)]$.
--   - $\rho^{\otimes n}$ and $E^{\otimes n}$ (tensor powers, on the index type $\mathrm{Fin}\,n\to a$); the unnormalized Choi matrix $J_E=E_R(\Phi_{AR})$, $\Phi_{AR}=\sum_{a,r}|a\rangle\langle r|\otimes|a\rangle\langle r|$; the partial trace $\operatorname{tr}_R$.
--   - Functions of Hermitian matrices by the functional calculus: $X^p$, $\log X$, $\sqrt X$ are taken on the support (with $\log 0:=0$, $0^p:=0$ for $p\ne0$); $1_S(Y)$ is the spectral projection of $Y$ onto the eigenvalues in $S$; $e^{itY}=\cos(tY)+i\sin(tY)$ and $A^{it}=e^{it\log A}$.
--   - $\rho\ll\sigma$ means $\operatorname{supp}\rho\subseteq\operatorname{supp}\sigma$ (equivalently $\ker\sigma\subseteq\ker\rho$); $\lambda_{\max}(X)=\sup_{\|v\|=1}\langle v,Xv\rangle$; $\|X\|_1=\operatorname{tr}\sqrt{X^\dagger X}$.
-- source:
--   Schmitt and Sutter, arXiv:2609.29885v1, Section 2 "Notation", p. 2; footnote 3, p. 3

import Mathlib
import Definitions.hex_65.hex_3c.Def_QuantumInfo_Channels_Unbundled

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap

noncomputable section

/-!
Finite-dimensional quantum systems, states and maps (Schmitt–Sutter, *The regularized channel
Rényi divergence is continuous*, arXiv:2609.29885v1, Section 2 "Notation", p. 2, and footnote 3,
p. 3).

A system is a finite index type `a` (the Hilbert space `ℂ^a`, all Hilbert spaces are
finite-dimensional); operators are complex matrices `Matrix a a ℂ`; the composite system `RA` is
the index type `r × a`. Linear maps `L(A) → L(B)` are the published `MatrixMap a b ℂ`, with the
published predicates `MatrixMap.IsCompletelyPositive` (CP) and `MatrixMap.IsTracePreserving`;
`MatrixMap.kron` (`⊗ₖₘ`) is the tensor product of maps.  A finite reference system `R` of
unrestricted dimension is `Fin (k + 1)` for `k : ℕ`.

Functions of Hermitian matrices are taken with the continuous functional calculus `cfc` over `ℝ`.
With Mathlib's conventions `Real.log 0 = 0` and `0 ^ r = 0` for `r ≠ 0`, `mlog X` and `mpow X r`
(`r ≠ 0`) are the paper's "powers (and logarithms) taken on the support" (p. 2).
-/

namespace RegChannelRenyi

variable {a b d r : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r]

/-- `S(H)`: a density matrix is positive semidefinite with trace one. -/
def IsDensity (ρ : Matrix d d ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- A unit vector `|ψ⟩ ∈ ℂ^d`. -/
def IsUnitVec (ψ : d → ℂ) : Prop :=
  star ψ ⬝ᵥ ψ = 1

/-- The pure state `|ψ⟩⟨ψ|`. -/
def pureState (ψ : d → ℂ) : Matrix d d ℂ :=
  vecMulVec ψ (star ψ)

/-- `CPTP(A,B)`: completely positive and trace preserving. -/
def IsCPTP (E : MatrixMap a b ℂ) : Prop :=
  E.IsCompletelyPositive ∧ E.IsTracePreserving

/-- `CPTN(A,B)`: completely positive and trace non-increasing (on positive semidefinite inputs). -/
def IsCPTN (E : MatrixMap a b ℂ) : Prop :=
  E.IsCompletelyPositive ∧ ∀ X : Matrix a a ℂ, X.PosSemidef → (E X).trace.re ≤ X.trace.re

/-- `E_R := I_R ⊗ E`, the map acting as the identity on a reference system `r`. -/
def idTensor (r : Type) [Fintype r] [DecidableEq r] (E : MatrixMap a b ℂ) :
    MatrixMap (r × a) (r × b) ℂ :=
  MatrixMap.kron (MatrixMap.id r ℂ) E

/-- The adjoint `E*` of a linear map with respect to the Hilbert–Schmidt inner product
`⟨X, Y⟩ = tr[X† Y]`: `(E* Y)_{ij} = ⟨E(|i⟩⟨j|), Y⟩`, so that `tr[E(X)† Y] = tr[X† E*(Y)]`. -/
def adjointMap (E : MatrixMap a b ℂ) (Y : Matrix b b ℂ) : Matrix a a ℂ :=
  Matrix.of fun i j => ∑ k, ∑ l, star (E (Matrix.single i j 1) k l) * Y k l

/-- The `n`-fold tensor power `ρ^{⊗n}` of a matrix, on the index type `Fin n → d`
(`(ρ^{⊗n})_{x,y} = ∏_i ρ_{x_i, y_i}`). -/
def kronPow (ρ : Matrix d d ℂ) (n : ℕ) : Matrix (Fin n → d) (Fin n → d) ℂ :=
  Matrix.of fun x y => ∏ i, ρ (x i) (y i)

/-- The `n`-fold tensor power `E^{⊗n} : L(A^{⊗n}) → L(B^{⊗n})` of a linear map, given by its
(unnormalized) Choi matrix `J_{E^{⊗n}} = J_E^{⊗n}`; on product operators
`E^{⊗n}(X_1 ⊗ ⋯ ⊗ X_n) = E(X_1) ⊗ ⋯ ⊗ E(X_n)`. -/
def tensorPow (E : MatrixMap a b ℂ) (n : ℕ) : MatrixMap (Fin n → a) (Fin n → b) ℂ :=
  MatrixMap.of_choi_matrix (Matrix.of fun (p q : (Fin n → b) × (Fin n → a)) =>
    ∏ i, E (Matrix.single (p.2 i) (q.2 i) 1) (p.1 i) (q.1 i))

/-- The (unnormalized) Choi matrix `J_E = E_R(Φ_{AR})`, `Φ_{AR} = Σ_{a,r} |a⟩⟨r| ⊗ |a⟩⟨r|`
(footnote 3, p. 3); the published `MatrixMap.choi_matrix`, indexed by `b × a`. -/
def choi (E : MatrixMap a b ℂ) : Matrix (b × a) (b × a) ℂ :=
  E.choi_matrix

/-- Partial trace over the left factor, `tr_R : L(R ⊗ S) → L(S)`. -/
def ptraceLeft (r s : Type) [Fintype r] [DecidableEq r] [Fintype s] [DecidableEq s] :
    MatrixMap (r × s) s ℂ :=
  MatrixMap.of_choi_matrix (Matrix.of fun (p q : s × (r × s)) =>
    if q.2.1 = p.2.1 ∧ p.1 = p.2.2 ∧ q.1 = q.2.2 then (1 : ℂ) else 0)

/-- Real power `X^r` of a Hermitian matrix (on the support when `r ≠ 0`). -/
def mpow (X : Matrix d d ℂ) (p : ℝ) : Matrix d d ℂ :=
  cfc (fun x : ℝ => x ^ p) X

/-- Matrix logarithm `log X` of a Hermitian matrix (on the support). -/
def mlog (X : Matrix d d ℂ) : Matrix d d ℂ :=
  cfc Real.log X

/-- Matrix square root `√X`. -/
def msqrt (X : Matrix d d ℂ) : Matrix d d ℂ :=
  cfc Real.sqrt X

/-- Spectral projection `1_S(Y)` of a Hermitian matrix onto the eigenvalues in `S ⊆ ℝ`
(`1_{[a,b]}(Y)` on p. 2 is `specProj (Set.Icc a b) Y`). -/
def specProj (S : Set ℝ) (Y : Matrix d d ℂ) : Matrix d d ℂ :=
  cfc (S.indicator fun _ => (1 : ℝ)) Y

/-- The unitary `e^{itY} = cos(tY) + i sin(tY)` for Hermitian `Y`; `A^{it} := e^{it log A}`. -/
def expIt (t : ℝ) (Y : Matrix d d ℂ) : Matrix d d ℂ :=
  cfc (fun x : ℝ => Real.cos (t * x)) Y + Complex.I • cfc (fun x : ℝ => Real.sin (t * x)) Y

/-- Support inclusion `ρ ≪ σ`, i.e. `supp ρ ⊆ supp σ`, i.e. `ker σ ⊆ ker ρ` (Hermitian `ρ, σ`). -/
def SuppLE (ρ σ : Matrix d d ℂ) : Prop :=
  ∀ v : d → ℂ, σ *ᵥ v = 0 → ρ *ᵥ v = 0

/-- Largest eigenvalue `λ_max(X) = sup_{‖v‖=1} ⟨v, X v⟩` of a Hermitian matrix, in `EReal`. -/
def lamMax (X : Matrix d d ℂ) : EReal :=
  ⨆ (v : d → ℂ) (_ : IsUnitVec v), (((star v ⬝ᵥ X *ᵥ v).re : ℝ) : EReal)

/-- Trace norm `‖X‖₁ = tr √(X† X)`. -/
def traceNorm (X : Matrix d d ℂ) : ℝ :=
  (msqrt (Xᴴ * X)).trace.re

end RegChannelRenyi



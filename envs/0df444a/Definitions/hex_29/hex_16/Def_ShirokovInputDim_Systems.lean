-- Prove2me | Definitions.hex_29.hex_16.Def_ShirokovInputDim_Systems
-- name    : ShirokovInputDim_Systems
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:30:32.980582+00:00
-- url     : https://prove2.me/theorems/2916c627-e833-5921-8c82-b7509d2bfdbd
-- title:
--   Supports, marginals, ranks, qc-extensions and channel tensor powers $\Phi^{\otimes n}$
-- statement:
--   Separable systems are $\ell^2(I)$ for countable label types $I$, operators are coefficient arrays, and $\ell^2(I)\otimes\ell^2(J)=\ell^2(I\times J)$.
--
--   1. **Support.** A positive operator $X$ is supported by a closed subspace $K$ ($\operatorname{supp}X\subseteq K$) if every vector orthogonal to $K$ lies in $\ker X$.
--   2. **Marginals.** $\hat\rho_{AE}=\operatorname{Tr}_{BC}\hat\rho$ for an operator on $(A\times(B\times C))\times E$; the one-site marginal $\rho_{A_k}$ of an operator on $(\mathrm{Fin}\,n\to A)\times R$ traces out the other sites and $R$.
--   3. **Rank.** $X$ has rank exactly $r$ if it is a sum of $r$ rank-one operators and of no fewer.
--   4. **Orthogonal supports.** $XY=0$; for positive operators this says that the supports are orthogonal (the parts $[\hat\sigma-\hat\rho]_\pm$ of the Jordan decomposition).
--   5. **qc-states with respect to $(AE)(BC)$.** $\sum_i p_i\hat\rho_i^{AE}\otimes|b_i\rangle\langle b_i|_{BC}$, where $\{b_i\}$ is orthonormal on the labels carrying weight.
--   6. **Tensor powers.** $\Phi^{\otimes n}$ acts on all operators on $H_A^{\otimes n}$, entangled ones included: $\Phi^{\otimes(n+1)}=\Phi\otimes\Phi^{\otimes n}$ through $A\times(\mathrm{Fin}\,n\to A)\cong(\mathrm{Fin}(n+1)\to A)$.
-- source:
--   M. E. Shirokov, Continuity bounds for information characteristics of quantum channels depending on input dimension, arXiv:1604.00568v1, Section 1, pp. 2-5; Section 2, p. 6; Section 4, pp. 9-12

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_17.hex_43.Def_QAlgorithms_Papers_Independent_Frontier18_P01
import Definitions.hex_fb.hex_f2.Def_QAlgorithms_Papers_Independent_Frontier18_P08
import Definitions.hex_19.hex_fb.Def_QAlgorithms_Papers_Independent_Renew46_P08

/-!
# Systems, supports, marginals, ranks, qc-extensions and channel tensor powers

Shirokov, *Continuity bounds for information characteristics of quantum channels depending on
input dimension*, arXiv:1604.00568v1, Section 1 (pp. 2-5), Section 2 (p. 6), Section 4 (pp. 9-12).

A separable Hilbert space (finite- or infinite-dimensional) is `ℓ²(I)` for a countable basis-label
type `I` (`QAlgorithms.RealRegisters.Hilbert I`); operators are coefficient arrays
`Matrix I I ℂ`, states are the published normalized positive trace-class arrays
(`Dependency50.P33.State`), and the completed tensor product `H_I ⊗ H_J` is `ℓ²(I × J)`.
Channels are the published CPTP maps on trace class (`Frontier18.P01.Channel`).

* `SupportedIn X K`: the positive operator `X` is supported by the closed subspace `K`
  (`supp X ⊆ K`), written as `K^⊥ ⊆ ker X`.
* `marginalAE X`: the `AE`-marginal of an operator on `(A × M) × E` (trace over the middle
  register `M`, used with `M = B × C` in Proposition 1).
* `siteMarginal k X`: the one-site marginal `ρ_{A_k}` of an operator on `(Fin n → A) × R`
  (trace over all other sites and over `R`), Proposition 4.
* `HasRank X r`: `X` has rank exactly `r` (published `RankAtMost`, minimal).
* `OrthogonalSupports X Y`: `XY = 0`; for positive operators, orthogonal supports
  (the Jordan decomposition `[·]₊`, `[·]₋` of Proposition 1).
* `QCFamily e f b` and `qcExtension e b`: qc-states with respect to the decomposition
  `(AE)(BC)`, `Σᵢ pᵢ ρ̂ᵢ^{AE} ⊗ |i⟩⟨i|_{BC}` with one orthonormal family `{|i⟩}` of `H_{BC}`
  (Proposition 1).
* `tensorPow Φ n`: the map `Φ^{⊗n}` on `Fin n → A`, acting on all (entangled) inputs, built
  from the published two-factor action `channelTensorAction` by `A × (Fin n → A) ≃ (Fin (n+1) → A)` (`Fin.consEquiv`).
-/

noncomputable section

open scoped ENNReal

namespace ShirokovInputDim

open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Frontier18.P01
  (operatorKernel RankAtMost CountableStateEnsemble channelTensorAction)

attribute [local instance] Classical.propDecidable

/-- `supp X ⊆ K` for a positive operator `X` and a closed subspace `K` of `ℓ²(I)`: every vector
orthogonal to `K` lies in the kernel of `X` (p. 8, "supported by some finite-dimensional subspace
`H⁰_A ⊆ H_A`"). -/
def SupportedIn {I : Type} (X : Matrix I I ℂ) (K : Submodule ℂ (Hilbert I)) : Prop :=
  ((Kᗮ : Submodule ℂ (Hilbert I)) : Set (Hilbert I)) ⊆ operatorKernel X

/-- The `AE`-marginal `Tr_M X` of an operator on `(A × M) × E` (p. 6, `ρ̂_{AE}` with `M = BC`). -/
def marginalAE {A M E : Type} (X : Matrix ((A × M) × E) ((A × M) × E) ℂ) :
    Matrix (A × E) (A × E) ℂ :=
  fun p q => ∑' m : M, X ((p.1, m), p.2) ((q.1, m), q.2)

/-- The one-site marginal `ρ_{A_k}` of an operator on `H_A^{⊗n} ⊗ H_R = ℓ²((Fin n → A) × R)`:
trace over the sites `j ≠ k` and over `R` (p. 11, Proposition 4). -/
def siteMarginal {A R : Type} {n : ℕ} (k : Fin n)
    (X : Matrix ((Fin n → A) × R) ((Fin n → A) × R) ℂ) : Matrix A A ℂ :=
  fun a a' => ∑' y : ({j : Fin n // j ≠ k} → A), ∑' r : R,
    X ((Equiv.piSplitAt k (fun _ : Fin n => A)).symm (a, y), r)
      ((Equiv.piSplitAt k (fun _ : Fin n => A)).symm (a', y), r)

/-- `X` has rank exactly `r`: it is a sum of `r` rank-one terms and of no fewer. -/
def HasRank {I : Type} (X : Matrix I I ℂ) (r : ℕ) : Prop :=
  RankAtMost X r ∧ ∀ k < r, ¬ RankAtMost X k

/-- `XY = 0` (operator product of coefficient arrays). For positive trace-class `X, Y` this says
that their supports are orthogonal, as for the positive and negative parts `[σ̂ − ρ̂]±` of the
Jordan decomposition (p. 6). -/
def OrthogonalSupports {I : Type} (X Y : Matrix I I ℂ) : Prop :=
  ∀ i j, (∑' k, X i k * Y k j) = 0

/-- The family `b : ℕ → ℓ²(M)` is orthonormal on the labels carrying weight in `e` or `f`
(zero-weight labels are padding and are unconstrained, so finite `M` is allowed). -/
def QCFamily {S M : Type} (e f : CountableStateEnsemble S) (b : ℕ → Hilbert M) : Prop :=
  (∀ n, (e.weight n ≠ 0 ∨ f.weight n ≠ 0) → ‖b n‖ = 1) ∧
  ∀ m n, m ≠ n → (e.weight m ≠ 0 ∨ f.weight m ≠ 0) → (e.weight n ≠ 0 ∨ f.weight n ≠ 0) →
    inner ℂ (b m) (b n) = 0

/-- The qc-state `Σᵢ pᵢ ρ̂ᵢ^{AE} ⊗ |bᵢ⟩⟨bᵢ|_M` on `(A × M) × E`, with `M = B × C`: qc with respect to
the decomposition `(AE)(BC)` (p. 6, Proposition 1; p. 5, (14)). -/
def qcExtension {A M E : Type} (e : CountableStateEnsemble (A × E)) (b : ℕ → Hilbert M) :
    Matrix ((A × M) × E) ((A × M) × E) ℂ :=
  fun p q => ∑' n, ((e.weight n).toReal : ℂ) * (e.state n).coefficients (p.1.1, p.2) (q.1.1, q.2) *
    (b n p.1.2 * star (b n q.1.2))

/-- The `n`-fold tensor power `Φ^{⊗n}` acting on all operators on `H_A^{⊗n} = ℓ²(Fin n → A)`,
including entangled ones: `Φ^{⊗(n+1)} = Φ ⊗ Φ^{⊗n}` through `(Fin (n+1) → A) ≃ A × (Fin n → A)`;
`Φ^{⊗0}` is the identity of the one-dimensional space. -/
def tensorPow {A B : Type} (Φ : Matrix A A ℂ → Matrix B B ℂ) :
    (n : ℕ) → Matrix (Fin n → A) (Fin n → A) ℂ → Matrix (Fin n → B) (Fin n → B) ℂ
  | 0 => fun X _ _ => X Fin.elim0 Fin.elim0
  | n + 1 => fun X =>
      (channelTensorAction Φ (tensorPow Φ n)
        (X.submatrix (Fin.consEquiv fun _ => A) (Fin.consEquiv fun _ => A))).submatrix
        (Fin.consEquiv fun _ => B).symm (Fin.consEquiv fun _ => B).symm

end ShirokovInputDim



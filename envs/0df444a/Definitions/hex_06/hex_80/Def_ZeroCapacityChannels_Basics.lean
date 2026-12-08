-- Prove2me | Definitions.hex_06.hex_80.Def_ZeroCapacityChannels_Basics
-- name    : ZeroCapacityChannels_Basics
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:38:57.446014+00:00
-- url     : https://prove2.me/theorems/068058f1-9fa6-5177-8631-926bb1cae4c6
-- title:
--   Density matrices, von Neumann entropy (bits), partial traces, mutual information, cq states, channel environments and tensor products
-- statement:
--   Finite-dimensional systems are finite index types and operators are complex matrices; a bipartite system $AB$ is indexed by $a\times b$.
--
--   - A **density matrix** is a positive semidefinite matrix of trace $1$.
--   - The **von Neumann entropy** in bits is $H(\rho)=-\operatorname{Tr}\rho\log_2\rho=-\sum_\lambda\lambda\log_2\lambda$ over the eigenvalues ($0\log 0=0$).
--   - $\rho^A=\operatorname{Tr}_B\rho^{AB}$ and $\rho^B=\operatorname{Tr}_A\rho^{AB}$ are the **partial traces**, and the **mutual information** is $I(A;B)=H(A)+H(B)-H(AB)$.
--   - The **classical–quantum state** of a family $\{p_x,\sigma_x\}_{x<k}$ is $\sum_x p_x|x\rangle\langle x|\otimes\sigma_x$ (SOM p. 1: ensembles are freely associated with this state).
--   - For a channel $\mathcal N(\rho)=\sum_k K_k\rho K_k^\dagger$ with input $A$ and output $B$, the **environment** $E$ is that of the Stinespring isometry $V=\sum_k K_k\otimes|k\rangle_E$. Its state is $\rho^E_{kl}=\operatorname{Tr}(K_k\rho K_l^\dagger)$, the complementary channel.
--   - $\mathcal N\otimes\mathcal M$ (the paper's $\mathcal N\times\mathcal M$) is the **parallel use** of two channels, with Kraus operators $K_i\otimes L_j$. $\mathcal N^{\otimes n}$ is the parallel use of $n$ copies, with input $A^n$ and output $B^n$.
--
--   **Formalization Note** Entropy is `-(cfc (x ↦ x log₂ x) ρ).trace.re`. It is only applied to Hermitian matrices (states, their marginals, and channel and environment outputs). On a non-Hermitian matrix `cfc` returns the junk value $0$. The tensor power is indexed by functions `Fin n → a`, with copy $i$ the $i$-th factor. Both product channels come with their completeness proofs. Any other Stinespring isometry gives an environment state with the same nonzero spectrum, so every entropy below is independent of the dilation.
-- source:
--   Smith, Yard, Quantum Communication With Zero-Capacity Channels, arXiv:0807.4935v2, SOM p. 1 (PDF 15), notation; p. 4 (PDF 4), parallel use N^{×n}

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel

/-!
Smith, Yard, *Quantum Communication With Zero-Capacity Channels*, arXiv:0807.4935v2,
Supporting Online Material p. 1 (PDF 15): notation. "We denote the dimension of a Hilbert space
`A` as `|A|` while abbreviating tensor products as `AB = A ⊗ B` and the restriction of a density
matrix `ρ^{AB}` to the subsystem `A` as `ρ^A`. By an ensemble of states `{p_x, ρ^A_x}`, we mean
that the density matrix `ρ^A_x` on `A` occurs with probability `p_x`. We freely associate such
ensembles with the joint state `∑_x p_x |x⟩⟨x|^X ⊗ ρ^A_x`. For a channel with input `A`, output
`B` and environment `E`, …"; main text p. 4 (PDF 4): `N^{×n}` "represents the parallel use of `n`
copies of `N`".

Finite-dimensional systems are finite index types; operators are complex matrices; a bipartite
system `AB` is the product type `a × b` (Kronecker convention, `A` the left factor). Channels are
the published `WildeQIT.QChannel` Kraus families; the environment `E` of a channel is the one of
its Kraus-built Stinespring isometry `V = ∑_k K_k ⊗ |k⟩_E`, so `ρ^E_{kl} = Tr(K_k ρ K_l†)`.
Entropies are in bits.
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace ZeroCapacityChannels

/-- A density matrix: positive semidefinite with unit trace. -/
def IsDensity {a : Type} [Fintype a] (ρ : Matrix a a ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- The von Neumann entropy in bits, `H(ρ) = −Tr(ρ log₂ ρ) = −∑ λ log₂ λ` over the eigenvalues
(`0 log 0 = 0`), computed with the continuous functional calculus. On a non-Hermitian matrix
`cfc` returns `0` (junk); it is only applied to states here. -/
noncomputable def vnEntropy {a : Type} [Fintype a] [DecidableEq a] (ρ : Matrix a a ℂ) : ℝ :=
  -(cfc (fun x : ℝ => x * Real.logb 2 x) ρ).trace.re

/-- The restriction `ρ^A` of `ρ^{AB}`: partial trace over the right factor `B`. -/
def ptraceRight {a b : Type} [Fintype b] (ρ : Matrix (a × b) (a × b) ℂ) : Matrix a a ℂ :=
  Matrix.of fun i j => ∑ k, ρ (i, k) (j, k)

/-- The restriction `ρ^B` of `ρ^{AB}`: partial trace over the left factor `A`. -/
def ptraceLeft {a b : Type} [Fintype a] (ρ : Matrix (a × b) (a × b) ℂ) : Matrix b b ℂ :=
  Matrix.of fun k l => ∑ i, ρ (i, k) (i, l)

/-- The quantum mutual information `I(A;B) = H(A) + H(B) − H(AB)` of a bipartite state. -/
noncomputable def qMutualInfo {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : Matrix (a × b) (a × b) ℂ) : ℝ :=
  vnEntropy (ptraceRight ρ) + vnEntropy (ptraceLeft ρ) - vnEntropy ρ

/-- The classical–quantum state `∑_x p_x |x⟩⟨x|^X ⊗ σ_x` of a finite family `{p_x, σ_x}`,
`x ∈ Fin k`. -/
def cqState {k : ℕ} {b : Type} (p : Fin k → ℝ) (σ : Fin k → Matrix b b ℂ) :
    Matrix (Fin k × b) (Fin k × b) ℂ :=
  Matrix.of fun xi yj => if xi.1 = yj.1 then (p xi.1 : ℂ) * σ xi.1 xi.2 yj.2 else 0

/-- The environment state of a channel: for the Kraus-built Stinespring isometry
`V = ∑_k K_k ⊗ |k⟩_E` (environment `E` indexed by the Kraus index), the reduced state on `E` of
`V ρ V†` is `ρ^E_{kl} = Tr(K_k ρ K_l†)` (the complementary channel). Any other Stinespring
isometry gives an environment state with the same nonzero spectrum. -/
def envApply {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] (N : WildeQIT.QChannel a b)
    (ρ : Matrix a a ℂ) : Matrix N.ι N.ι ℂ :=
  Matrix.of fun k l => (N.K k * ρ * (N.K l)ᴴ).trace

/-- The parallel use `N ⊗ M` of two channels (main text `N × M`, SOM `N ⊗ M`): input `AC`,
output `BD`, Kraus operators `K_i ⊗ L_j`, so its environment is `E F`. -/
noncomputable def tensorChannel {a b c d : Type} [Fintype a] [Fintype b] [Fintype c] [Fintype d]
    [DecidableEq a] [DecidableEq c] (N : WildeQIT.QChannel a b) (M : WildeQIT.QChannel c d) :
    WildeQIT.QChannel (a × c) (b × d) where
  ι := N.ι × M.ι
  K := fun ij => N.K ij.1 ⊗ₖ M.K ij.2
  complete := by
    classical
    have h : ∀ ij : N.ι × M.ι, (N.K ij.1 ⊗ₖ M.K ij.2)ᴴ * (N.K ij.1 ⊗ₖ M.K ij.2) =
        ((N.K ij.1)ᴴ * N.K ij.1) ⊗ₖ ((M.K ij.2)ᴴ * M.K ij.2) := by
      intro ij
      rw [conjTranspose_kronecker, ← mul_kronecker_mul]
    simp_rw [h]
    have hs : ∑ ij : N.ι × M.ι, ((N.K ij.1)ᴴ * N.K ij.1) ⊗ₖ ((M.K ij.2)ᴴ * M.K ij.2) =
        (∑ i, (N.K i)ᴴ * N.K i) ⊗ₖ (∑ j, (M.K j)ᴴ * M.K j) := by
      ext x y
      simp only [Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul_sum, Fintype.sum_prod_type]
    rw [hs, N.complete, M.complete, one_kronecker_one]

/-- The `n`-fold parallel use `N^{×n}` (`N^{⊗n}`): input `A^n` and output `B^n` indexed by
`Fin n → a` and `Fin n → b` (copy `i` is the `i`-th factor), Kraus operators the tensor products
`K_{f 0} ⊗ ⋯ ⊗ K_{f (n-1)}`, `f : Fin n → ι`. -/
noncomputable def tensorPow {a b : Type} [Fintype a] [Fintype b] [DecidableEq a]
    (N : WildeQIT.QChannel a b) (n : ℕ) : WildeQIT.QChannel (Fin n → a) (Fin n → b) where
  ι := Fin n → N.ι
  K := fun f => Matrix.of fun y x => ∏ i, N.K (f i) (y i) (x i)
  complete := by
    classical
    ext x x'
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      star_prod]
    have key : ∀ f : Fin n → N.ι, ∀ y : Fin n → b,
        (∏ i, star (N.K (f i) (y i) (x i))) * ∏ i, N.K (f i) (y i) (x' i) =
          ∏ i, (star (N.K (f i) (y i) (x i)) * N.K (f i) (y i) (x' i)) := by
      intro f y; rw [← Finset.prod_mul_distrib]
    simp_rw [key]
    rw [← Fintype.sum_prod_type']
    rw [← Equiv.sum_comp (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => N.ι) (fun _ => b))]
    simp only [Equiv.arrowProdEquivProdArrow_apply]
    rw [← Fintype.prod_sum (fun i (ky : N.ι × b) => star (N.K ky.1 ky.2 (x i)) * N.K ky.1 ky.2 (x' i))]
    have hc : ∀ i, ∑ ky : N.ι × b, star (N.K ky.1 ky.2 (x i)) * N.K ky.1 ky.2 (x' i) =
        (1 : Matrix a a ℂ) (x i) (x' i) := by
      intro i
      rw [← N.complete, Fintype.sum_prod_type]
      simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp_rw [hc]
    by_cases hx : x = x'
    · subst hx; simp
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
      rw [Matrix.one_apply_ne hx]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

end ZeroCapacityChannels



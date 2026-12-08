-- Prove2me | Definitions.hex_fd.hex_3f.Def_MeloNoisyFermion_Extension
-- name    : MeloNoisyFermion_Extension
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:19:46.218695+00:00
-- url     : https://prove2.me/theorems/fd3fc831-2cbc-5acc-a739-837a17e9a94c
-- title:
--   $\Lambda$, $\Lambda_{k,l}$, partial traces and transposes, Program 1 and $n$-Gaussian-symmetric extensions, Program 2, separability, and the FLO twirl of $|0,0\rangle\langle0,0|$ over $O(2m)$
-- statement:
--   Tensor products are ordinary Kronecker products of copies of $\mathbb C^{2^m}$: two copies are indexed by pairs, $n$ copies by $n$-tuples (coordinate $k$ is tensor factor $k+1$ of the paper).
--
--   * $\Lambda=\sum_{i=1}^{2m}c_i\otimes c_i$ on two copies (p. 8); its null space is the **Gaussian-symmetric subspace**. `swapOp` is the SWAP $P|x,y\rangle=|y,x\rangle$.
--   * On $n$ copies: $A_1\otimes\cdots\otimes A_n$, the tensor power $A^{\otimes n}$, the vector $\psi^{\otimes n}$, $A$ acting on factor $k$ alone, and $\Lambda_{k,l}=\sum_ic_i^{(k)}c_i^{(l)}$ (Λ on factors $k,l$, identity elsewhere). `ptraceKeep k` is the partial trace over every factor except $k$ (so $\operatorname{Tr}_{2,\dots,n}$ keeps the first factor); `ptransposeAt k` is the transpose on factor $k$ in the computational basis; `permOp π` permutes the tensor factors, $\langle x|P_\pi|y\rangle=[y=x\circ\pi]$.
--   * **Program 1** (p. 9), for input $\varrho$ and an integer $n\ge2$: $\varrho_{\rm ext}$ on $n$ copies is feasible if $\operatorname{Tr}_{2,\dots,n}\varrho_{\rm ext}=\varrho$, $\operatorname{Tr}\varrho_{\rm ext}=1$, $\Lambda_{k,l}\varrho_{\rm ext}=0$ for all $k\ne l$ (operator product) and $\varrho_{\rm ext}\ge0$. $\varrho$ **has an $n$-Gaussian-symmetric extension** if $n\ge2$ and a feasible $\varrho_{\rm ext}$ exists. No permutation symmetry is imposed.
--   * $\varrho_{\rm ext}$ on two copies is **separable** if $\varrho_{\rm ext}=\sum_ip_i\tau_i\otimes\varsigma_i$ for a finite probability vector $p$ and density matrices $\tau_i,\varsigma_i$ (any parity).
--   * **Program 2** (p. 11): the constraints of Program 1 with $n=2$ plus $\varrho_{\rm ext}^{T_1}\ge0$, $T_1$ the transpose on the first factor.
--   * A **Haar probability measure on $O(2m)$** is a probability measure on real $2m\times2m$ arrays, concentrated on $O(2m)$ and invariant under left multiplication by every element of $O(2m)$ (on the compact group $O(2m)$ it exists and is unique).
--   * The **FLO twirl of the two-copy vacuum** (Appendix A) is $S(|0,0\rangle\langle0,0|)=\int_{O(2m)}\sigma_R\otimes\sigma_R\,dR$, where $\sigma_R=2^{-m}\prod_k(I+i\tilde c_{2k-1}\tilde c_{2k})$, $\tilde c=R^Tc$, is the vacuum rotated by $R$ (the pure Gaussian state $U_R|0\rangle\langle0|U_R^\dagger$); the integral is entrywise.
--
--   **Formalization Note.** Program 1's input condition $n\ge2$ is part of the feasibility predicate. The twirl integrates over all real orthogonal $R$, including the reflections that change parity, as the paper's "Haar measure over the real orthogonal matrices $R$" (p. 17); see Lemma 4. Each entry of $\sigma_R\otimes\sigma_R$ is a polynomial in the entries of $R$, bounded on $O(2m)$, so the entrywise integrals are of integrable functions. The partial transpose is taken in the computational (Jordan–Wigner) basis.
-- source:
--   de Melo, Ćwikliński, Terhal, The Power of Noisy Fermionic Quantum Computation, arXiv:1208.5334v3, Sec. 3, pp. 8–11 (Λ, Program 1, Program 2); Appendix A, p. 17 (FLO twirl)

import Mathlib
import Definitions.hex_38.hex_9c.Def_FermiCap_Gaussian_Majorana
import Definitions.hex_66.hex_0d.Def_MeloNoisyFermion_Basic

open Matrix
open scoped ComplexOrder Kronecker

namespace MeloNoisyFermion

open FermiCap.Gaussian MeasureTheory

/-!
# The operator `Λ`, Gaussian-symmetric extensions (Programs 1 and 2), separability, and the
# FLO twirl of the two-copy vacuum

de Melo, Ćwikliński, Terhal, arXiv:1208.5334v3, Sec. 3 (pp. 8–11) and Appendix A (p. 17).

Tensor products are ordinary (Kronecker) tensor products of the `2^m`-dimensional spaces.
* Two copies: index type `Qubits m × Qubits m`, `A ⊗ₖ B` (Mathlib's `Matrix.kroneckerMap`).
  `Λ = Σ_{i=1}^{2m} c_i ⊗ c_i` is `Lambda m`; its null space is the **Gaussian-symmetric subspace**.
* `n` copies: index type `Fin n → Qubits m` (coordinate `k` is tensor factor `k + 1` of the
  paper). `tensorFam A` is `A_1 ⊗ ⋯ ⊗ A_n`, `tensorPow n A` is `A^{⊗n}`, `onFactor n k A` is `A`
  acting on factor `k` and the identity elsewhere, `LambdaKL n k l = Σ_i c_i^{(k)} c_i^{(l)}` is
  `Λ_{k,l}`, `ptraceKeep k X` is the partial trace over every factor but `k` (so
  `Tr_{2,…,n}` is `ptraceKeep 0`), `ptransposeAt k X` is the transpose on factor `k` in the
  computational basis, and `permOp π` permutes the tensor factors.
-/

/-- `Λ = Σ_{i=1}^{2m} c_i ⊗ c_i` on two copies (p. 8). -/
noncomputable def Lambda (m : ℕ) : Matrix (Qubits m × Qubits m) (Qubits m × Qubits m) ℂ :=
  ∑ i, majorana m i ⊗ₖ majorana m i

/-- The SWAP operator `P|x, y⟩ = |y, x⟩` on two copies. -/
def swapOp (m : ℕ) : Matrix (Qubits m × Qubits m) (Qubits m × Qubits m) ℂ :=
  fun x y => if x = y.swap then 1 else 0

/-- `A_1 ⊗ A_2 ⊗ ⋯ ⊗ A_n` on `n` copies (coordinate `k` of the index is tensor factor `k`). -/
def tensorFam {m n : ℕ} (A : Fin n → Op m) :
    Matrix (Fin n → Qubits m) (Fin n → Qubits m) ℂ :=
  fun x y => ∏ k, A k (x k) (y k)

/-- The `n`-fold tensor power `A^{⊗n}`. -/
def tensorPow {m : ℕ} (n : ℕ) (A : Op m) : Matrix (Fin n → Qubits m) (Fin n → Qubits m) ℂ :=
  tensorFam fun _ => A

/-- The vector `ψ^{⊗n}`. -/
def vecPow {m : ℕ} (n : ℕ) (ψ : Qubits m → ℂ) : (Fin n → Qubits m) → ℂ :=
  fun x => ∏ k, ψ (x k)

/-- `A` acting on tensor factor `k` of `n` copies, the identity on the others. -/
def onFactor {m n : ℕ} (k : Fin n) (A : Op m) : Matrix (Fin n → Qubits m) (Fin n → Qubits m) ℂ :=
  fun x y => if ∀ j, j ≠ k → x j = y j then A (x k) (y k) else 0

/-- `Λ_{k,l} = Σ_{i=1}^{2m} c_i^{(k)} c_i^{(l)}`: `Λ` acting on tensor factors `k` and `l` of `n`
copies and as the identity elsewhere (p. 9). -/
noncomputable def LambdaKL (m n : ℕ) (k l : Fin n) :
    Matrix (Fin n → Qubits m) (Fin n → Qubits m) ℂ :=
  ∑ i, onFactor k (majorana m i) * onFactor l (majorana m i)

/-- The index of `n` copies with `a` in factor `k` and `z` in the other factors. -/
def insertAt {m n : ℕ} (k : Fin n) (a : Qubits m) (z : {j : Fin n // j ≠ k} → Qubits m) :
    Fin n → Qubits m :=
  fun j => if h : j = k then a else z ⟨j, h⟩

/-- The partial trace over every tensor factor except `k`: `(ptraceKeep k X)_{ab} =
Σ_z X_{(a in k, z), (b in k, z)}`. The paper's `Tr_{2,…,n}` is `ptraceKeep 0`. -/
def ptraceKeep {m n : ℕ} (k : Fin n) (X : Matrix (Fin n → Qubits m) (Fin n → Qubits m) ℂ) : Op m :=
  fun a b => ∑ z : {j : Fin n // j ≠ k} → Qubits m, X (insertAt k a z) (insertAt k b z)

/-- The partial transpose on tensor factor `k` in the computational basis:
`⟨x| X^{T_k} |y⟩ = ⟨x'| X |y'⟩` where `x', y'` exchange their `k`-th entries. -/
def ptransposeAt {m n : ℕ} (k : Fin n) (X : Matrix (Fin n → Qubits m) (Fin n → Qubits m) ℂ) :
    Matrix (Fin n → Qubits m) (Fin n → Qubits m) ℂ :=
  fun x y => X (Function.update x k (y k)) (Function.update y k (x k))

/-- The operator permuting the `n` tensor factors by `π`: `P_π |x_1, …, x_n⟩ =
|x_{π⁻¹(1)}, …, x_{π⁻¹(n)}⟩`, i.e. `⟨x| P_π |y⟩ = [y = x ∘ π]`. -/
def permOp {m n : ℕ} (π : Equiv.Perm (Fin n)) : Matrix (Fin n → Qubits m) (Fin n → Qubits m) ℂ :=
  fun x y => if y = x ∘ π then 1 else 0

/-- **Program 1** (p. 9), feasibility of `ρ_ext` for input `ρ` and `n`:
`Tr_{2,…,n} ρ_ext = ρ`, `Tr ρ_ext = 1`, `Λ_{k,l} ρ_ext = 0` for all `k ≠ l` (operator product),
`ρ_ext ≥ 0`, together with the program's input condition `n ≥ 2`. No permutation symmetry is
imposed. -/
def IsProgram1Feasible {m : ℕ} (ρ : Op m) (n : ℕ)
    (ρext : Matrix (Fin n → Qubits m) (Fin n → Qubits m) ℂ) : Prop :=
  2 ≤ n ∧ (∀ k0 : Fin n, k0.val = 0 → ptraceKeep k0 ρext = ρ) ∧ ρext.trace = 1 ∧
    (∀ k l : Fin n, k ≠ l → LambdaKL m n k l * ρext = 0) ∧ ρext.PosSemidef

/-- `ρ` has an **`n`-Gaussian-symmetric extension** (p. 9): Program 1 answers yes on input
`ρ` and `n` (`n ≥ 2`). -/
def HasGaussSymmExt {m : ℕ} (ρ : Op m) (n : ℕ) : Prop :=
  2 ≤ n ∧ ∃ ρext, IsProgram1Feasible ρ n ρext

/-- `ρ_ext` on two copies is **separable** between the tensor factors (p. 11):
`ρ_ext = Σ_i p_i τ_i ⊗ ς_i`, a finite probability distribution `p` and density matrices
`τ_i, ς_i` (of any parity). -/
def IsSeparable2 {m : ℕ} (ρext : Matrix (Fin 2 → Qubits m) (Fin 2 → Qubits m) ℂ) : Prop :=
  ∃ (k : ℕ) (p : Fin k → ℝ) (τ ς : Fin k → Op m), (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
    (∀ i, IsDensity (τ i) ∧ IsDensity (ς i)) ∧
    ρext = ∑ i, ((p i : ℝ) : ℂ) • tensorFam ![τ i, ς i]

/-- **Program 2** (p. 11), feasibility of `ρ_ext ∈ C_2m ⊗ C_2m` for input `ρ`: the constraints of
Program 1 with `n = 2` (`Tr_2 ρ_ext = ρ`, `Tr ρ_ext = 1`, `Λ ρ_ext = 0`, `ρ_ext ≥ 0`) and
`ρ_ext^{T_1} ≥ 0`, `T_1` the transposition on the first tensor factor. -/
def IsProgram2Feasible {m : ℕ} (ρ : Op m)
    (ρext : Matrix (Fin 2 → Qubits m) (Fin 2 → Qubits m) ℂ) : Prop :=
  IsProgram1Feasible ρ 2 ρext ∧ (ptransposeAt 0 ρext).PosSemidef

/-- The real orthogonal group `O(2m)`, as a set of `2m × 2m` real arrays. -/
def orthSet (m : ℕ) : Set (Fin (2 * m) → Fin (2 * m) → ℝ) :=
  {R | Matrix.of R ∈ Matrix.orthogonalGroup (Fin (2 * m)) ℝ}

/-- `μ` is the **Haar probability measure on `O(2m)`**: a probability measure on `2m × 2m` real
arrays, concentrated on `O(2m)`, invariant under left multiplication by every element of `O(2m)`.
(On the compact group `O(2m)` such a measure exists and is unique.) -/
def IsHaarOrth {m : ℕ} (μ : Measure (Fin (2 * m) → Fin (2 * m) → ℝ)) : Prop :=
  IsProbabilityMeasure μ ∧ μ (orthSet m)ᶜ = 0 ∧
    ∀ Q ∈ orthSet m, μ.map (fun R => fun i j => (Matrix.of Q * Matrix.of R) i j) = μ

/-- The **FLO twirl** of the two-copy vacuum (Appendix A, p. 17):
`S(|0,0⟩⟨0,0|) = ∫_{O(2m)} σ_R ⊗ σ_R dR`, with `σ_R = U_R |0⟩⟨0| U_R† = gaussState R (1, …, 1)`
the pure Gaussian state `2^{−m} ∏_k (I + i c̃_{2k−1} c̃_{2k})`, `c̃ = Rᵀ c`, and `dR` the Haar
probability measure `μ` on `O(2m)`. The integral is taken entrywise; each entry is a polynomial in
the entries of `R`, bounded on `O(2m)`, hence integrable. -/
noncomputable def vacTwirl {m : ℕ} (μ : Measure (Fin (2 * m) → Fin (2 * m) → ℝ)) :
    Matrix (Qubits m × Qubits m) (Qubits m × Qubits m) ℂ :=
  fun x y => ∫ R, (gaussState (Matrix.of R) (fun _ => 1) ⊗ₖ gaussState (Matrix.of R) (fun _ => 1))
    x y ∂μ

end MeloNoisyFermion



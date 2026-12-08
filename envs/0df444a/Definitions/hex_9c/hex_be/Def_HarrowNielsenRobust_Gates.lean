-- Prove2me | Definitions.hex_9c.hex_be.Def_HarrowNielsenRobust_Gates
-- name    : HarrowNielsenRobust_Gates
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:07:14.044615+00:00
-- url     : https://prove2.me/theorems/9cbea35d-fb16-58e5-a3fb-1a1bf07c0edb
-- title:
--   cnot, swap and qudit permutations, swap-conjugation, the reduction (57), the noise model (70), the operation of Eq. (78) (normalized) and the classical-cnot noise (79)
-- statement:
--   - $X$ the Pauli operator; $\mathrm{cnot}=|0\rangle\langle0|\otimes I+|1\rangle\langle1|\otimes X$; $\mathrm{swap}|x\rangle|y\rangle=|y\rangle|x\rangle$; for $\pi\in S_k$ the permutation unitary of $k$ qudits.
--   - $\mathrm{swap}\circ\mathcal E\circ\mathrm{swap}$: the map $\mathcal E$ on $A\otimes B$ transported to $B\otimes A$.
--   - $\rho_{AB}\otimes\sigma_C$ on $A\otimes(BC)$, $\operatorname{tr}_C$, and the reduction $\mathcal E(\rho_{AB})=\operatorname{tr}_C[\mathcal F(\rho_{AB}\otimes\sigma_C)]$ (Eq. (57)).
--   - Eq. (70): $\mathcal E_p=(1-p)^2\,U+p(1-p)(\mathcal D\otimes\mathcal I)\circ U+p(1-p)(\mathcal I\otimes\mathcal D)\circ U+p^2(\mathcal D\otimes\mathcal D)\circ U$.
--   - Eq. (78) with the factor $d_Ad_B$: $\mathcal F(\rho)=d_Ad_B\sum_{k\ne l}u_ku_l(A_k\otimes B_l)\rho(A_k\otimes B_l)^\dagger/\sum_{k\ne l}u_ku_l$.
--   - Eq. (79) in the order given by Eq. (78): $\mathcal F(\rho)=(|0\rangle\langle0|\otimes X)\rho(|0\rangle\langle0|\otimes X)+(|1\rangle\langle1|\otimes I)\rho(|1\rangle\langle1|\otimes I)$.
--
--   **Formalization Note** The corrections of (78) and (79) are declared in Theorem 5 and in the cnot milestone, whose statements use these operations.
-- source:
--   arXiv:quant-ph/0301108v1, p. 7, p. 9, Eqs. (57), (70), (78), (79) (pp. 10-12)

import Mathlib
import Definitions.hex_de.hex_d9.Def_HarrowNielsenRobust_Basic

set_option autoImplicit false

open Matrix ComplexOrder Kronecker

/-!
Specific gates and operations of Harrow–Nielsen, arXiv:quant-ph/0301108v1: the Pauli `X`, the
controlled-not, the swap and qudit permutations, the conjugation `swap ∘ E ∘ swap`, the reduction of
Eq. (57), the noise model of Eq. (70), the operation `F` of Eq. (78) and the classical-cnot noise of
Eq. (79).
-/

namespace HarrowNielsenRobust

/-- The Pauli operator `X = |0⟩⟨1| + |1⟩⟨0|`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- The controlled-not `cnot = |0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ X` on two qubits (control `A`, target `B`;
p. 9). -/
def cnot : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.single 0 0 1 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) + Matrix.single 1 1 1 ⊗ₖ pauliX

/-- The swap `|x⟩|y⟩ ↦ |y⟩|x⟩` of two systems of the same dimension. -/
def swapMat (n : Type*) [DecidableEq n] : Matrix (n × n) (n × n) ℂ :=
  fun p q => if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

/-- The unitary permuting `k` qudits by `π`: `|x_1 … x_k⟩ ↦ |x_{π⁻¹(1)} … x_{π⁻¹(k)}⟩`. -/
def permMat {k : ℕ} (n : Type*) [DecidableEq n] (π : Equiv.Perm (Fin k)) :
    Matrix (Fin k → n) (Fin k → n) ℂ :=
  fun x y => if x = y ∘ π.symm then 1 else 0

/-- `swap ∘ E ∘ swap` (p. 10, Property 3): the map `E` on `A ⊗ B` with the roles of the systems
interchanged, as a map on `B ⊗ A`. -/
def swapConj {a b : Type*} (E : MatrixMap (a × b) (a × b) ℂ) : MatrixMap (b × a) (b × a) ℂ where
  toFun X := Matrix.reindex (Equiv.prodComm a b) (Equiv.prodComm a b)
    (E (Matrix.reindex (Equiv.prodComm b a) (Equiv.prodComm b a) X))
  map_add' X Y := by simp [Matrix.submatrix_add, map_add]
  map_smul' c X := by simp [Matrix.submatrix_smul, map_smul]

/-- The tensor product `ρ_{AB} ⊗ σ_C`, written on `A ⊗ (B C)` (index `(x, (y, z))`). -/
def tensorC {a b c : Type*} (ρ : Matrix (a × b) (a × b) ℂ) (σ : Matrix c c ℂ) :
    Matrix (a × (b × c)) (a × (b × c)) ℂ :=
  Matrix.of fun p q => ρ (p.1, p.2.1) (q.1, q.2.1) * σ p.2.2 q.2.2

/-- The partial trace `tr_C` of an operator on `A ⊗ (B C)`, as an operator on `AB`. -/
def ptraceC {a b c : Type*} [Fintype c] (X : Matrix (a × (b × c)) (a × (b × c)) ℂ) :
    Matrix (a × b) (a × b) ℂ :=
  Matrix.of fun p q => ∑ z, X (p.1, (p.2, z)) (q.1, (q.2, z))

/-- The reduction of Eq. (57) (p. 10): `E(ρ_{AB}) = tr_C [F(ρ_{AB} ⊗ σ_C)]` for a map `F` on
`ABC` (written on `A ⊗ (BC)`) and a fixed operator `σ_C`. -/
def reduceMap {a b c : Type*} [Fintype a] [Fintype b] [Fintype c]
    (F : MatrixMap (a × (b × c)) (a × (b × c)) ℂ) (σ : Matrix c c ℂ) :
    MatrixMap (a × b) (a × b) ℂ where
  toFun ρ := ptraceC (F (tensorC ρ σ))
  map_add' X Y := by
    have h : tensorC (X + Y) σ = tensorC X σ + tensorC Y σ := by
      ext p q; simp [tensorC, add_mul]
    ext p q; simp [h, ptraceC, Finset.sum_add_distrib]
  map_smul' c X := by
    have h : tensorC (c • X) σ = c • tensorC X σ := by
      ext p q; simp [tensorC, mul_assoc]
    ext p q; simp [h, ptraceC, Finset.mul_sum]

/-- The independent depolarizing noise model of Eq. (70) (p. 11): after the gate `U`, each qubit is
independently depolarized with probability `p`:
`E = (1−p)² U + p(1−p) (D⊗I)∘U + p(1−p) (I⊗D)∘U + p² (D⊗D)∘U`, where `D ⊗ D` is the completely
depolarizing channel `depol` of `AB`. -/
noncomputable def noisyGate {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (U : Matrix (a × b) (a × b) ℂ) (p : ℝ) : MatrixMap (a × b) (a × b) ℂ :=
  (((1 - p) ^ 2 : ℝ) : ℂ) • adU U + ((p * (1 - p) : ℝ) : ℂ) • (depolA a b ∘ₗ adU U) +
    ((p * (1 - p) : ℝ) : ℂ) • (depolB a b ∘ₗ adU U) + ((p ^ 2 : ℝ) : ℂ) • (depol (a × b) ∘ₗ adU U)

/-- The operation `F` of Eq. (78) (p. 12), with the normalization factor `d_A d_B` restored (see
Theorem 5): for an operator-Schmidt decomposition `U = ∑_j u_j A_j ⊗ B_j`,
`F(ρ) = d_A d_B ∑_{k≠l} u_k u_l (A_k ⊗ B_l) ρ (A_k ⊗ B_l)† / ∑_{k≠l} u_k u_l`. -/
noncomputable def noise78 {a b : Type*} [Fintype a] [Fintype b] {r : ℕ} (u : Fin r → ℝ)
    (A : Fin r → Matrix a a ℂ) (B : Fin r → Matrix b b ℂ) : MatrixMap (a × b) (a × b) ℂ :=
  (((Fintype.card a * Fintype.card b : ℝ) / ∑ k, ∑ l with l ≠ k, u k * u l : ℝ) : ℂ) •
    ∑ k, ∑ l with l ≠ k, ((u k * u l : ℝ) : ℂ) • adU (A k ⊗ₖ B l)

/-- The classical-cnot noise of Eq. (79) (p. 12), with `I` and `X` in the order produced by
Eq. (78) (see the cnot milestone): `F(ρ) = (|0⟩⟨0| ⊗ X) ρ (|0⟩⟨0| ⊗ X) + (|1⟩⟨1| ⊗ I) ρ (|1⟩⟨1| ⊗ I)`
— measure the first qubit and conditionally apply `X` or `I` to the second. -/
def noise79 : MatrixMap (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  adU (Matrix.single 0 0 1 ⊗ₖ pauliX) + adU (Matrix.single 1 1 1 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))

end HarrowNielsenRobust



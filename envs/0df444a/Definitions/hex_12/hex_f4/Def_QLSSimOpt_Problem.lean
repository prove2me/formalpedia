-- Prove2me | Definitions.hex_12.hex_f4.Def_QLSSimOpt_Problem
-- name    : QLSSimOpt_Problem
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:31:06.79306+00:00
-- url     : https://prove2.me/theorems/12f4f960-0034-5fbc-925d-db711cc021d7
-- title:
--   The linear-system input, the Hermitian dilation (2), and the promise class of Theorem 6.1 (pp. 6, 8, 25)
-- statement:
--   * `IsQLSInput lo hi α κ ŝ ε A b U_A U_b` is Problem 2.2 (p. 6) with the estimate window $lo\cdot\alpha\|A^{-1}b\|\le\hat s\le hi\cdot\alpha\|A^{-1}b\|$: $A$ invertible, $\|b\|=1$, $U_A$ an exact $(\alpha,a,0)$-block-encoding of $A$, $U_b|0\rangle=|b\rangle$, $\kappa\ge2$, $\alpha\|A^{-1}\|\le\kappa$, $0<\varepsilon<1/2$ ($lo=1/2,hi=2$ printed; $lo=3/8,hi=5/2$ the relaxed promise).
--   * `solutionState A b` is $x=A^{-1}b/\|A^{-1}b\|$ on the data register.
--   * The dilation (2): $\hat A=\begin{pmatrix}0&A/\alpha\\A^\dagger/\alpha&0\end{pmatrix}$, $\hat b=(b,0)^\top$, $U_{\hat A}=\begin{pmatrix}0&U_A\\U_A^\dagger&0\end{pmatrix}$, $U_{\hat b}=I\otimes U_b$, with the new system qubit the first wire of the $(1+\lceil\log_2 d\rceil)$-qubit data register (`dilA`, `dilB`, `dilUA`, `dilUb`, `dilEmb`).
--   * `QueryAlg.maxQueries` is the largest number of queries on any root-to-leaf path (all inputs).
--   * `InHermClass κ ŝ A b U_A U_b` is the promise class of Theorem 6.1 (p. 25): $A$ Hermitian and invertible, $\|A\|\le1$, $\|A^{-1}\|\le\kappa$, $\|b\|=1$, $\|A^{-1}b\|/2\le\hat s\le2\|A^{-1}b\|$, $U_A$ an exact $(1,a,0)$-block-encoding, $U_b|0\rangle=|b\rangle$. `SolvesHermClass 𝒜 κ ŝ ε`: on every input of the class, success probability $\ge2/3$ and $D_{\rm tr}(\rho,|x\rangle\langle x|)\le\varepsilon$ for the conditional output $\rho$ (§2.3, p. 8).
-- source:
--   Gao, Ji, Liu, Simultaneously Query-Optimal Quantum Linear-System Algorithm, arXiv:2609.33686v1, Problem 2.2, (2) and Theorem 6.1, p. 6, 25

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_d8.hex_c1.Def_QLSSimOpt_QueryModel

/-!
# The linear-system problem, its Hermitian dilation, and the Hermitian promise class

Gao, Ji and Liu, arXiv:2609.33686v1, Problem 2.2 and Proposition 2.3 (p. 6, (2)), §2.3 (p. 8) and
Theorem 6.1 (p. 25).

* `IsQLSInput` is Problem 2.2 with an estimate window `[lo·α‖A⁻¹b‖, hi·α‖A⁻¹b‖]` (`lo = 1/2, hi = 2`
  printed, `lo = 3/8, hi = 5/2` the relaxed promise); the dimension is `d`, the data register has
  `⌈log₂ d⌉` qubits (`dataEmb d`).
* The dilation (2): `Â = [[0, A/α], [A†/α, 0]]` on `Bool × Fin d` (block `false` first),
  `b̂ = (b, 0)`, `U_Â = [[0, U_A], [U_A†, 0]]` and `U_b̂ = I ⊗ U_b`, with the new "system" qubit the
  first wire of the `1 + ⌈log₂ d⌉`-qubit data register.
* `InHermClass` / `SolvesHermClass` are the promise class and the solver guarantee of Theorem 6.1
  (exact `(1, a, 0)`-block-encodings, `D_tr = ½‖·‖₁`, the published `QAlgorithms.traceDistance`).
-/

set_option autoImplicit false

namespace QLSSimOpt

open QAlgorithms Matrix
open scoped ComplexConjugate

/-- Problem 2.2 (p. 6) with the estimate window `lo·α‖A⁻¹b‖ ≤ ŝ ≤ hi·α‖A⁻¹b‖`: `A ∈ ℂ^{d×d}`
invertible, `b` a unit vector, `U_A` an exact `(α, a, 0)`-block-encoding of `A`, `U_b` prepares
`|b⟩`, `κ ≥ 2` with `α‖A⁻¹‖ ≤ κ`, and `0 < ε < 1/2`. -/
def IsQLSInput {d a : ℕ} (lo hi α κ ŝ ε : ℝ) (A : Matrix (Fin d) (Fin d) ℂ)
    (b : EuclideanSpace ℂ (Fin d))
    (UA : Matrix (Qubits a × Qubits (Nat.clog 2 d)) (Qubits a × Qubits (Nat.clog 2 d)) ℂ)
    (Ub : Matrix (Qubits (Nat.clog 2 d)) (Qubits (Nat.clog 2 d)) ℂ) : Prop :=
  IsUnit A ∧ ‖b‖ = 1 ∧ IsBlockEncOn (dataEmb d) α 0 UA A ∧ IsStatePrepOn (dataEmb d) Ub b ∧
    2 ≤ κ ∧ α * specNorm A⁻¹ ≤ κ ∧ lo * (α * ‖act A⁻¹ b‖) ≤ ŝ ∧ ŝ ≤ hi * (α * ‖act A⁻¹ b‖) ∧
    0 < ε ∧ ε < 1 / 2

/-- The normalized solution `x = A⁻¹b/‖A⁻¹b‖` on the data register (zero-padded). -/
noncomputable def solutionState {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (b : EuclideanSpace ℂ (Fin d)) : EuclideanSpace ℂ (Qubits (Nat.clog 2 d)) :=
  embedVec (dataEmb d) (normalizedVec (act A⁻¹ b))

/-- The data register of the dilated system: the system qubit `s` (first wire) and `|i⟩_D`. -/
def dilEmb (d : ℕ) : Bool × Fin d ↪ Qubits (1 + Nat.clog 2 d) where
  toFun p := Fin.append (fun _ => p.1) (dataEmb d p.2)
  inj' := by
    rintro ⟨s, i⟩ ⟨s', i'⟩ h
    have h2 : ((fun _ => s : Qubits 1), dataEmb d i) = ((fun _ => s' : Qubits 1), dataEmb d i') := by
      apply (Fin.appendEquiv 1 (Nat.clog 2 d)).injective
      simpa [Fin.appendEquiv] using h
    simp only [Prod.mk.injEq] at h2
    have hs : s = s' := congrFun h2.1 0
    simp [hs, (dataEmb d).injective h2.2]

/-- (2): `Â = [[0, A/α], [A†/α, 0]]`. -/
noncomputable def dilA {d : ℕ} (α : ℝ) (A : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Bool × Fin d) (Bool × Fin d) ℂ :=
  Matrix.of fun p q =>
    if p.1 = false ∧ q.1 = true then A p.2 q.2 / α
    else if p.1 = true ∧ q.1 = false then conj (A q.2 p.2) / α else 0

/-- (2): `b̂ = (b, 0)`. -/
noncomputable def dilB {d : ℕ} (b : EuclideanSpace ℂ (Fin d)) : EuclideanSpace ℂ (Bool × Fin d) :=
  WithLp.toLp 2 fun p => if p.1 = false then b p.2 else 0

/-- (2): `U_Â = [[0, U_A], [U_A†, 0]]`, the block structure in the system qubit (first data wire). -/
noncomputable def dilUA {a n : ℕ} (UA : Matrix (Qubits a × Qubits n) (Qubits a × Qubits n) ℂ) :
    Matrix (Qubits a × Qubits (1 + n)) (Qubits a × Qubits (1 + n)) ℂ :=
  Matrix.of fun p q =>
    let x := (qsplit 1 n).symm p.2
    let y := (qsplit 1 n).symm q.2
    if x.1 0 = false ∧ y.1 0 = true then UA (p.1, x.2) (q.1, y.2)
    else if x.1 0 = true ∧ y.1 0 = false then conj (UA (q.1, y.2) (p.1, x.2)) else 0

/-- (2): `U_b̂ = I ⊗ U_b`. -/
noncomputable def dilUb {n : ℕ} (Ub : Matrix (Qubits n) (Qubits n) ℂ) :
    Matrix (Qubits (1 + n)) (Qubits (1 + n)) ℂ :=
  Matrix.of fun x y =>
    if ((qsplit 1 n).symm x).1 = ((qsplit 1 n).symm y).1 then
      Ub ((qsplit 1 n).symm x).2 ((qsplit 1 n).symm y).2
    else 0

/-- The largest number of queries to `o` on any root-to-leaf path of a program (all inputs). -/
def QProg.maxQueries {Ω : Type} [DecidableEq Ω] {arity : Ω → ℕ} {N n : ℕ} (o : Ω) :
    QProg Ω arity N n → ℕ
  | .halt .. => 0
  | .step i k => i.queryCount o + QProg.maxQueries o k
  | .measure _ k0 k1 => max (QProg.maxQueries o k0) (QProg.maxQueries o k1)

/-- The largest number of queries to `o` in any run of `𝒜`, over all inputs. -/
def QueryAlg.maxQueries {Ω : Type} [DecidableEq Ω] {arity : Ω → ℕ} {n : ℕ}
    (𝒜 : QueryAlg Ω arity n) (o : Ω) : ℕ :=
  QProg.maxQueries o 𝒜.prog

/-- Theorem 6.1 (p. 25): a Hermitian input of dimension `d` of the promise class: `A` Hermitian and
invertible, `‖A‖ ≤ 1`, `‖A⁻¹‖ ≤ κ`, `‖b‖ = 1`, `‖A⁻¹b‖/2 ≤ ŝ ≤ 2‖A⁻¹b‖`, `U_A` an exact
`(1, a, 0)`-block-encoding of `A`, and `U_b|0⟩ = |b⟩`. -/
def InHermClass {d a : ℕ} (κ ŝ : ℝ) (A : Matrix (Fin d) (Fin d) ℂ) (b : EuclideanSpace ℂ (Fin d))
    (UA : Matrix (Qubits a × Qubits (Nat.clog 2 d)) (Qubits a × Qubits (Nat.clog 2 d)) ℂ)
    (Ub : Matrix (Qubits (Nat.clog 2 d)) (Qubits (Nat.clog 2 d)) ℂ) : Prop :=
  A.IsHermitian ∧ IsUnit A ∧ specNorm A ≤ 1 ∧ specNorm A⁻¹ ≤ κ ∧ ‖b‖ = 1 ∧
    ‖act A⁻¹ b‖ / 2 ≤ ŝ ∧ ŝ ≤ 2 * ‖act A⁻¹ b‖ ∧ IsBlockEncOn (dataEmb d) 1 0 UA A ∧
    IsStatePrepOn (dataEmb d) Ub b

/-- Theorem 6.1 (p. 25) with §2.3 (p. 8): `𝒜` solves every input of the class with success
probability at least `2/3` and conditional output `ρ` with `D_tr(ρ, |x⟩⟨x|) ≤ ε`,
`x = A⁻¹b/‖A⁻¹b‖`. -/
def SolvesHermClass {d a : ℕ} (𝒜 : QLSAlg a (Nat.clog 2 d)) (κ ŝ ε : ℝ) : Prop :=
  ∀ (A : Matrix (Fin d) (Fin d) ℂ) (b : EuclideanSpace ℂ (Fin d))
    (UA : Matrix (Qubits a × Qubits (Nat.clog 2 d)) (Qubits a × Qubits (Nat.clog 2 d)) ℂ)
    (Ub : Matrix (Qubits (Nat.clog 2 d)) (Qubits (Nat.clog 2 d)) ℂ),
    InHermClass κ ŝ A b UA Ub →
      2 / 3 ≤ 𝒜.successProb (qlsOrc UA Ub) ∧
        traceDistance (𝒜.condOutput (qlsOrc UA Ub)) (pureDensity (solutionState A b)) ≤ ε

end QLSSimOpt



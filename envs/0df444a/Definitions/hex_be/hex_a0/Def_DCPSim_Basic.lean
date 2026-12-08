-- Prove2me | Definitions.hex_be.hex_a0.Def_DCPSim_Basic
-- name    : DCPSim_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:53:59.226683+00:00
-- url     : https://prove2.me/theorems/bea095cf-18f0-5ec1-ae43-c35d3bfc10ac
-- title:
--   Qubits, $\omega_8$, Pauli strings $X(m)$, $Z(z)$, elementary gates, Pauli measurements and $\Pi_A$
-- statement:
--   Basic objects of Sections II-III and VI (pp. 4-7, 16) on $n$ qubits.
--
--   * $\mathbb F_2^n$ (`Bits n`), vectors of $\mathbb C^{2^n}$ as amplitude functions $\mathbb F_2^n\to\mathbb C$, $|x\rangle$, $\operatorname{supp}\psi=\{x:\psi(x)\ne0\}$, the Euclidean norm, normalization $\psi/\|\psi\|$, unit vectors (states).
--   * $\omega_8=e^{i\pi/4}$ and $\omega_8^a$ for $a\in\mathbb Z_8$; the binary inner product $\langle u,x\rangle$; affine and linear Boolean functions $x\mapsto c\oplus\langle u,x\rangle$; the basis vectors $e_a$.
--   * $X(m)=\bigotimes_j X^{m_j}$, $Z(z)=\bigotimes_j Z^{z_j}$, and the gates $X_j,Y_j=iX_jZ_j,Z_j,S_j=\mathrm{diag}(1,i),T_j=\mathrm{diag}(1,\omega_8),T_j^\dagger,H_j,\mathrm{CZ}_{ij},\mathrm{CNOT}_{c\to t}$ as $2^n\times2^n$ matrices.
--   * For a Hermitian Pauli operator $P$ and outcome $(-1)^\mu$: the projector $\Pi_\mu=(I+(-1)^\mu P)/2$, the Born probability $\Pr(\mu)=\|\Pi_\mu\psi\|^2$ and the post-measurement state $\Pi_\mu\psi/\|\Pi_\mu\psi\|$ (Eq. (3.8)).
--   * $\Pi_A=\sum_{x\in A}|x\rangle\langle x|$ (Eq. (6.1)); the product state $\bigotimes_{i\in P}|+\rangle\bigotimes_{i\notin P}|0\rangle$; $C_m=\prod_{j\ne a,\,m_j=1}\mathrm{CNOT}_{a\to j}$ (Section III C).
--
--   **Formalization Note** Normalization sends the zero vector to itself; every statement that normalizes assumes the vector is nonzero.
-- source:
--   Cercelescu, Koch, Pesah, Polynomial-time simulation of non-Clifford quantum error correction, arXiv:2610.06811v1, Sections II-III, Eqs. (3.8)-(3.13), (6.1), pp. 4-7, 16

import Mathlib

namespace DCPSim

/-!
# Qubits, computational basis, elementary gates and Pauli measurements

Ș. Cercelescu, M. Koch, A. Pesah, *Polynomial-time simulation of non-Clifford quantum error
correction*, arXiv:2610.06811v1, Sections II–III, pp. 4–7.

* `Bits n = Fin n → ZMod 2` is `𝔽₂ⁿ`; qubits are indexed from `0`. A (not necessarily normalized)
  vector of `ℂ^{2ⁿ}` is a function `Bits n → ℂ`; `ket x = |x⟩`.
* `ω8 = e^{iπ/4}` and `w8 a = ω₈^a` for `a ∈ ℤ₈`.
* `dot u x = ⟨u, x⟩ ∈ 𝔽₂`; an affine Boolean function is `x ↦ c ⊕ ⟨u, x⟩`.
* `Xs m = X(m) = ⊗ X^{m_j}`, `Zs z = Z(z) = ⊗ Z^{z_j}`; the single-qubit gates `X_j, Y_j, Z_j,
  S_j, T_j, T_j^†, H_j`, the two-qubit gates `CNOT_{c→t}` and `CZ_{ij}`, as `2ⁿ × 2ⁿ` matrices.
* `pauliProj P μ = (I + (−1)^μ P)/2`, the projector of the outcome `(−1)^μ` of measuring a
  Hermitian Pauli operator `P`; `measProb P μ ψ = ‖Π_μ ψ‖²`; the post-measurement state is
  `normalize (Π_μ ψ)`.
* `projSet A = Π_A = ∑_{x ∈ A} |x⟩⟨x|` (Eq. (6.1)).
* `plusZeroState P = ⊗_{i ∈ P} |+⟩ ⊗_{i ∉ P} |0⟩`.
* `cxChain m a = C_m = ∏_{j ≠ a, m_j = 1} CNOT_{a→j}` (Section III C, before (3.13)).
* `toZ2Bits b`: a Boolean bit string read in `𝔽₂ⁿ` (`true ↦ 1`).
-/

/-- `𝔽₂ⁿ`, the labels of the computational basis of `n` qubits. -/
abbrev Bits (n : ℕ) := Fin n → ZMod 2

/-- `2ⁿ × 2ⁿ` complex matrices indexed by the computational basis. -/
abbrev Mat (n : ℕ) := Matrix (Bits n) (Bits n) ℂ

variable {n : ℕ}

/-- `ω₈ = e^{iπ/4}`. -/
noncomputable def ω8 : ℂ := Complex.exp (Real.pi / 4 * Complex.I)

/-- `ω₈^a` for `a ∈ ℤ₈`. -/
noncomputable def w8 (a : ZMod 8) : ℂ := ω8 ^ a.val

/-- The computational-basis vector `|x⟩`. -/
noncomputable def ket (x : Bits n) : Bits n → ℂ := Pi.single x 1

/-- The support `supp ψ = {x : ⟨x|ψ⟩ ≠ 0}`. -/
def supp (ψ : Bits n → ℂ) : Set (Bits n) := {x | ψ x ≠ 0}

/-- The Euclidean norm `‖ψ‖ = (∑ₓ |ψ(x)|²)^{1/2}`. -/
noncomputable def vnorm (ψ : Bits n → ℂ) : ℝ := Real.sqrt (∑ x, ‖ψ x‖ ^ 2)

/-- `ψ/‖ψ‖` (the zero vector is sent to itself). -/
noncomputable def normalize (ψ : Bits n → ℂ) : Bits n → ℂ := ((vnorm ψ)⁻¹ : ℂ) • ψ

/-- A state: a unit vector. -/
def IsUnitVec (ψ : Bits n → ℂ) : Prop := vnorm ψ = 1

/-- The binary inner product `⟨u, x⟩ = ∑ᵢ uᵢ xᵢ ∈ 𝔽₂`. -/
def dot (u x : Bits n) : ZMod 2 := ∑ i, u i * x i

/-- An affine Boolean function `f(x) = c ⊕ ⟨u, x⟩` on `𝔽₂ⁿ`. -/
def IsAffineF2 (f : Bits n → ZMod 2) : Prop := ∃ (c : ZMod 2) (u : Bits n), ∀ x, f x = c + dot u x

/-- A linear Boolean function `ℓ(x) = ⟨u, x⟩` on `𝔽₂ⁿ`. -/
def IsLinearF2 (f : Bits n → ZMod 2) : Prop := ∃ u : Bits n, ∀ x, f x = dot u x

/-- The standard basis vector `e_a ∈ 𝔽₂ⁿ`. -/
def eb (a : Fin n) : Bits n := Pi.single a 1

/-- The Pauli operator `X(m) = ⊗ⱼ X^{mⱼ}`: `X(m)|x⟩ = |x ⊕ m⟩`. -/
def Xs (m : Bits n) : Mat n := Matrix.of fun y x => if y = x + m then 1 else 0

/-- The Pauli operator `Z(z) = ⊗ⱼ Z^{zⱼ}`: `Z(z)|x⟩ = (−1)^{⟨z,x⟩}|x⟩`. -/
noncomputable def Zs (z : Bits n) : Mat n := Matrix.diagonal fun x => (-1 : ℂ) ^ (dot z x).val

/-- `X_j`. -/
def Xq (j : Fin n) : Mat n := Xs (eb j)

/-- `Z_j`. -/
noncomputable def Zq (j : Fin n) : Mat n := Zs (eb j)

/-- `Y_j = i X_j Z_j`. -/
noncomputable def Yq (j : Fin n) : Mat n := Complex.I • (Xq j * Zq j)

/-- `S_j = diag(1, i)` on qubit `j`. -/
noncomputable def Sq (j : Fin n) : Mat n :=
  Matrix.diagonal fun x => if x j = 1 then Complex.I else 1

/-- `T_j = diag(1, ω₈)` on qubit `j`. -/
noncomputable def Tq (j : Fin n) : Mat n := Matrix.diagonal fun x => if x j = 1 then ω8 else 1

/-- `T_j^† = diag(1, ω₈⁻¹)` on qubit `j`. -/
noncomputable def Tdg (j : Fin n) : Mat n :=
  Matrix.diagonal fun x => if x j = 1 then (starRingEnd ℂ) ω8 else 1

/-- `CZ_{ij}`: `|x⟩ ↦ (−1)^{xᵢxⱼ}|x⟩`. -/
noncomputable def CZ (i j : Fin n) : Mat n :=
  Matrix.diagonal fun x => if x i = 1 ∧ x j = 1 then -1 else 1

/-- `CNOT_{c→t}`: `|x⟩ ↦ |x ⊕ x_c e_t⟩`. -/
def CNOT (c t : Fin n) : Mat n := Matrix.of fun y x => if y = x + Pi.single t (x c) then 1 else 0

/-- The Hadamard gate `H_j` on qubit `j`. -/
noncomputable def Hq (j : Fin n) : Mat n :=
  Matrix.of fun y x =>
    if ∀ i, i ≠ j → y i = x i then ((Real.sqrt 2)⁻¹ : ℂ) * (-1 : ℂ) ^ (x j * y j).val else 0

/-- The projector `Π_μ = (I + (−1)^μ P)/2` onto the outcome `(−1)^μ` of a Pauli measurement. -/
noncomputable def pauliProj (P : Mat n) (μ : ZMod 2) : Mat n :=
  (1 / 2 : ℂ) • (1 + ((-1 : ℂ) ^ μ.val) • P)

/-- The Born probability `Pr(μ) = ‖Π_μ ψ‖²` of the outcome `(−1)^μ`. -/
noncomputable def measProb (P : Mat n) (μ : ZMod 2) (ψ : Bits n → ℂ) : ℝ :=
  vnorm ((pauliProj P μ).mulVec ψ) ^ 2

/-- The post-measurement state `Π_μ ψ / ‖Π_μ ψ‖`. -/
noncomputable def postState (P : Mat n) (μ : ZMod 2) (ψ : Bits n → ℂ) : Bits n → ℂ :=
  normalize ((pauliProj P μ).mulVec ψ)

/-- `Π_A = ∑_{x ∈ A} |x⟩⟨x|` (Eq. (6.1)). -/
noncomputable def projSet (A : Set (Bits n)) : Mat n := Matrix.diagonal (A.indicator 1)

/-- The product state `⊗_{i ∈ P} |+⟩ ⊗_{i ∉ P} |0⟩`. -/
noncomputable def plusZeroState (P : Finset (Fin n)) : Bits n → ℂ :=
  {x : Bits n | ∀ i, i ∉ P → x i = 0}.indicator fun _ => ((Real.sqrt 2)⁻¹ : ℂ) ^ P.card

/-- `C_m = ∏_{j ≠ a, m_j = 1} CNOT_{a→j}` (the factors commute). -/
def cxChain (m : Bits n) (a : Fin n) : Mat n :=
  (((List.finRange n).filter fun j => j ≠ a ∧ m j = 1).map fun j => CNOT a j).prod

/-- A Boolean bit string read as an element of `𝔽₂ⁿ` (`true ↦ 1`, `false ↦ 0`). -/
def toZ2Bits (b : Fin n → Bool) : Bits n := fun i => if b i then 1 else 0

end DCPSim



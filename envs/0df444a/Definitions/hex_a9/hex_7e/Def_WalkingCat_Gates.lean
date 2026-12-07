-- Prove2me | Definitions.hex_a9.hex_7e.Def_WalkingCat_Gates
-- name    : WalkingCat_Gates
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:44:31.071592+00:00
-- url     : https://prove2.me/theorems/a97e9924-eaa8-53b5-912d-a0a4409b64db
-- title:
--   Pauli and Clifford gates, the H state $|H\rangle$, Pauli measurements, and "a measurement circuit implements a gate"
-- statement:
--   Single-qubit states are vectors in $\mathbb C^2$ and single-qubit operators are $2\times 2$ complex matrices. The module fixes:
--
--   1. The Pauli matrices $X=\begin{pmatrix}0&1\\1&0\end{pmatrix}$, $Y=\begin{pmatrix}0&-i\\ i&0\end{pmatrix}$, $Z=\begin{pmatrix}1&0\\0&-1\end{pmatrix}$, the phase gate $S=\mathrm{diag}(1,i)$ and $T=\mathrm{diag}(1,e^{i\pi/4})$, whose adjoint is $T^\dagger=\mathrm{diag}(1,e^{-i\pi/4})$.
--   2. The states $|0\rangle$, $|+\rangle=(|0\rangle+|1\rangle)/\sqrt2$ and the **H state** (Eq. (1) of the paper)
--   $$|H\rangle=\cos(\pi/8)\,|0\rangle+\sin(\pi/8)\,|1\rangle .$$
--   3. The tensor product $u\otimes v$ of state vectors, with the first factor written first.
--   4. The **measurement projector** of a Pauli observable $P$ (Hermitian, $P^2=I$): $\Pi_P^{+}=(I+P)/2$ for the trivial outcome (eigenvalue $+1$) and $\Pi_P^{-}=(I-P)/2$ for the non-trivial outcome (eigenvalue $-1$).
--   5. A **conditioned gate**: $U$ when the outcome it is attached to is non-trivial, the identity otherwise.
--   6. A measurement-based circuit **implements** a gate $U$ when, for every tuple $o$ of measurement outcomes, its branch map $K_o$ (the product, in circuit order, of the projectors selected by $o$ and of the gates applied on $o$) satisfies
--   $$K_o\big(|\mathrm{anc}_{\mathrm{in}}\rangle\otimes|\psi\rangle\big)=c_o\,\big(|\mathrm{anc}_{\mathrm{out}}\rangle\otimes U|\psi\rangle\big)\qquad\text{for every data state }|\psi\rangle,$$
--   with a complex number $c_o\neq 0$ that depends on $o$ but not on $|\psi\rangle$.
--
--   These are the objects in which Propositions 1–3 of the paper are stated: in every branch, after the corrections, the ancillas are in a fixed output state and the data qubits have undergone $U$.
--
--   **Formalization Note** The Pauli matrices are the published Physlib matrices $\sigma_1,\sigma_2,\sigma_3$. The scalar $c_o$ absorbs the global phase (ignored by the paper, App. G) and the branch amplitude (post-measurement states are not renormalized); $c_o\neq0$ says that every branch occurs and excludes the zero map.
-- source:
--   arXiv:2604.19481v1, Eq. (1) p. 14 (H state); Fig. 8 caption p. 21 (measurement and conditioned-gate conventions); App. G p. 108 (global phases ignored)

import Mathlib
import Definitions.hex_63.hex_d7.Def_Physlib_Relativity_PauliMatrices_Basic

/-!
Single-qubit gates, states, Pauli measurements and the notion "a measurement circuit implements a
gate", as used in Tripier et al., *Fault-Tolerant Quantum Computing with Trapped Ions: The Walking
Cat Architecture*, arXiv:2604.19481v1, Eq. (1) p. 14, Fig. 8 and Sec. VII D pp. 20-21, App. G p. 108.
-/

namespace WalkingCat

open Matrix

/-- Pauli `X = [[0, 1], [1, 0]]` (the published Physlib Pauli matrix `σ1`). -/
noncomputable def pauliX : Matrix (Fin 2) (Fin 2) ℂ := PauliMatrix.pauliMatrix (Sum.inr 0)

/-- Pauli `Y = [[0, -i], [i, 0]]` (the published Physlib Pauli matrix `σ2`). -/
noncomputable def pauliY : Matrix (Fin 2) (Fin 2) ℂ := PauliMatrix.pauliMatrix (Sum.inr 1)

/-- Pauli `Z = diag(1, -1)` (the published Physlib Pauli matrix `σ3`). -/
noncomputable def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := PauliMatrix.pauliMatrix (Sum.inr 2)

/-- The phase gate `S = diag(1, i)`. -/
noncomputable def gateS : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, Complex.I]

/-- The gate `T = diag(1, e^{iπ/4})`; its adjoint `gateTᴴ` is `T† = diag(1, e^{-iπ/4})`. -/
noncomputable def gateT : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![1, Complex.exp ((Real.pi : ℂ) / 4 * Complex.I)]

/-- The H state `|H⟩ = cos(π/8)|0⟩ + sin(π/8)|1⟩` (arXiv:2604.19481v1, Eq. (1), p. 14). -/
noncomputable def ketH : Fin 2 → ℂ := ![(Real.cos (Real.pi / 8) : ℂ), (Real.sin (Real.pi / 8) : ℂ)]

/-- The state `|+⟩ = (|0⟩ + |1⟩)/√2`. -/
noncomputable def ketPlus : Fin 2 → ℂ := ![((Real.sqrt 2)⁻¹ : ℂ), ((Real.sqrt 2)⁻¹ : ℂ)]

/-- The computational basis state `|0⟩`. -/
def ketZero : Fin 2 → ℂ := ![1, 0]

/-- The tensor product `u ⊗ v` of two state vectors, indexed by pairs (first factor first). -/
def tensorVec {α β : Type*} (u : α → ℂ) (v : β → ℂ) : α × β → ℂ := fun p => u p.1 * v p.2

/-- The projector onto the outcome `o` of the measurement of a Pauli observable `P`
(`P` Hermitian with `P² = 1`): `(I + P)/2` for the trivial outcome `o = false` (eigenvalue `+1`)
and `(I - P)/2` for the non-trivial outcome `o = true` (eigenvalue `-1`). -/
noncomputable def measProj {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℂ) (o : Bool) :
    Matrix ι ι ℂ :=
  (1 / 2 : ℂ) • (1 + (if o then (-1 : ℂ) else 1) • P)

/-- A Clifford gate conditioned on a measurement outcome (a thick line in Fig. 8): `U` if the
outcome `o` is non-trivial (`o = true`, eigenvalue `-1`), the identity otherwise. -/
def ifNontrivial {ι : Type*} [Fintype ι] [DecidableEq ι] (o : Bool) (U : Matrix ι ι ℂ) :
    Matrix ι ι ℂ :=
  if o then U else 1

/-- A measurement-based circuit **implements** the gate `U`: the circuit acts on ancilla
qubits (index type `A`) prepared in `ancIn` together with data qubits (index type `Q`); for every
tuple of measurement outcomes `o`, its branch map `K o` (projectors and conditioned Cliffords
composed in circuit order) sends `ancIn ⊗ ψ` to `c · (ancOut ⊗ Uψ)` for every data state `ψ`,
with one nonzero scalar `c` that depends on `o` but not on `ψ` (global phases and the branch
amplitude are ignored, App. G p. 108; `c ≠ 0` says that every branch occurs). -/
def Implements {O A Q : Type*} [Fintype A] [Fintype Q] (K : O → Matrix (A × Q) (A × Q) ℂ)
    (ancIn ancOut : A → ℂ) (U : Matrix Q Q ℂ) : Prop :=
  ∀ o : O, ∃ c : ℂ, c ≠ 0 ∧
    ∀ ψ : Q → ℂ, K o *ᵥ tensorVec ancIn ψ = c • tensorVec ancOut (U *ᵥ ψ)

end WalkingCat



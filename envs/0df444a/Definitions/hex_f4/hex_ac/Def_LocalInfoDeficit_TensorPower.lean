-- Prove2me | Definitions.hex_f4.hex_ac.Def_LocalInfoDeficit_TensorPower
-- name    : LocalInfoDeficit_TensorPower
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:07:34.709702+00:00
-- url     : https://prove2.me/theorems/f4ac4064-3a92-549b-afe3-bff6be4f647b
-- title:
--   Tensor powers $\rho^{\otimes n}$ and local pure ancillas $\rho\otimes|0\dots0\rangle\langle0\dots0|$
-- statement:
--   The state $\rho^{\otimes n}$ of $n$ copies lives on the configuration with subsystems $(j,i)$, $j\in J$, $i<n$, where copy $(j,i)$ has dimension $d_j$ and is held by the holder of $j$. Its entries are $(\rho^{\otimes n})_{xy}=\prod_i\rho_{x(\cdot,i)\,y(\cdot,i)}$. The regularized localisable information is $I_l^\infty(\rho)=\lim_nI_l(\rho^{\otimes n})/n$ (eq. (14)).
--
--   Adding $k$ **local pure qubits** at a party $X$ gives the configuration with $k$ more subsystems of dimension $2$, all held by $X$, and the state $\rho\otimes|0\dots0\rangle\langle0\dots0|$.
-- source:
--   M. Horodecki, P. Horodecki, R. Horodecki, J. Oppenheim, A. Sen(De), U. Sen, B. Synak, Local versus non-local information in quantum information theory: formalism and phenomena, arXiv:quant-ph/0410090v1, Section IV D, eqs. (14)-(15), and IV E, p. 10; Theorem 4, p. 24

import Mathlib
import Definitions.hex_1c.hex_bd.Def_LocalInfoDeficit_Config

open Matrix

namespace LocalInfoDeficit

/-!
# Tensor powers and local pure ancillas

arXiv:quant-ph/0410090v1, Section IV D, eqs. (14)-(15) (p. 10), Section IV E (p. 10) and
Theorem 4 (p. 24).

* `n` copies of a configuration: the subsystems are `J × Fin n`, copy `(j, i)` has dimension
  `d j` (`tpowDim`) and is held by `own j` (`tpowOwn`); `tpow ρ n = ρ^{⊗n}`,
  `(ρ^{⊗n})_{x y} = Π_i ρ_{x(·,i) y(·,i)}`. The regularized localisable information is
  `Il∞(ρ) = lim_n Il(ρ^{⊗n})/n` (eq. (14)).
* `k` local pure qubits at party `X`: the subsystems are `J ⊕ Fin k`, the new ones of dimension
  `2` (`ancDim`) and held by `X` (`ancOwn`); `withAnc ρ k = ρ ⊗ |0…0⟩⟨0…0|`.
-/

variable {J : Type} [Fintype J] [DecidableEq J] {P : Type}

/-- Dimensions of the `n`-copy configuration. -/
def tpowDim (d : J → ℕ) (n : ℕ) : J × Fin n → ℕ := fun p => d p.1

/-- Allocation of the `n`-copy configuration: copy `(j, i)` is held by the holder of `j`. -/
def tpowOwn (own : J → P) (n : ℕ) : J × Fin n → P := fun p => own p.1

/-- The tensor power `ρ^{⊗n}`. -/
def tpow {d : J → ℕ} (ρ : Matrix (Sp d) (Sp d) ℂ) (n : ℕ) :
    Matrix (Sp (tpowDim d n)) (Sp (tpowDim d n)) ℂ :=
  Matrix.of fun x y => ∏ i : Fin n, ρ (fun j => x (j, i)) (fun j => y (j, i))

/-- Dimensions after adding `k` qubits. -/
def ancDim (d : J → ℕ) (k : ℕ) : J ⊕ Fin k → ℕ := Sum.elim d (fun _ => 2)

/-- Allocation after adding `k` qubits held by party `X`. -/
def ancOwn (own : J → P) (X : P) (k : ℕ) : J ⊕ Fin k → P := Sum.elim own (fun _ => X)

/-- `ρ ⊗ |0…0⟩⟨0…0|`: the state with `k` added qubits in the pure state `|0⟩`. -/
def withAnc {d : J → ℕ} (ρ : Matrix (Sp d) (Sp d) ℂ) (k : ℕ) :
    Matrix (Sp (ancDim d k)) (Sp (ancDim d k)) ℂ :=
  Matrix.of fun x y =>
    if (∀ i : Fin k, ((x (Sum.inr i) : ℕ) = 0)) ∧ (∀ i : Fin k, ((y (Sum.inr i) : ℕ) = 0))
    then ρ (fun j => x (Sum.inl j)) (fun j => y (Sum.inl j)) else 0

end LocalInfoDeficit



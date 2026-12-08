-- Prove2me | Definitions.hex_67.hex_13.Def_PbitQKD_Twisting
-- name    : PbitQKD_Twisting
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:06:39.516811+00:00
-- url     : https://prove2.me/theorems/6713c391-30bd-5827-8e61-7247d03971ef
-- title:
--   Twisting operators $U=\sum_{ij}|ij\rangle\langle ij|_{AB}\otimes U_{ij}$, pdits, tensor powers and the dephasing of the key registers
-- statement:
--   One site carries the key registers $A,B\cong\mathbb C^d$ and a shield $A'B'$ with any finite basis $K$; operators on a site are indexed by $(a,b,k)$.
--
--   - $\operatorname{twist}(U_{\cdot})=\sum_{ij}|ij\rangle\langle ij|_{AB}\otimes U_{ij}$, block diagonal in the computational basis of $AB$ (Eq. (2), p. 2).
--   - $U$ is a **twisting operator** if $U=\operatorname{twist}(U_{\cdot})$ with every $U_{ij}$ unitary.
--   - $\Phi_d=|\Phi_d\rangle\langle\Phi_d|$ with $|\Phi_d\rangle=d^{-1/2}\sum_i|i\rangle_A|i\rangle_B$, and the **pdit** $\gamma_d^U=U(\Phi_{d,AB}\otimes\rho_{A'B'})U^\dagger$ (Eq. (1), p. 2).
--   - $X^{\otimes n}$: the $n$-fold tensor power, $(X^{\otimes n})_{x,y}=\prod_k X_{x_k,y_k}$.
--   - $\Delta$: the computational-basis measurement (dephasing) of all key registers $A_kB_k$ of $n$ sites (p. 8, steps (3')-(4')): it keeps the entries whose row and column agree on every $A_kB_k$ and erases the others.
-- source:
--   Horodecki, Horodecki, Horodecki, Leung, Oppenheim, arXiv:quant-ph/0608195v4, Eqs. (1)-(2), p. 2; Sec. II-D, p. 8

import Mathlib

/-!
# Twisting operators, tensor powers and the computational-basis dephasing of `AB`

K. Horodecki, M. Horodecki, P. Horodecki, D. Leung, J. Oppenheim, *Quantum key distribution based on
private states: unconditional security over untrusted channels with zero quantum capacity*,
arXiv:quant-ph/0608195v4, p. 2, Eqs. (1)-(2) (the twisting operator), and p. 8, Sec. II-D (the
computational basis measurement of the key systems `AB` on `n` sites).

One site carries the key registers `A`, `B` (each `ℂ^d`, basis `Fin d`) and the shield `A'B'` (any
finite basis `K`). Operators on one site are matrices indexed by `(Fin d × Fin d) × K`, i.e. in the
register order `A B (A'B')` of the paper's `|ij⟩⟨ij|_{AB} ⊗ U_{ij A'B'}`. Operators on `n` sites are
indexed by `Fin n → (Fin d × Fin d) × K`.
-/

noncomputable section

open Matrix

namespace PbitQKD

/-- The operator `U = Σ_{ij} |ij⟩⟨ij|_{AB} ⊗ U_{ij, A'B'}` of Eq. (2), p. 2, built from the family
`Uf (i, j) = U_{ij}` of operators on the shield `A'B'`: it is block diagonal in the computational basis
of `AB`, with block `Uf (i, j)` at `|ij⟩`. -/
def twist {d : ℕ} {K : Type} (Uf : Fin d × Fin d → Matrix K K ℂ) :
    Matrix ((Fin d × Fin d) × K) ((Fin d × Fin d) × K) ℂ :=
  fun x y => if x.1 = y.1 then Uf x.1 x.2 y.2 else 0

/-- `U` is a twisting operator (Eq. (2), p. 2): `U = Σ_{ij} |ij⟩⟨ij|_{AB} ⊗ U_{ij}` with every
`U_{ij}` unitary on `A'B'`. -/
def IsTwisting {d : ℕ} {K : Type} [Fintype K] [DecidableEq K]
    (U : Matrix ((Fin d × Fin d) × K) ((Fin d × Fin d) × K) ℂ) : Prop :=
  ∃ Uf : Fin d × Fin d → Matrix K K ℂ, (∀ ij, Uf ij ∈ Matrix.unitaryGroup K ℂ) ∧ U = twist Uf

/-- The maximally entangled state `Φ_d = |Φ_d⟩⟨Φ_d|` on `AB`, `|Φ_d⟩ = (1/√d) Σ_i |i⟩_A|i⟩_B`
(p. 2): `(Φ_d)_{(a,b),(a',b')} = 1/d` if `a = b` and `a' = b'`, and `0` otherwise. -/
def maxEnt (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  fun x y => if x.1 = x.2 ∧ y.1 = y.2 then (1 / (d : ℂ)) else 0

open scoped Kronecker in
/-- The pdit (private state) of Eq. (1), p. 2: `γ_d^U = U(Φ_{d,AB} ⊗ ρ_{A'B'})U†` for a twisting
operator `U` and a state `ρ_{A'B'}` of the shield. -/
def pdit {d : ℕ} {K : Type} [Fintype K] (U : Matrix ((Fin d × Fin d) × K) ((Fin d × Fin d) × K) ℂ)
    (rho : Matrix K K ℂ) : Matrix ((Fin d × Fin d) × K) ((Fin d × Fin d) × K) ℂ :=
  U * (maxEnt d ⊗ₖ rho) * Uᴴ

/-- The `n`-fold tensor power `X^{⊗n}` of a one-site operator, on `n` sites:
`(X^{⊗n})_{x,y} = Π_k X_{x_k, y_k}`. -/
def tensorPow {ι : Type} (X : Matrix ι ι ℂ) (n : ℕ) : Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  fun x y => ∏ k, X (x k) (y k)

/-- The computational-basis measurement (dephasing) of all key registers `A_k B_k` of `n` sites
(p. 8, steps (3')-(4')): the non-selective measurement of every `A_k B_k` in the basis `|ij⟩`. It keeps
the matrix entries whose row and column agree on every `A_k B_k` and erases the others; the shields
`A'_k B'_k` are not measured. -/
def dephaseAB {d n : ℕ} {K : Type}
    (X : Matrix (Fin n → (Fin d × Fin d) × K) (Fin n → (Fin d × Fin d) × K) ℂ) :
    Matrix (Fin n → (Fin d × Fin d) × K) (Fin n → (Fin d × Fin d) × K) ℂ :=
  fun x y => if (∀ k, (x k).1 = (y k).1) then X x y else 0

end PbitQKD



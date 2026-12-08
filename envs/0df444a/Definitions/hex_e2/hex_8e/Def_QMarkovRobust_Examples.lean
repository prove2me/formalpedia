-- Prove2me | Definitions.hex_e2.hex_8e.Def_QMarkovRobust_Examples
-- name    : QMarkovRobust_Examples
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:33:30.721677+00:00
-- url     : https://prove2.me/theorems/e28ec10f-7507-55e2-b7b4-b49519333779
-- title:
--   The states of Examples 6 and 8, POVM outcome laws and classical conditional entropies
-- statement:
--   - $|\phi_x\rangle=\sqrt{1-x^2}\,|0\rangle+x|1\rangle$ and the three-qubit vector (Eq. (66)) $|\psi(x)\rangle_{ABC}=\tfrac1{\sqrt2}(|\phi_x\rangle|0\rangle|\phi_x\rangle+|\phi_{-x}\rangle|1\rangle|\phi_{-x}\rangle)$.
--   - The state of Eq. (77), $\rho_{ABC}=\sum_jp_j|j\rangle\langle j|_A\otimes|\psi_j\rangle\langle\psi_j|_B\otimes|j\rangle\langle j|_C$, with $A=C=\mathbb C^J$ and $|j\rangle$ the standard basis.
--   - For a POVM $(M_k)_{k<m}$ on $B$, the joint law of the label $j$ and the outcome $k$: $P(j,k)=p_j\langle\psi_j|M_k|\psi_j\rangle$.
--   - The POVM $M_k=V^\dagger P_kV$ on $B$ induced by an isometric embedding $V:B\hookrightarrow\bigoplus_{k<m}B_k$ with block projections $P_k$ (proof of Theorem 2, Eqs. (37)-(38)).
--   - Classical conditional entropies in bits of a joint law $P$ on $U\times V$: $H(U|V)=H(UV)-H(V)$ and $H(V|U)=H(UV)-H(U)$.
-- source:
--   B. Ibinson, N. Linden, A. Winter, Robustness of quantum Markov chains, arXiv:quant-ph/0611057v1, Section VI, pp. 11-13, Eqs. (66), (77)-(80)

import Mathlib
import Definitions.hex_8d.hex_b6.Def_QMarkovRobust_Basic
import Definitions.hex_40.hex_4b.Def_QMarkovRobust_Classical

/-!
# The example states of Section VI (Examples 6 and 8)

Ibinson, Linden, Winter, arXiv:quant-ph/0611057v1, Section VI, pp. 11-13.
-/

noncomputable section

open scoped Matrix ComplexOrder Kronecker

namespace QMarkovRobust

/-- `|ϕ_x⟩ = √(1 − x²) |0⟩ + x |1⟩` (Example 6, PDF p. 11). -/
def phiVec (x : ℝ) : Fin 2 → ℂ := ![(Real.sqrt (1 - x ^ 2) : ℂ), (x : ℂ)]

/-- **Eq. (66)**: the three-qubit vector
`|ψ(x)⟩_ABC = (|ϕ_x⟩_A |0⟩_B |ϕ_x⟩_C + |ϕ_{−x}⟩_A |1⟩_B |ϕ_{−x}⟩_C) / √2`. -/
def psiEx6 (x : ℝ) : Fin 2 × Fin 2 × Fin 2 → ℂ :=
  fun w => (1 / Real.sqrt 2 : ℂ) *
    (if w.2.1 = 0 then phiVec x w.1 * phiVec x w.2.2 else phiVec (-x) w.1 * phiVec (-x) w.2.2)

/-- **Eq. (77)**: `ρ_ABC = Σ_j p_j |j⟩⟨j|_A ⊗ |ψ_j⟩⟨ψ_j|_B ⊗ |j⟩⟨j|_C` with `A = C = ℂ^J` and
orthonormal `|j⟩` the standard basis. -/
def ex8State {J B : Type} [Fintype J] [DecidableEq J] [Fintype B]
    (p : J → ℝ) (ψ : J → B → ℂ) : Matrix (J × B × J) (J × B × J) ℂ :=
  ∑ j, (p j : ℂ) • (Matrix.single j j (1 : ℂ) ⊗ₖ (pureState (ψ j) ⊗ₖ Matrix.single j j (1 : ℂ)))

/-- The classical joint law of `A` (the label `j`) and the outcome `K = k` of the POVM `(M_k)` on
`B` for the ensemble of Eq. (77): `P(j, k) = p_j ⟨ψ_j| M_k |ψ_j⟩`. -/
def povmLaw {J B : Type} [Fintype B] {m : ℕ} (p : J → ℝ) (ψ : J → B → ℂ)
    (M : Fin m → Matrix B B ℂ) : J × Fin m → ℝ :=
  fun w => p w.1 * (star (ψ w.1) ⬝ᵥ (M w.2 *ᵥ ψ w.1)).re

/-- The POVM `M_k = V† P_k V` on `B` induced by an isometric embedding `V : B ↪ ⊕_{k<m} B_k` with
block projections `P_k` (proof of Theorem 2, Eqs. (37)-(38), PDF p. 7): `M_k = V_k† V_k`, where
`V_k` is the `B_k` block of rows of `V`. -/
def inducedPOVM {B : Type} {m : ℕ} {β : Fin m → Type} [∀ k, Fintype (β k)]
    (V : Matrix (Σ k, β k) B ℂ) (k : Fin m) : Matrix B B ℂ :=
  (V.submatrix (Sigma.mk k) id)ᴴ * V.submatrix (Sigma.mk k) id

/-- Classical conditional entropy in bits of the first variable given the second,
`H(U|V) = H(UV) − H(V)`, for a joint law `P` on `U × V`. -/
def condEntFst {U V : Type} [Fintype U] [Fintype V] (P : U × V → ℝ) : ℝ :=
  shannon P - shannon (fun v => ∑ u, P (u, v))

/-- Classical conditional entropy in bits of the second variable given the first,
`H(V|U) = H(UV) − H(U)`, for a joint law `P` on `U × V`. -/
def condEntSnd {U V : Type} [Fintype U] [Fintype V] (P : U × V → ℝ) : ℝ :=
  shannon P - shannon (fun u => ∑ v, P (u, v))

end QMarkovRobust



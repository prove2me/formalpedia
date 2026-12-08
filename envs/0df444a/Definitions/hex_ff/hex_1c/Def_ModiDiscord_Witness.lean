-- Prove2me | Definitions.hex_ff.hex_1c.Def_ModiDiscord_Witness
-- name    : ModiDiscord_Witness
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:22:30.654587+00:00
-- url     : https://prove2.me/theorems/ff1c66dd-482f-50f6-b1c0-6e9858879559
-- title:
--   The four-copy witness $W=\frac12(X_A+X_A^\dagger)\otimes(V_B^{13}V_B^{24}-V_B^{12}V_B^{34})$ (83), the observables $G_\mu$ (85) and $\rho_{A|\mu}=\mathrm{tr}_B(\rho_{AB}G_\mu)$
-- statement:
--   Four copies of $\rho_{AB}$ are the published `MadhokDiscord.tensorPow ρ 4`, an operator on $A^{\otimes4}\otimes B^{\otimes4}$ (the reindexing $(A\otimes B)^{\otimes4}\cong A^{\otimes4}\otimes B^{\otimes4}$, copies $0,\dots,3$).
--
--   * **Permutation operators** of four copies: the content of copy $i$ moves to copy $\sigma(i)$.
--   * **The witness** (Eq. (83)) $W=\frac12(X_A+X_A^\dagger)\otimes(V_B^{13}V_B^{24}-V_B^{12}V_B^{34})$, $X_A$ the cyclic permutation $(1234)$ of the $A$ copies, $V_B^{ij}$ the swap of $B$ copies $i,j$.
--   * **Observables** (Eq. (85)), indexed by $\mu=(m,n)$ for a linear order of the labels of $B$: $G_{(m,m)}=|m\rangle\langle m|$; for $m<n$, $G_{(m,n)}=G^+_{mn}=\frac1{\sqrt2}(|m\rangle\langle n|+|n\rangle\langle m|)$ and $G_{(n,m)}=G^-_{mn}=\frac1{i\sqrt2}(|m\rangle\langle n|-|n\rangle\langle m|)$.
--   * $\rho_{A|\mu}=\mathrm{tr}_B(\rho_{AB}(\mathbb 1\otimes G_\mu))$.
--
--   **Formalization Note** The labelling of the $d_B^2$ observables by pairs needs an order on the labels of $B$; every finite set has one, and the set $\{G_\mu\}$ is the one of Eq. (85).
-- source:
--   Modi, Brodutch, Cable, Paterek, Vedral, The classical-quantum boundary for correlations: discord and related measures, arXiv:1112.6238v3, Sec. IV.D.3, Eqs. (83), (85), p. 29

import Definitions.hex_95.hex_f3.Def_ModiDiscord_Discord
import Definitions.hex_b5.hex_b9.Def_MadhokDiscord_Basic

open scoped ComplexConjugate Kronecker Matrix

namespace ModiDiscord

/-!
# The four-copy discord witness of Yu et al.

Modi et al., arXiv:1112.6238v3, Sec. IV.D.3, Eqs. (83)-(86), p. 29. Four copies of `ρ_AB` are the
published `MadhokDiscord.tensorPow ρ 4`, a matrix on `(Fin 4 → A) × (Fin 4 → B)`: the four `A`
copies first, then the four `B` copies (the reindexing `(A ⊗ B)^{⊗4} ≅ A^{⊗4} ⊗ B^{⊗4}`).
-/

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- The **permutation operator** of four copies of a system: the content of copy `i` is moved to
copy `σ i`, `P_σ |z_0 z_1 z_2 z_3⟩ = |z_{σ⁻¹ 0} … z_{σ⁻¹ 3}⟩`. -/
def permOp {Z : Type} [DecidableEq Z] (σ : Equiv.Perm (Fin 4)) : Matrix (Fin 4 → Z) (Fin 4 → Z) ℂ :=
  Matrix.of fun x y => if ∀ i, x (σ i) = y i then 1 else 0

/-- **The witness** `W = ½ (X_A + X_A†) ⊗ (V_B^{13} V_B^{24} − V_B^{12} V_B^{34})`, Eq. (83): `X_A` the
cyclic permutation of the four `A` copies with cycle `(1234)` (`finRotate 4`, copies `0,…,3`),
`V_B^{ij}` the swap of `B` copies `i` and `j`. -/
noncomputable def witnessW : Matrix ((Fin 4 → A) × (Fin 4 → B)) ((Fin 4 → A) × (Fin 4 → B)) ℂ :=
  (1 / 2 : ℂ) • ((permOp (finRotate 4) + (permOp (finRotate 4))ᴴ) ⊗ₖ
    (permOp (Equiv.swap 0 2) * permOp (Equiv.swap 1 3) -
      permOp (Equiv.swap 0 1) * permOp (Equiv.swap 2 3)))

/-- **The observables `G_μ`** of Eq. (85) for party `B`, indexed by `μ = (m, n) ∈ B × B` for a
linear order of the labels: `G_{(m,m)} = |m⟩⟨m|`; `G_{(m,n)} = G⁺_{mn} = (|m⟩⟨n| + |n⟩⟨m|)/√2`
for `m < n`; `G_{(n,m)} = G⁻_{mn} = (|m⟩⟨n| − |n⟩⟨m|)/(i√2)` for `m < n`. -/
noncomputable def gBasis [LinearOrder B] (μ : B × B) : Matrix B B ℂ :=
  if μ.1 = μ.2 then Matrix.single μ.1 μ.1 1
  else if μ.1 < μ.2 then
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (Matrix.single μ.1 μ.2 1 + Matrix.single μ.2 μ.1 1)
  else (Complex.I * ((Real.sqrt 2 : ℝ) : ℂ))⁻¹ •
    (Matrix.single μ.2 μ.1 1 - Matrix.single μ.1 μ.2 1)

/-- `ρ_{A|μ} = tr_B(ρ_AB G_μ)` (p. 29), with `G_μ` acting as `1_A ⊗ G_μ`. -/
noncomputable def condOpA [LinearOrder B] (ρ : Matrix (A × B) (A × B) ℂ) (μ : B × B) :
    Matrix A A ℂ :=
  QAlgorithms.traceRight (ρ * ((1 : Matrix A A ℂ) ⊗ₖ gBasis μ))

end ModiDiscord



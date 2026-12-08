-- Prove2me | Definitions.hex_58.hex_48.Def_Werner2Copy_QV
-- name    : Werner2Copy_QV
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:11:59.71902+00:00
-- url     : https://prove2.me/theorems/5848cf5b-1e5e-5a7f-ac5f-60386a5c3d45
-- title:
--   $U_V$, the restricted projection $\mathcal Q_V$, its first variation $D\mathcal Q_V[W]$ and the HS inner product on $\mathbb C^2\vee\mathbb C^2$
-- statement:
--   For $V\in\mathcal K$, $U_V:\mathbb C^2\to(\mathbb C^d)^{\otimes2}$ is the linear map with $U_V|i\rangle=|\mathrm{vec}\,V_i\rangle$, so $U_V^*U_W=(\mathrm{Tr}(V_i^*W_j))_{i,j}$. With $Q=\Pi_A^{(13)}\otimes\Pi_A^{(24)}$,
--
--   $$
--   \mathcal Q_V=Q(U_V\otimes U_V)|_{\mathbb C^2\vee\mathbb C^2},\qquad D\mathcal Q_V[W]=Q(U_W\otimes U_V+U_V\otimes U_W)|_{\mathbb C^2\vee\mathbb C^2},
--   $$
--
--   operators from the symmetric subspace $\mathbb C^2\vee\mathbb C^2$ to $(\mathbb C^d)^{\otimes4}$. Their Hilbert–Schmidt inner product is $\langle A,B\rangle_{HS}=\mathrm{Tr}(A^*B)=\sum_\xi\langle A\xi,B\xi\rangle$ over the orthonormal basis $\xi_{11}=|11\rangle$, $\xi_{12}=(|12\rangle+|21\rangle)/\sqrt2$, $\xi_{22}=|22\rangle$ of $\mathbb C^2\vee\mathbb C^2$, and $\|A\|_{HS}^2=\langle A,A\rangle_{HS}$.
--
--   **Formalization Note** $U_V$ is the $d^2\times2$ matrix $(U_V)_{(a,b),i}=(V_i)_{ab}$ and $U_V\otimes U_W$ the Kronecker product (rows indexed by the $12$ factor first). $\mathcal Q_V$ and $D\mathcal Q_V[W]$ are written on all of $\mathbb C^2\otimes\mathbb C^2$; the restriction to $\mathbb C^2\vee\mathbb C^2$ enters through `hsInnerSym` / `hsNormSqSym`, which only evaluate them on the basis above (the HS inner product of the restrictions does not depend on the orthonormal basis). $D\mathcal Q_V[W]$ is defined algebraically, as in the paper's first display of Section 3.3.
-- source:
--   Fu, Gao, Park, A solution to 2-copy distillability of Werner states, arXiv:2607.21367v3, Section 3.2, p. 9; Section 3.3, Eq. (16), p. 10

import Mathlib
import Definitions.hex_d3.hex_40.Def_WernerTwoCopy_Inner
import Definitions.hex_f3.hex_ed.Def_Werner2Copy_FourFactor
import Definitions.hex_60.hex_b4.Def_Werner2Copy_K

open Matrix
open scoped ComplexOrder

namespace Werner2Copy

/-!
# `U_V`, the restricted projection `Q_V`, its first variation `DQ_V[W]`, and the Hilbert–Schmidt
# inner product of operators on `C² ∨ C²`

arXiv:2607.21367v3, Sections 3.2-3.3, pp. 9-10. `U_V : C² → (C^d)^{⊗2}`, `U_V |i⟩ = |vec V_i⟩`, is the
`d² × 2` matrix with entries `(U_V)_{(a,b), i} = (V_i)_{ab}`; hence `U_V* U_W` is the Gram matrix
`(Tr(V_i* W_j))_{ij}`. `U_V ⊗ U_W` is the Kronecker product, whose rows are indexed
`((i1,i2),(i3,i4))` (the `12` factor first) and columns `(a, b) ∈ Fin 2 × Fin 2`.
`Q_V = Q (U_V ⊗ U_V)|_{C²∨C²}` and `DQ_V[W] = Q (U_W ⊗ U_V + U_V ⊗ U_W)|_{C²∨C²}`; below they are
written on all of `C² ⊗ C²`, and the restriction to the symmetric subspace `C² ∨ C²` enters through the
Hilbert–Schmidt inner product, which is computed over the orthonormal basis
`ξ11 = |11⟩, ξ12 = (|12⟩ + |21⟩)/√2, ξ22 = |22⟩` of `C² ∨ C²` used in the paper's proof
(`⟨A, B⟩_HS = Tr(A* B) = Σ_ξ ⟨Aξ, Bξ⟩`, independent of the orthonormal basis).
In `Fin 2` the paper's `|1⟩, |2⟩` are `0, 1`.
-/

/-- `U_V : C² → (C^d)^{⊗2}`, `U_V |i⟩ = |vec V_i⟩`, as a `d² × 2` matrix. -/
def UV {d : ℕ} (V : KSp d) : Matrix (Fin d × Fin d) (Fin 2) ℂ := fun p i => V i p.1 p.2

/-- The orthonormal basis `ξ11 = |11⟩, ξ12 = (|12⟩ + |21⟩)/√2, ξ22 = |22⟩` of `C² ∨ C²`. -/
noncomputable def symBasis : Fin 3 → (Fin 2 × Fin 2 → ℂ) :=
  ![fun p => if p = (0, 0) then 1 else 0,
    fun p => if p = (0, 1) ∨ p = (1, 0) then ((Real.sqrt 2 : ℂ))⁻¹ else 0,
    fun p => if p = (1, 1) then 1 else 0]

/-- Hilbert–Schmidt inner product `⟨A, B⟩_HS = Tr(A* B)` of the restrictions of
`A, B : C² ⊗ C² → (C^d)^{⊗4}` to `C² ∨ C²`, computed as `Σ_ξ ⟨Aξ, Bξ⟩` over the orthonormal basis
`symBasis`. -/
noncomputable def hsInnerSym {d : ℕ} (A B : (Fin 2 × Fin 2 → ℂ) → V4 d) : ℂ :=
  ∑ k, star (A (symBasis k)) ⬝ᵥ B (symBasis k)

/-- `‖A‖_HS² = Σ_ξ ‖Aξ‖²` (`‖x‖² = Σ |x_i|²`, `WernerTwoCopy.vecNormSq`) for the restriction of `A` to `C² ∨ C²` (basis `symBasis`). -/
noncomputable def hsNormSqSym {d : ℕ} (A : (Fin 2 × Fin 2 → ℂ) → V4 d) : ℝ :=
  ∑ k, WernerTwoCopy.vecNormSq (A (symBasis k))

/-- `Q_V = Q (U_V ⊗ U_V)` (restricted to `C² ∨ C²` through `hsInnerSym`, `hsNormSqSym`), for every
`V ∈ K` (p. 9). -/
noncomputable def QV {d : ℕ} (V : KSp d) : (Fin 2 × Fin 2 → ℂ) → V4 d :=
  fun ξ => Qproj (Matrix.kronecker (UV V) (UV V) *ᵥ ξ)

/-- `DQ_V[W] = Q (U_W ⊗ U_V + U_V ⊗ U_W)` (restricted to `C² ∨ C²`), Eq. (16), p. 10. -/
noncomputable def DQ {d : ℕ} (V W : KSp d) : (Fin 2 × Fin 2 → ℂ) → V4 d :=
  fun ξ => Qproj ((Matrix.kronecker (UV W) (UV V) + Matrix.kronecker (UV V) (UV W)) *ᵥ ξ)

end Werner2Copy



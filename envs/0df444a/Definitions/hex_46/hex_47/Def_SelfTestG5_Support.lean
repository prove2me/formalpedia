-- Prove2me | Definitions.hex_46.hex_47.Def_SelfTestG5_Support
-- name    : SelfTestG5_Support
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-09T03:37:51.494777+00:00
-- url     : https://prove2.me/theorems/464735e1-5a3d-5446-bcfa-e276e470ef4c
-- title:
--   Reduced-state supports, compressed effects, the block coordinates $(\mathbb C^4\otimes K)\oplus L$ and the conclusion of Lemma C.1
-- statement:
--   The local reduced-state support is the range of the reduced density operator; $s$ is its support projection (an orthogonal projection with the same range). A local identification of the support with $(\mathbb C^4\otimes K)\oplus L$ is an operator $C$ that is unitary from the support onto $(\mathbb C^4\otimes K)\oplus L$ and zero on its complement ($CC^\dagger=I$, $C^\dagger C=s$). On $(\mathbb C^4\otimes K)\oplus L$: the coordinate projection onto $e_i\otimes K$ ($i<4$) or onto $L$ ($i=4$); for a $5\times5$ matrix $X$ the block operator $(X|_{\mathbb C^4}\otimes I_K)\oplus X_{44}I_L$; the vector $\sum_{i=0}^3|ii\rangle\eta+\phi$ of (C.3); the pair coordinates of a pair acting on $wK\oplus L$ ($w\otimes\xi\mapsto\xi$, low space fixed); the block $\begin{pmatrix}0&U\\U^\dagger&0\end{pmatrix}$ on $K\oplus L$.
--
--   The conclusion of Lemma C.1 for given compressed effects (effects $M$ replaced by $sMs$), purification $\Omega$, identifications $C_A$, $C_B$ and components $\eta$, $\phi$: $P_i$ and $Q_i$ are the coordinate projections, $(C_A\otimes C_B\otimes I)\Omega=\sum_{i=0}^3|ii\rangle\eta+\phi$, and Alice's effects at questions $0,1$ and at outcomes $0,1$ of questions $2,3$ are $(A^\star_{xa}|_{\mathbb C^4}\otimes I_{K_A})\oplus(A^\star_{xa})_{44}I_{L_A}$: the Table 1 projection tensored with the residual identity when $u_{xa}$ lies in the first four coordinates, the projection onto $L_A$ for the remaining effects $A_{04}$, $A_{10}$.
--
--   **Formalization Note** Compressed effects are kept as matrices $sMs$ on the whole device space (zero off the support). $K$, $L$ are $\mathbb C^{k}$, $\mathbb C^{l}$.
-- source:
--   R. Chen, Robust self-testing of nonmaximal entanglement from a reduced inner product game, arXiv:2609.24349v1, Section 2, p. 3; Appendix C.1–C.3, Lemma C.1, Eqs. (C.1), (C.3), (C.9)–(C.11), pp. 24–27

import Mathlib
import Definitions.hex_ad.hex_47.Def_SelfTestG5_Game
import Definitions.hex_fa.hex_47.Def_SelfTestG5_Circuit
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace

/-!
# Reduced-state supports, compressed effects and the block coordinates of Appendix C

R. Chen, arXiv:2609.24349v1, Section 2 (p. 3: "the local reduced-state support is the range of the
corresponding reduced density operator"), Appendix C.1–C.3, Lemma C.1, Eq. (C.3), Lemma C.2,
Eqs. (C.9)–(C.11) (pp. 24–27).

* `IsSupportProj s ρ`: `s` is the orthogonal projection onto the range of `ρ`.
* `reducedA ρ = Tr_B ρ`, `reducedB ρ = Tr_A ρ` (published `WildeQIT.partialTrace*`).
* A local identification `H_X ⊇ supp = (ℂ⁴ ⊗ K_X) ⊕ L_X` is a matrix
  `C : Matrix ((Fin 4 × Fin k) ⊕ Fin l) ι ℂ` with `C C† = I` and `C† C = s` (a unitary from the
  support onto `(ℂ⁴ ⊗ K) ⊕ L`, zero off the support).
* `blockOf X` for a 5 × 5 matrix `X` whose last row and column vanish off the diagonal: the operator
  `(X|_{ℂ⁴} ⊗ I_K) ⊕ X₄₄ I_L` on `(ℂ⁴ ⊗ K) ⊕ L`. The coordinate projection onto `e_i ⊗ K`
  (`i < 4`) or onto `L` (`i = 4`) is `coordProj i = blockOf (|i⟩⟨i|)`.
* `c3vec η ϕ = Σ_{i<4} |ii⟩ η + ϕ` (C.3) on `((ℂ⁴ ⊗ K_A) ⊕ L_A) ⊗ ((ℂ⁴ ⊗ K_B) ⊕ L_B) ⊗ H_E`.
* `IsC1Identification`: the conclusion of Lemma C.1 for given identifications.
* `pairCoord w`: the pair coordinates of Lemma C.2 for a pair acting on `w K ⊕ L` (`w` a unit vector
  of `ℂ⁴`): `w ⊗ ξ ↦ ξ` on the high space, the low space fixed.
* `swapBlock U = [[0, U], [U†, 0]]` on `K ⊕ L`.
-/

open Matrix
open scoped Kronecker

namespace SelfTestG5

noncomputable section

/-- `s` is the support projection of `ρ`: an orthogonal projection whose range is the range of
`ρ`. -/
def IsSupportProj {ι : Type} [Fintype ι] (s ρ : Matrix ι ι ℂ) : Prop :=
  s.IsHermitian ∧ s * s = s ∧ LinearMap.range s.mulVecLin = LinearMap.range ρ.mulVecLin

/-- Alice's reduced state `Tr_B ρ`. -/
def reducedA {ιA ιB : Type} [Fintype ιB] (ρ : Matrix (ιA × ιB) (ιA × ιB) ℂ) : Matrix ιA ιA ℂ :=
  WildeQIT.partialTraceRight ρ

/-- Bob's reduced state `Tr_A ρ`. -/
def reducedB {ιA ιB : Type} [Fintype ιA] (ρ : Matrix (ιA × ιB) (ιA × ιB) ℂ) : Matrix ιB ιB ℂ :=
  WildeQIT.partialTraceLeft ρ

/-- `(X|_{ℂ⁴} ⊗ I_K) ⊕ X₄₄ I_L` on `(ℂ⁴ ⊗ K) ⊕ L`, for a 5 × 5 matrix `X`. -/
def blockOf {κ νL : Type} [DecidableEq κ] [DecidableEq νL] (X : Matrix (Fin 5) (Fin 5) ℂ) :
    Matrix ((Fin 4 × κ) ⊕ νL) ((Fin 4 × κ) ⊕ νL) ℂ :=
  Matrix.fromBlocks ((X.submatrix Fin.castSucc Fin.castSucc) ⊗ₖ (1 : Matrix κ κ ℂ)) 0 0
    (X 4 4 • (1 : Matrix νL νL ℂ))

/-- The coordinate projection onto `e_i ⊗ K` (`i < 4`) or onto `L` (`i = 4`). -/
def coordProj {κ νL : Type} [DecidableEq κ] [DecidableEq νL] (i : Fin 5) :
    Matrix ((Fin 4 × κ) ⊕ νL) ((Fin 4 × κ) ⊕ νL) ℂ :=
  blockOf (Matrix.single i i (1 : ℂ))

/-- `Σ_{i<4} |ii⟩ η + ϕ` (C.3), with `η ∈ (K_A ⊗ K_B) ⊗ H_E` and `ϕ ∈ (L_A ⊗ L_B) ⊗ H_E`. -/
def c3vec {κA νA κB νB ιE : Type} (η : (κA × κB) × ιE → ℂ) (ϕ : (νA × νB) × ιE → ℂ) :
    (((Fin 4 × κA) ⊕ νA) × ((Fin 4 × κB) ⊕ νB)) × ιE → ℂ
  | ((Sum.inl p, Sum.inl q), e) => if p.1 = q.1 then η ((p.2, q.2), e) else 0
  | ((Sum.inr p, Sum.inr q), e) => ϕ ((p, q), e)
  | _ => 0

/-- The conclusion of Lemma C.1 for given compressed effects `Ac`, `Bc`, support projections
`sA`, `sB`, purification `Ω`, identifications `CA`, `CB` and components `η`, `ϕ`:
* `CA`, `CB` are unitaries from the supports onto `(ℂ⁴ ⊗ K_X) ⊕ L_X`;
* under them `P_i` (C.1) and `Q_i = B_{0i}` are the coordinate projections;
* `(CA ⊗ CB ⊗ I) Ω = Σ_{i<4} |ii⟩ η + ϕ` (C.3);
* Alice's effects at questions `0, 1`, and at outcomes `0, 1` of questions `2, 3`, are the
  Table 1 projections on the first four coordinates tensored with `I_{K_A}` (when supported
  there), and the projection onto `L_A` (the remaining effects `A04`, `A10`): `blockOf (A⋆_xa)`. -/
def IsC1Identification {ιA ιB ιE : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
    [DecidableEq ιB] [Fintype ιE] [DecidableEq ιE] {kA lA kB lB : ℕ}
    (Ac : Fin 4 → Fin 5 → Matrix ιA ιA ℂ) (Bc : Fin 3 → Fin 5 → Matrix ιB ιB ℂ)
    (sA : Matrix ιA ιA ℂ) (sB : Matrix ιB ιB ℂ) (Ω : (ιA × ιB) × ιE → ℂ)
    (CA : Matrix ((Fin 4 × Fin kA) ⊕ Fin lA) ιA ℂ) (CB : Matrix ((Fin 4 × Fin kB) ⊕ Fin lB) ιB ℂ)
    (η : (Fin kA × Fin kB) × ιE → ℂ) (ϕ : (Fin lA × Fin lB) × ιE → ℂ) : Prop :=
  CA * CAᴴ = 1 ∧ CAᴴ * CA = sA ∧ CB * CBᴴ = 1 ∧ CBᴴ * CB = sB ∧
  (∀ i, CA * projP Ac i * CAᴴ = coordProj i) ∧
  (∀ i, CB * Bc 0 i * CBᴴ = coordProj i) ∧
  ((CA ⊗ₖ CB) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ Ω = c3vec η ϕ ∧
  (∀ x a, (x.val ≤ 1 ∨ a.val ≤ 1) → CA * Ac x a * CAᴴ = blockOf (Astar x a))

/-- The pair coordinates of a pair acting on `w K ⊕ L`: `w ⊗ ξ ↦ ξ` on the high component (and
zero on its complement in `ℂ⁴ ⊗ K`), the identity on `L`. -/
def pairCoord {k l : ℕ} (w : Fin 4 → ℝ) :
    Matrix (Fin k ⊕ Fin l) ((Fin 4 × Fin k) ⊕ Fin l) ℂ :=
  Matrix.fromBlocks (Matrix.of fun (k' : Fin k) (p : Fin 4 × Fin k) =>
    if k' = p.2 then ((w p.1 : ℝ) : ℂ) else 0) 0 0 1

/-- The block operator `[[0, U], [U†, 0]]` on `K ⊕ L`, for `U : L → K`. -/
def swapBlock {k l : ℕ} (U : Matrix (Fin k) (Fin l) ℂ) :
    Matrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) ℂ :=
  Matrix.fromBlocks 0 U Uᴴ 0

/-- The basis vector `e_i` of the first four coordinates (`ℂ⁴`), as a real vector. -/
def e4 (i : Fin 4) : Fin 4 → ℝ := Pi.single i 1

end

end SelfTestG5



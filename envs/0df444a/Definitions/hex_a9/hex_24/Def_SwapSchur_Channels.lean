-- Prove2me | Definitions.hex_a9.hex_24.Def_SwapSchur_Channels
-- name    : SwapSchur_Channels
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:24:47.852691+00:00
-- url     : https://prove2.me/theorems/a9245f61-4ae0-5932-b69c-b497ffaae1b8
-- title:
--   Instruments, halved diamond distance, the ideal unitary Schur sampling channel E_Schur, the Young symmetrizer, Jucys-Murphy elements and E_QPA
-- statement:
--   - An **instrument** is a finite list of branches $(w,K,a)$ (weight, Kraus operator, classical outcome) acting as $\rho\mapsto\sum w\,K\rho K^\dagger\otimes|a\rangle\langle a|$; `applyRef` applies it to the second factor of $\mathbb C^m\otimes$ input.
--   - $\tfrac12\|\mathcal E-\mathcal F\|_\diamond\le\delta$ (`DiamondClose`): for every reference dimension $m$ and density matrix $\rho$ on $\mathbb C^m\otimes$ input, $\tfrac12\|(\mathrm{id}\otimes\mathcal E)(\rho)-(\mathrm{id}\otimes\mathcal F)(\rho)\|_1\le\delta$.
--   - **$\mathcal E_{\rm Schur}$** (Eq. (18), after the twirl): $\mathcal E_{\rm Schur}(\sigma)=\sum_\lambda m(n,\lambda)\,M_\lambda\Pi_\lambda\mathcal T(\sigma)\Pi_\lambda M_\lambda^\dagger\otimes|\lambda\rangle\langle\lambda|$, with Kraus operators $\sqrt{m(n,\lambda)/n!}\,M_\lambda\Pi_\lambda P_\pi$; its $\lambda$-block is `eSchurBlock`. The label register is $\mathrm{Option}(\text{partitions})$; $\mathcal E_{\rm Schur}$ never outputs `none`.
--   - The Young symmetrizer of the column-reading tableau $Y_{\lambda,T}=\frac{\dim P_\lambda}{n!}(\sum_{c\in C_T}\mathrm{sgn}(c)P_c)(\sum_{r\in R_T}P_r)$ (Eq. (A39)).
--   - Jucys-Murphy elements $X_j=\sum_{i<j}P_{(i\,j)}$; the content (column $-$ row) of the box of $T^\diamond_\lambda$ holding $j$; the Young-Yamanouchi subspace: vectors of the $\lambda$-isotypic component with $X_jv=\mathrm{content}(j)\,v$ for all $j$ ($=Q^d_\lambda\otimes\mathrm{span}\{|v_\lambda\rangle\}$ by Okounkov-Vershik).
--   - $\mathcal E_{\rm QPA}(\sigma)=\mathrm{Tr}_{\text{all but qudit }n}\big(\sum_\lambda m(n,\lambda)Y_\lambda\Pi_\lambda\mathcal T(\sigma)\Pi_\lambda Y_\lambda\big)$, $Y_\lambda$ the projector onto the Young-Yamanouchi subspace: weak Schur sampling, preparation of the Young-Yamanouchi state of $T^\diamond_\lambda$, retain qudit $n$ (Ref. [8], Sec. VII A).
--
--   **Formalization Note** For $\mathcal T(\sigma)=\bigoplus_\lambda p_\lambda\,\omega_\lambda\otimes I/m(n,\lambda)$, $m(n,\lambda)M_\lambda\Pi_\lambda\mathcal T(\sigma)\Pi_\lambda M_\lambda^\dagger=p_\lambda\,\omega_\lambda\otimes|\eta_\lambda\rangle\langle\eta_\lambda|$ because $M_\lambda$ acts on the $\lambda$-isotypic component as $I\otimes|\eta_\lambda\rangle\langle\eta_\lambda|$ (Lemmas 3-4); so this is Eq. (18) without defining $|\eta_\lambda\rangle$. Likewise $Y_\lambda=I\otimes|v_\lambda\rangle\langle v_\lambda|$ there.
-- source:
--   Brahmachari, Jakab, Pfister, Marvian, arXiv:2610.02103v1, Sec. III (p. 5, Eqs. (17)-(20)), Sec. II A (Eqs. (12)-(15)), Appendix A 4 (Eq. (A39)), Sec. VI (Eq. (68)), Sec. VII A (p. 18, Eqs. (105)-(107))

import Mathlib
import Definitions.hex_e2.hex_86.Def_SwapSchur_Basic

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker ComplexOrder

noncomputable section

/-!
# Instruments, halved diamond distance, `E_Schur`, Young symmetrizer, Jucys-Murphy elements, `E_QPA`

arXiv:2610.02103v1, Sec. III (p. 5, Eqs. (17)-(20)), Sec. II A (p. 4, Eqs. (12)-(15)),
Appendix A 4 (p. 26, Eq. (A39)), Sec. VI (p. 15, Eq. (68)), Sec. VII A (p. 18, Eqs. (105)-(107)).

* A quantum instrument with classical output register `α` is a finite list of branches
  `(w, K, a)`: weight `w ≥ 0` (the probability of the classical random choices of the branch),
  Kraus operator `K` and recorded outcome `a`; it maps `ρ ↦ Σ w K ρ K† ⊗ |a⟩⟨a|`.
* `DiamondClose E F δ` is `(1/2)‖E − F‖⋄ ≤ δ`, written as the supremum over every reference
  dimension `m` and every density matrix on `ℂ^m ⊗ input` of the halved trace norm of the
  difference of the outputs. This is the diamond distance for Hermiticity-preserving maps
  (including the non-trace-preserving `F ∘ K` of Theorem 2).
* `E_Schur` (Eq. (18), applied after the twirl of Sec. II): `E_Schur(σ) = Σ_λ m(n,λ) ·
  M_λ Π_λ T(σ) Π_λ M_λ† ⊗ |λ⟩⟨λ|`, with `M_λ` the column projector of Eq. (A19). For
  `T(σ) = ⊕_λ p_λ ω_λ ⊗ I/m(n,λ)` this is `Σ_λ p_λ ω_λ ⊗ |η_λ⟩⟨η_λ| ⊗ |λ⟩⟨λ|`, because `M_λ` acts
  on the `λ`-isotypic component as `I ⊗ |η_λ⟩⟨η_λ|` (Lemmas 3-4); `|η_λ⟩` is never defined by fiat.
  The classical register is `Option (Partition d n)`; `E_Schur` never outputs `none` (`none` is
  the label of the prescribed output of a protocol that stops at its cutoff).
-/

namespace SwapSchur

open QAlgorithms.Schur

variable {d : ℕ}

/-- Partitions are compared classically (the classical Schur-label register needs decidable
equality of labels; `YoungDiagram` carries no computable instance). -/
noncomputable instance instDecidableEqPartition (d n : ℕ) : DecidableEq (Partition d n) :=
  Classical.decEq _

/-- A branch of an instrument from `ι` to `κ` with classical outcome in `α`. -/
structure KBr (ι κ α : Type) where
  /-- probability weight of the classical random choices -/
  w : ℝ
  /-- Kraus operator -/
  K : Matrix κ ι ℂ
  /-- recorded classical outcome -/
  out : α

/-- The rank-one projector `|a⟩⟨a|` of a classical register. -/
def regProj {α : Type} [DecidableEq α] (a : α) : Matrix α α ℂ :=
  Matrix.of fun x y => if x = a ∧ y = a then 1 else 0

/-- `(id_m ⊗ E)(ρ) = Σ_b w_b (I ⊗ K_b) ρ (I ⊗ K_b)† ⊗ |a_b⟩⟨a_b|` for an input on `ℂ^m ⊗ ι`. -/
def applyRef {ι κ α : Type} [Fintype ι] [Fintype κ] [DecidableEq α] {m : ℕ}
    (bs : List (KBr ι κ α)) (ρ : Matrix (Fin m × ι) (Fin m × ι) ℂ) :
    Matrix ((Fin m × κ) × α) ((Fin m × κ) × α) ℂ :=
  (bs.map fun b =>
    ((b.w : ℂ) • (((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ b.K) * ρ *
      ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ b.K)ᴴ)) ⊗ₖ regProj b.out).sum

/-- The quantum part `Σ_b w_b K_b ρ K_b†` (classical register traced out). -/
def applyQ {ι κ α : Type} [Fintype ι] (bs : List (KBr ι κ α)) (ρ : Matrix ι ι ℂ) :
    Matrix κ κ ℂ :=
  (bs.map fun b => (b.w : ℂ) • (b.K * ρ * b.Kᴴ)).sum

/-- `(1/2) ‖E − F‖⋄ ≤ δ`: for every reference dimension `m` and every density matrix `ρ` on
`ℂ^m ⊗ input`, `(1/2) ‖(id ⊗ E)(ρ) − (id ⊗ F)(ρ)‖₁ ≤ δ`. -/
def DiamondClose {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype α] [DecidableEq α] (E F : List (KBr ι κ α)) (δ : ℝ) : Prop :=
  ∀ (m : ℕ) (ρ : Matrix (Fin m × ι) (Fin m × ι) ℂ), IsDensity ρ →
    traceNorm (applyRef E ρ - applyRef F ρ) / 2 ≤ δ

/-- Eq. (18) (after the twirl): the ideal unitary Schur sampling channel as an instrument with
Kraus operators `√(m(n,λ)/n!) M_λ Π_λ P_π` and outcome `λ`, so that
`E_Schur(σ) = Σ_λ m(n,λ) M_λ Π_λ T(σ) Π_λ M_λ† ⊗ |λ⟩⟨λ|`. -/
def eSchur (n d : ℕ) : List (KBr (Cfg n d) (Cfg n d) (Option (Partition d n))) :=
  (Finset.univ : Finset (Partition d n)).toList.flatMap fun μ =>
    (Finset.univ : Finset (Equiv.Perm (Fin n))).toList.map fun π =>
      { w := (multDim μ : ℝ) / (n.factorial : ℝ)
        K := colProj n d μ.val * isotypicProjector μ * P n d π
        out := some μ }

/-- The `λ`-block of `E_Schur`: `m(n,λ) M_λ Π_λ T(σ) Π_λ M_λ†` (for `σ` in the `λ`-isotypic
component with trace one this is `ω_λ ⊗ |η_λ⟩⟨η_λ|`, Eq. (20)). -/
def eSchurBlock {n : ℕ} (μ : Partition d n) (σ : Op n d) : Op n d :=
  (multDim μ : ℂ) • (colProj n d μ.val * isotypicProjector μ * twirl σ *
    (colProj n d μ.val * isotypicProjector μ)ᴴ)

/-- Eq. (A39): the Young symmetrizer of the column-reading tableau `T` (boxes numbered down each
column, left to right; the column layout of `|ϕ_λ⟩`):
`Y_{λ,T} = (dim P_λ / n!) (Σ_{c ∈ C_T} sgn(c) P_c)(Σ_{r ∈ R_T} P_r)`. -/
def youngSym {n : ℕ} (μ : Partition d n) : Op n d :=
  ((multDim μ : ℂ) / (n.factorial : ℂ)) •
    ((∑ c ∈ colStab n μ.val, (((Equiv.Perm.sign c : ℤˣ) : ℤ) : ℂ) • P n d c) *
      (∑ r ∈ rowStab n μ.val, P n d r))

/-- The Jucys-Murphy element `X_j = Σ_{i < j} P_{(i j)}` (positions `0`-based). -/
def jucysMurphy {n : ℕ} (d : ℕ) (j : Fin n) : Op n d :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n => i < j), swapOp d i j

/-- The content `column − row` of the box holding position `j` in the column-reading tableau
`T⋄_λ` (rows and columns `0`-based). -/
def content (μ : YoungDiagram) (j : ℕ) : ℤ := (colOf μ j : ℤ) - (rowOf μ j : ℤ)

/-- The orthogonal projector (as a matrix) onto a subspace `V` of `ℂ^κ`. -/
def projOnto {κ : Type} [Fintype κ] [DecidableEq κ] (V : Submodule ℂ (EuclideanSpace ℂ κ)) :
    Matrix κ κ ℂ :=
  Matrix.of fun i j => (V.starProjection (EuclideanSpace.single j 1)) i

/-- The Young-Yamanouchi subspace of `T⋄_λ` inside the `λ`-isotypic component: the vectors of the
`λ`-isotypic component that are joint eigenvectors of the Jucys-Murphy elements `X_j` with the
contents of `T⋄_λ` as eigenvalues. By the Okounkov-Vershik characterization this is
`Q^d_λ ⊗ span{|v_λ⟩}`, `|v_λ⟩` the Young-Yamanouchi basis vector of `P_λ` indexed by `T⋄_λ`. -/
def yySubspace {n : ℕ} (μ : Partition d n) : Submodule ℂ (EuclideanSpace ℂ (Cfg n d)) :=
  LinearMap.ker (Matrix.toEuclideanLin (isotypicProjector μ - 1)) ⊓
    ⨅ j : Fin n, LinearMap.ker
      (Matrix.toEuclideanLin (jucysMurphy d j - ((content μ.val j.val : ℤ) : ℂ) • 1))

/-- The quantum part of the single-output QPA channel of Ref. [8] before the final trace-out
(Sec. VII A, Eqs. (105)-(106)): weak Schur sampling and preparation of the Young-Yamanouchi state
of `T⋄_λ` in the multiplicity space, `Σ_λ m(n,λ) Y_λ Π_λ T(σ) Π_λ Y_λ`, with `Y_λ` the projector
onto `yySubspace λ` (`= I ⊗ |v_λ⟩⟨v_λ|` on the `λ`-isotypic component). On
`T(σ) = ⊕ p_λ ω_λ ⊗ I/m(n,λ)` it gives `Σ_λ p_λ ω_λ ⊗ |v_λ⟩⟨v_λ|`. -/
def qpaPre {n : ℕ} (σ : Op n d) : Op n d :=
  ∑ μ : Partition d n, (multDim μ : ℂ) •
    (projOnto (yySubspace μ) * isotypicProjector μ * twirl σ *
      (projOnto (yySubspace μ) * isotypicProjector μ)ᴴ)

/-- Eq. (107): `E_QPA(σ)`, the single-output QPA channel of Ref. [8]: `qpaPre σ` followed by
discarding all qudits except qudit `n` (position `n − 1`, the bottom box of the last column of
`T⋄_λ`). The output is an operator on that one qudit. -/
def eQPA {n : ℕ} (hn : 0 < n) (σ : Op n d) : GOp {i // i ∈ ({⟨n - 1, by omega⟩} : Finset (Fin n))} d :=
  ptraceKeep {⟨n - 1, by omega⟩} (qpaPre σ)

end SwapSchur



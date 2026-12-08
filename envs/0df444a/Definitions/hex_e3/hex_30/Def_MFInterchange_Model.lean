-- Prove2me | Definitions.hex_e3.hex_30.Def_MFInterchange_Model
-- name    : MFInterchange_Model
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:04:23.928682+00:00
-- url     : https://prove2.me/theorems/e3303171-0414-5ff8-82ce-8970ce0e4a52
-- title:
--   The interchange model on $(\mathbb C^d)^{\otimes n}$ and its Davies generator
-- statement:
--   Operators on $\mathcal H=(\mathbb C^d)^{\otimes n}$ are complex matrices indexed by words $[n]\to[d]$ (`Op d n`). $\Omega_{n,d}$ is the set of Young diagrams with $n$ boxes and at most $d$ rows (published `QAlgorithms.Schur.Partition d n`), with row lengths $(\lambda_1,\dots,\lambda_d)$ padded by zeros, $x_\lambda=\lambda/n$, $\ell(\lambda)$ the number of non-empty rows; $\nu\in\lambda^-$ ($\lambda\in\nu^+$) iff $\nu\in\Omega_{n-1,d}$ is contained in $\lambda$ (one box removed), $\lambda\sim\mu$ iff $\lambda^-\cap\mu^-\neq\emptyset$ (2.1)–(2.2). $\Pi_\lambda$ is the Schur–Weyl isotypic projector, $\dim V^\lambda$ / $\dim W^\lambda$ the dimensions of the published Schur and Specht modules; $E_\lambda=\frac1{2n}(-\sum\lambda_i^2+\sum(2i-1)\lambda_i)$ (2.7) and the content sum $\sum_{b\in\lambda}(j-i)$. $Q(U)=U^{\otimes n}$ for $U\in SU(d)$, $P(\sigma)|i_1\dots i_n\rangle=|i_{\sigma^{-1}(1)}\dots i_{\sigma^{-1}(n)}\rangle$ (2.3), swaps $T_{ij}=P((ij))$, $H=-\frac1n\sum_{i<j}T_{ij}$ (1.1), Gibbs state $\rho=e^{-\beta H}/Z_\beta$, $Z_\beta=\mathrm{Tr}\,e^{-\beta H}$ (2.14), KMS inner product and norm, KMS-orthogonal complement $V^{\perp\rho}$ (p. 10). A Gell-Mann family is any $d^2-1$ traceless Hermitian $\lambda_\alpha$ with $\mathrm{Tr}(\lambda_\alpha\lambda_\beta)=2\delta_{\alpha\beta}$ (2.22); $A^{(i)}$ is $A$ on factor $i$; $J^\alpha_i=(2d)^{-1/2}\lambda_\alpha^{(i)}$; $\mathcal L^\gamma_{\rm loc}$ the published Davies generator of $H$ with jumps $\{J^\alpha_i\}$ and weight $\gamma$, $\mathcal L_{\rm loc}$ its Metropolis case (2.23); the Lie algebra twirl $\mathcal T(X)=\sum_i\sum_{\alpha=0}^{d^2-1}(J^\alpha_i)^\dagger XJ^\alpha_i$ with $J^0_i=I/d$ (2.25); the partial trace $\mathrm{Tr}_i$ onto the remaining $n-1$ factors in natural order and the embedding $A\mapsto A\otimes I_i$ (B.2). Commutants $\mathrm{comm}(SU(d))$, $\mathrm{comm}(S_n)$, $\mathrm{comm}(SU(d)\times S_n)$ (Definition A.1), $\mathcal A_d=\mathrm{comm}(S_n)\cap\mathrm{comm}(SU(d))$, $\mathcal K_d=\mathrm{comm}(S_n)\cap\mathrm{comm}(SU(d))^{\perp\rho}$, $\mathrm{comm}(S_n)^{\perp\rho}$ (3.1)–(3.5); the joint conjugation $X\mapsto Q(U)P(\sigma)XP(\sigma)^\dagger Q(U)^\dagger$ (2.28). $\Lambda^{\rm tot}_\alpha=\sum_u\lambda_\alpha^{(u)}$, $\mathcal L_{SU(d)}$ the Davies generator of the jumps $\Lambda^{\rm tot}_\alpha/\sqrt{2d}$ (Metropolis) (F.1)–(F.2); $\mathcal L_{S_n}(O)=\frac2n\sum_{u<v}(T_{uv}OT_{uv}-O)$ (G.2); the modular norm $\Gamma_\beta(A)=\max\{\|\rho^{-1/4}A\rho^{1/4}\|,\|\rho^{1/4}A\rho^{-1/4}\|\}$ (G.16). The Young diagram generator $L_{\lambda\to\mu}=\mathrm{Tr}(\Pi_\lambda\mathcal L_{\rm loc}(\Pi_\mu))/\mathrm{Tr}(\Pi_\lambda)$ (3.19) (row $\lambda$, column $\mu$), for any weight and for Metropolis, and $\pi_\beta(\lambda)=\mathrm{Tr}(\rho\Pi_\lambda)$ (C.3).
--
--   **Formalization Note.** Published general objects are reused (QAlgorithms Schur–Weyl objects, DaviesMFHeis.Davies, MFHeisGibbs.Bohr, SysBathGibbs.KMS); nothing qubit-specific is used. $\Pi_\lambda$ is the $S_n$ isotypic central idempotent, which is the projector onto $V^\lambda\otimes W^\lambda$ by Schur–Weyl duality. Statements quantify over every Gell-Mann family.
-- source:
--   Escobar, Lin, Ragone, Stubbs, arXiv:2610.01987v2: (1.1) p. 3; (2.1)–(2.5) p. 8; (2.14)–(2.25) pp. 10–11; (2.28) p. 12; (3.1)–(3.5) p. 13; (3.19) p. 15; (C.3) p. 24; Definition A.1 p. 19; (B.2) p. 20; (F.1)–(F.2) p. 40; (G.2) p. 43; (G.16) p. 45

import Mathlib
import Definitions.hex_39.hex_32.Def_DaviesMFHeis_Davies
import Definitions.hex_e1.hex_14.Def_SysBathGibbs_KMS
import Definitions.hex_14.hex_8e.Def_QAlgorithms_Defs_SchurWeylDecomposition

open Matrix

/-!
# The mean-field interchange model on `(ℂ^d)^{⊗n}`, its Davies generator and symmetry sectors

Escobar, Lin, Ragone, Stubbs, *On the Metastability of the Mean-Field Interchange Model for Local
Dimension ≥ 3*, arXiv:2610.01987v2: Eq. (1.1) p. 3; Section 2 (2.1)–(2.5) p. 8, (2.14)–(2.25)
pp. 10–11, (2.28) p. 12; (3.1)–(3.5) p. 13; (3.19) p. 15; (C.3) p. 24; Definition A.1 p. 19;
(B.2) p. 20; (F.1)–(F.2) p. 40; (G.2) p. 43; (G.16) p. 45.

**Formalization Note.** `B(H)` for `H = (ℂ^d)^{⊗n}` is `Op d n`, the complex matrices indexed by
words `Fin n → Fin d`. The Schur–Weyl data are the published `QAlgorithms.Schur` objects: the set
`Ω_{n,d}` is `QAlgorithms.Schur.Partition d n` (Young diagrams with `n` boxes and at most `d` rows;
row `i` of the paper is `rowLen (i-1)`, empty rows allowed), `Π_λ` is
`QAlgorithms.Schur.isotypicProjector λ` (the `λ`-isotypic projector of the permutation action, i.e.
the projector onto `V^λ ⊗ W^λ`), `P(σ)` is `QAlgorithms.Schur.tensorPermutation`,
`dim W^λ` is the dimension of the published Specht module and `dim V^λ` that of the published Schur
module. The Davies generator, the Metropolis weight, the twirl `T_J`, operator norm and the
(restricted) spectral gaps are the published `DaviesMFHeis` definitions; Bohr components are the
published `MFHeisGibbs.bohrComp` (energy eigenprojections of `H`); the Gibbs powers, KMS inner
product and KMS norm are the published `SysBathGibbs` definitions. The Gell–Mann matrices are any
family `{λ_α}_{α=1}^{d²-1}` of traceless Hermitian matrices with `Tr(λ_α λ_β) = 2δ_{αβ}` (a
`GellMann d` structure); every statement quantifies over all such families. A box removal
`ν ∈ λ⁻` for `ν ∈ Ω_{n-1,d}` is the inclusion of Young diagrams `ν ≤ λ`.
-/

namespace MFInterchange

/-- `B((ℂ^d)^{⊗n})`: matrices indexed by words `Fin n → Fin d`. -/
abbrev Op (d n : ℕ) := Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ

/-- `Ω_{n,d}`, Eq. (2.1): Young diagrams with `n` boxes and at most `d` rows. -/
abbrev Omega (d n : ℕ) := QAlgorithms.Schur.Partition d n

/-- Equality of diagrams is decided classically (needed to index matrices by `Ω_{n,d}`). -/
noncomputable instance (d n : ℕ) : DecidableEq (Omega d n) := Classical.decEq _

/-- The row lengths `(λ_1, …, λ_d)` of `λ ∈ Ω_{n,d}`, padded with zeros (index `i` is row `i+1`). -/
def rows {d n : ℕ} (lam : Omega d n) (i : Fin d) : ℕ := lam.val.rowLen i

/-- `x_λ = λ / n`. -/
noncomputable def xOf {d n : ℕ} (lam : Omega d n) : Fin d → ℝ := fun i => (rows lam i : ℝ) / n

/-- The number `ℓ(λ)` of non-empty rows. -/
def numRows {d n : ℕ} (lam : Omega d n) : ℕ := lam.val.colLen 0

/-- `ν ∈ λ⁻`, Eq. (2.2) (equivalently `λ ∈ ν⁺`): `ν ∈ Ω_{n-1,d}` is obtained from `λ ∈ Ω_{n,d}` by
removing a box (for `n ≥ 1`). -/
def IsRemoval {d n : ℕ} (ν : Omega d (n - 1)) (lam : Omega d n) : Prop := ν.val ≤ lam.val

/-- The set `λ⁻`, Eq. (2.2). -/
noncomputable def minusSet {d n : ℕ} (lam : Omega d n) : Finset (Omega d (n - 1)) := by
  classical exact Finset.univ.filter fun ν => IsRemoval ν lam

/-- The set `ν⁺ ⊆ Ω_{n,d}` of valid `d`-row diagrams obtained from `ν ∈ Ω_{n-1,d}` by adding a box. -/
noncomputable def plusSet {d : ℕ} (n : ℕ) (ν : Omega d (n - 1)) : Finset (Omega d n) := by
  classical exact Finset.univ.filter fun μ => IsRemoval ν μ

/-- `λ ∼ μ` (p. 8): `λ⁻ ∩ μ⁻ ≠ ∅`. -/
def Adj {d n : ℕ} (lam μ : Omega d n) : Prop := ∃ ν : Omega d (n - 1), IsRemoval ν lam ∧ IsRemoval ν μ

/-- The neighbours `μ ≠ λ` with `λ ∼ μ` (the legal one-box moves from `λ`). -/
noncomputable def neighbors {d n : ℕ} (lam : Omega d n) : Finset (Omega d n) := by
  classical exact Finset.univ.filter fun μ => μ ≠ lam ∧ Adj lam μ

/-- The Schur–Weyl isotypic projector `Π_λ` onto `V^λ ⊗ W^λ` (Theorem 2.1, p. 8). -/
noncomputable def Pi {d n : ℕ} (lam : Omega d n) : Op d n := QAlgorithms.Schur.isotypicProjector lam

/-- `dim V^λ`: the dimension of the Schur (polynomial `U(d)`) module of `λ`. -/
noncomputable def dimV {d n : ℕ} (lam : Omega d n) : ℕ :=
  Module.finrank ℂ (QAlgorithms.Schur.schurModule lam)

/-- `dim W^λ`: the dimension of the Specht module of `λ`. -/
noncomputable def dimW {d n : ℕ} (lam : Omega d n) : ℕ :=
  Module.finrank ℂ (QAlgorithms.Schur.spechtSpace lam)

/-- The energy `E_λ = (1/2n)(−∑_i λ_i² + ∑_i (2i−1) λ_i)`, Eq. (2.7) (`i` 1-indexed). -/
noncomputable def energy {d n : ℕ} (lam : Omega d n) : ℝ :=
  (1 / (2 * (n : ℝ))) * (-(∑ i : Fin d, (rows lam i : ℝ) ^ 2) +
    ∑ i : Fin d, (2 * ((i : ℕ) : ℝ) + 1) * (rows lam i : ℝ))

/-- The content sum `∑_{b ∈ λ} c(b)`, `c(b) = j − i` for the box in row `i`, column `j`. -/
def contentSum {d n : ℕ} (lam : Omega d n) : ℤ :=
  ∑ c ∈ lam.val.cells, ((c.2 : ℤ) - (c.1 : ℤ))

/-- The diagonal action `Q(U) = U^{⊗n}`, Eq. (2.3). -/
def tensorPow {d : ℕ} (n : ℕ) (U : Matrix (Fin d) (Fin d) ℂ) : Op d n :=
  Matrix.of fun x y => ∏ i, U (x i) (y i)

/-- `Q(U)` for `U ∈ SU(d)`. -/
def Q {d : ℕ} (n : ℕ) (U : Matrix.specialUnitaryGroup (Fin d) ℂ) : Op d n :=
  tensorPow n (U : Matrix (Fin d) (Fin d) ℂ)

/-- `P(σ)|i_1…i_n⟩ = |i_{σ⁻¹(1)}…i_{σ⁻¹(n)}⟩`, Eq. (2.3). -/
def P (d : ℕ) {n : ℕ} (σ : Equiv.Perm (Fin n)) : Op d n := QAlgorithms.Schur.tensorPermutation d n σ

/-- The swap `T_ij` of tensor factors `i` and `j`. -/
def swapOp (d : ℕ) {n : ℕ} (i j : Fin n) : Op d n := P d (Equiv.swap i j)

theorem swapOp_isHermitian (d : ℕ) {n : ℕ} (i j : Fin n) : (swapOp d i j).IsHermitian := by
  have key : ∀ a b : Fin n → Fin d,
      a = b ∘ (Equiv.swap i j).symm → b = a ∘ (Equiv.swap i j).symm := by
    intro a b h
    subst h
    funext k
    simp only [Function.comp_apply, Equiv.symm_swap, Equiv.swap_apply_self]
  ext x y
  simp only [swapOp, P, QAlgorithms.Schur.tensorPermutation, conjTranspose_apply, of_apply]
  by_cases h : x = y ∘ (Equiv.swap i j).symm
  · have h' := key x y h
    rw [if_pos h, if_pos h', star_one]
  · have h' : ¬ y = x ∘ (Equiv.swap i j).symm := fun h'' => h (key y x h'')
    rw [if_neg h, if_neg h', star_zero]

/-- The interchange Hamiltonian `H = −(1/n) ∑_{1 ≤ i < j ≤ n} T_ij`, Eq. (1.1). -/
noncomputable def Ham (d n : ℕ) : Op d n :=
  (-((n : ℂ)⁻¹)) • ∑ i : Fin n, ∑ j : Fin n, if i < j then swapOp d i j else 0

theorem Ham_isHermitian (d n : ℕ) : (Ham d n).IsHermitian := by
  unfold Ham Matrix.IsHermitian
  rw [conjTranspose_smul, conjTranspose_sum]
  congr 1
  · simp [star_neg, star_inv₀]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [conjTranspose_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · exact (swapOp_isHermitian d i j).eq
    · simp

/-- The Gibbs state `ρ = e^{−βH} / Tr e^{−βH}`, Eq. (2.14). -/
noncomputable def rho (d n : ℕ) (β : ℝ) : Op d n := SysBathGibbs.gibbsPow β (Ham d n) 1

/-- The partition function `Z_β = Tr e^{−βH}`. -/
noncomputable def Zβ (d n : ℕ) (β : ℝ) : ℝ :=
  (Matrix.trace (NormedSpace.exp ((-(β : ℂ)) • Ham d n))).re

/-- The KMS inner product `⟨X, Y⟩_ρ = Tr(ρ^{1/2} X† ρ^{1/2} Y)` for the interchange Gibbs state. -/
noncomputable def kms {d n : ℕ} (β : ℝ) (X Y : Op d n) : ℂ := SysBathGibbs.kmsInner β (Ham d n) X Y

/-- The KMS norm `‖X‖_ρ`. -/
noncomputable def kmsN {d n : ℕ} (β : ℝ) (X : Op d n) : ℝ := SysBathGibbs.kmsNorm β (Ham d n) X

/-- The KMS-orthogonal complement `V^{⊥ρ}` of a subspace `V` of `B(H)` for the Gibbs state of a
Hermitian `H` (p. 10): `{X : ⟨Y, X⟩_ρ = 0 for all Y ∈ V}`. -/
noncomputable def kmsPerp {ι : Type} [Fintype ι] [DecidableEq ι] (β : ℝ) (H : Matrix ι ι ℂ)
    (V : Submodule ℂ (Matrix ι ι ℂ)) : Submodule ℂ (Matrix ι ι ℂ) where
  carrier := {X | ∀ Y ∈ V, SysBathGibbs.kmsInner β H Y X = 0}
  add_mem' := by
    intro a b ha hb Y hY
    have h1 := ha Y hY
    have h2 := hb Y hY
    simp only [SysBathGibbs.kmsInner] at h1 h2 ⊢
    rw [Matrix.mul_add, Matrix.trace_add, h1, h2, add_zero]
  zero_mem' := by
    intro Y _
    simp [SysBathGibbs.kmsInner]
  smul_mem' := by
    intro c X hX Y hY
    have h1 := hX Y hY
    simp only [SysBathGibbs.kmsInner] at h1 ⊢
    rw [Matrix.mul_smul, Matrix.trace_smul, h1, smul_zero]

/-- A family of Gell–Mann matrices in the physicists' convention, Eq. (2.22): `d² − 1` traceless
Hermitian matrices with `Tr(λ_α λ_β) = 2 δ_{αβ}`. -/
structure GellMann (d : ℕ) where
  /-- The matrices `λ_α`, `α = 1, …, d² − 1`. -/
  gm : Fin (d ^ 2 - 1) → Matrix (Fin d) (Fin d) ℂ
  herm : ∀ a, (gm a).IsHermitian
  traceless : ∀ a, Matrix.trace (gm a) = 0
  orth : ∀ a b, Matrix.trace (gm a * gm b) = if a = b then 2 else 0

/-- The single-site operator `A^{(i)} = I ⊗ ⋯ ⊗ A ⊗ ⋯ ⊗ I` (`A` on factor `i`). -/
def siteOp {d n : ℕ} (i : Fin n) (A : Matrix (Fin d) (Fin d) ℂ) : Op d n :=
  Matrix.of fun x y => if ∀ j, j ≠ i → x j = y j then A (x i) (y i) else 0

/-- The normalized single-site jump `J^α_i = (2d)^{-1/2} λ_α^{(i)}`, Eq. (2.23). -/
noncomputable def J {d : ℕ} (G : GellMann d) {n : ℕ} (i : Fin n) (α : Fin (d ^ 2 - 1)) : Op d n :=
  ((Real.sqrt (2 * d) : ℂ)⁻¹) • siteOp i (G.gm α)

/-- The local Davies generator `L_loc` (Definition 2.5, Eq. (2.17), (2.23)) of `H` with the
`n(d²−1)` jumps `J^α_i`, for an arbitrary weight `γ`. -/
noncomputable def LlocW {d : ℕ} (G : GellMann d) (γ : ℝ → ℝ) (n : ℕ) : Module.End ℂ (Op d n) :=
  DaviesMFHeis.daviesGen (Ham_isHermitian d n) γ (fun p : Fin n × Fin (d ^ 2 - 1) => J G p.1 p.2)

/-- `L_loc` with the Metropolis weight `γ_M(ω) = min{1, e^{−βω}}`. -/
noncomputable def Lloc {d : ℕ} (G : GellMann d) (β : ℝ) (n : ℕ) : Module.End ℂ (Op d n) :=
  LlocW G (DaviesMFHeis.metropolis β) n

/-- The Lie algebra twirl `T(X) = ∑_i ∑_{α=0}^{d²−1} (J^α_i)† X J^α_i`, Eq. (2.25), with
`J^0_i = I/d` (index `none`). -/
noncomputable def twirl {d : ℕ} (G : GellMann d) {n : ℕ} (X : Op d n) : Op d n :=
  DaviesMFHeis.jumpTwirl
    (fun p : Fin n × Option (Fin (d ^ 2 - 1)) =>
      match p.2 with
      | none => siteOp p.1 (((d : ℂ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℂ))
      | some α => J G p.1 α) X

/-- The partial trace `Tr_i : B(H_{[n]}) → B(H_{î})` over factor `i`, with `H_{î} ≅ (ℂ^d)^{⊗ m}`
(`n = m + 1`, the remaining factors in their natural order). -/
def ptrace {d m : ℕ} (i : Fin (m + 1)) (X : Op d (m + 1)) : Op d m :=
  Matrix.of fun x y => ∑ a : Fin d, X (Fin.insertNth i a x) (Fin.insertNth i a y)

/-- The embedding `ι_i(A) = A ⊗ I_i`, Eq. (B.2). -/
def embed {d m : ℕ} (i : Fin (m + 1)) (A : Op d m) : Op d (m + 1) :=
  Matrix.of fun x y => if x i = y i then A (Fin.removeNth i x) (Fin.removeNth i y) else 0

/-- The commutant `comm(SU(d)) = {X : X Q(U) = Q(U) X ∀ U ∈ SU(d)}`, Definition A.1. -/
noncomputable def commSU (d n : ℕ) : Submodule ℂ (Op d n) :=
  (Subalgebra.centralizer ℂ (Set.range (Q (d := d) n))).toSubmodule

/-- The commutant `comm(S_n) = {X : X P(σ) = P(σ) X ∀ σ ∈ S_n}`, Definition A.1. -/
noncomputable def commSn (d n : ℕ) : Submodule ℂ (Op d n) :=
  (Subalgebra.centralizer ℂ (Set.range (P d (n := n)))).toSubmodule

/-- The joint commutant `comm(SU(d) × S_n)` of `R(U, σ) = Q(U) P(σ)`, Definition A.1. -/
noncomputable def commJoint (d n : ℕ) : Submodule ℂ (Op d n) :=
  (Subalgebra.centralizer ℂ
    (Set.range fun p : Matrix.specialUnitaryGroup (Fin d) ℂ × Equiv.Perm (Fin n) =>
      Q n p.1 * P d p.2)).toSubmodule

/-- `A_d = comm(S_n) ∩ comm(SU(d))`, Eq. (3.2). -/
noncomputable def Ad (d n : ℕ) : Submodule ℂ (Op d n) := commSn d n ⊓ commSU d n

/-- `K_d = comm(S_n) ∩ comm(SU(d))^{⊥ρ}`, Eq. (3.4). -/
noncomputable def Kd (d n : ℕ) (β : ℝ) : Submodule ℂ (Op d n) :=
  commSn d n ⊓ kmsPerp β (Ham d n) (commSU d n)

/-- `comm(S_n)^{⊥ρ}`, Eq. (3.1). -/
noncomputable def SnPerp (d n : ℕ) (β : ℝ) : Submodule ℂ (Op d n) :=
  kmsPerp β (Ham d n) (commSn d n)

/-- The joint conjugation `X ↦ Q(U) P(σ) X P(σ)† Q(U)†`, Definition 2.8. -/
def conjQP {d n : ℕ} (U : Matrix.specialUnitaryGroup (Fin d) ℂ) (σ : Equiv.Perm (Fin n))
    (X : Op d n) : Op d n :=
  (Q n U * P d σ) * X * (Q n U * P d σ)ᴴ

/-- The total Gell–Mann generator `Λ^tot_α = ∑_u λ_α^{(u)}`, Eq. (F.1). -/
def Ltot {d : ℕ} (G : GellMann d) (n : ℕ) (α : Fin (d ^ 2 - 1)) : Op d n :=
  ∑ u : Fin n, siteOp u (G.gm α)

/-- The SU(d) group mixer `L_SU(d) = ∑_α L_{Λ^tot_α/√(2d)}`, Eq. (F.2): the Davies generator of `H`
with the jumps `Λ^tot_α / √(2d)` and the Metropolis weight. -/
noncomputable def LSU {d : ℕ} (G : GellMann d) (β : ℝ) (n : ℕ) : Module.End ℂ (Op d n) :=
  DaviesMFHeis.daviesGen (Ham_isHermitian d n) (DaviesMFHeis.metropolis β)
    (fun α : Fin (d ^ 2 - 1) => ((Real.sqrt (2 * d) : ℂ)⁻¹) • Ltot G n α)

/-- The `S_n` group mixer `L_{S_n}(O) = (2/n) ∑_{u<v} (T_uv O T_uv − O)`, Eq. (G.2). -/
noncomputable def LSn (d n : ℕ) : Module.End ℂ (Op d n) :=
  ((2 : ℂ) / n) • ∑ u : Fin n, ∑ v : Fin n,
    if u < v then
      (LinearMap.mulLeft ℂ (swapOp d u v) ∘ₗ LinearMap.mulRight ℂ (swapOp d u v)) - LinearMap.id
    else 0

/-- The modular norm `Γ_β(A) = max{‖ρ^{−1/4} A ρ^{1/4}‖, ‖ρ^{1/4} A ρ^{−1/4}‖}` (operator norms),
Eq. (G.16), for the Gibbs state of a Hamiltonian `H`. -/
noncomputable def modNorm {ι : Type} [Fintype ι] [DecidableEq ι] (β : ℝ) (H A : Matrix ι ι ℂ) : ℝ :=
  max (DaviesMFHeis.opNorm (SysBathGibbs.gibbsPow β H (-1 / 4) * A * SysBathGibbs.gibbsPow β H (1 / 4)))
    (DaviesMFHeis.opNorm (SysBathGibbs.gibbsPow β H (1 / 4) * A * SysBathGibbs.gibbsPow β H (-1 / 4)))

/-- The Young diagram generator `L_{λ→μ} = Tr(Π_λ L(Π_μ)) / Tr(Π_λ)`, Eq. (3.19), of the local Davies
generator with weight `γ`, as a `|Ω_{n,d}| × |Ω_{n,d}|` matrix (row `λ`, column `μ`). -/
noncomputable def chainW {d : ℕ} (G : GellMann d) (γ : ℝ → ℝ) (n : ℕ) :
    Matrix (Omega d n) (Omega d n) ℂ :=
  fun lam μ => Matrix.trace (Pi lam * LlocW G γ n (Pi μ)) / Matrix.trace (Pi lam)

/-- The Young diagram generator `L` of `L_loc` (Metropolis weight), Eq. (3.19)–(3.20). -/
noncomputable def chain {d : ℕ} (G : GellMann d) (β : ℝ) (n : ℕ) :
    Matrix (Omega d n) (Omega d n) ℂ :=
  chainW G (DaviesMFHeis.metropolis β) n

/-- The stationary measure `π_β(λ) = Tr(ρ Π_λ)`, Eq. (C.3). -/
noncomputable def piβ {d n : ℕ} (β : ℝ) (lam : Omega d n) : ℝ :=
  (Matrix.trace (rho d n β * Pi lam)).re

end MFInterchange



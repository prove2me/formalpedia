-- Prove2me | Definitions.hex_fa.hex_c0.Def_ScroogeSRQC_Main_Stabilizer
-- name    : ScroogeSRQC_Main_Stabilizer
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:30:54.644042+00:00
-- url     : https://prove2.me/theorems/fac0a7d1-93b9-5228-87d7-96b9644b282b
-- title:
--   Paulis, Clifford unitaries, stabilizer states, the stabilizer Scrooge distribution $\mathcal D_\rho$ (Definitions 2–4)
-- statement:
--   This module sets up the stabilizer formalism of Appendix C 1 on a register $Q$ of $n=|Q|$ qubits.
--
--   1. The **signed Pauli operators** are $\pm\sigma_1\otimes\cdots\otimes\sigma_n$ with $\sigma_q\in\{I,X,Y,Z\}$; the **Z-type** ones are $\pm Z(z)=\pm\bigotimes_qZ^{z_q}$, $z\in\{0,1\}^n$. A **Clifford unitary** is a unitary $U$ with $UPU^\dagger$ a signed Pauli for every Pauli $P$.
--   2. The stabilizers of a vector $\psi$ (resp. an operator $\rho$) are the signed Paulis $P$ with $P\psi=\psi$ (resp. $P\rho=\rho$). A **pure stabilizer state** is a unit vector with $2^n$ stabilizers. A **mixed stabilizer state** is $\rho=2^{-n}\sum_{g\in S}g$ for a commuting group $S$ of signed Paulis with $-I\notin S$; "$\rho$ has $2^k$ stabilizers" means $|S|=2^k$.
--   3. The **Z-type stabilizer subgroup local on $A$**, $S^Z_{\psi_A}$ (resp. $S^Z_{\rho_A}$), consists of the Z-type stabilizers acting as the identity off $A$.
--   4. **Definition 2 (stabilizer Scrooge distribution).** For a stabilizer purification $|\Psi\rangle$ of $\rho$ on $Q\sqcup R$ (a pure stabilizer state with $\operatorname{tr}_R|\Psi\rangle\langle\Psi|=\rho$), $\mathcal D_\rho$ is the law of the normalized post-measurement state on $Q$ obtained by applying a uniformly random Clifford unitary $U_R$ to $R$ and measuring $R$ in the computational basis, over the joint randomness of $U_R$ and the outcome $x_R$. The mission's $\mathcal D_\rho$ uses a purification on an $n$-qubit ancilla.
--   5. **Definition 3 (alternative sampler).** Draw a uniformly random stabilizer state $|\varphi\rangle$, repeat while $\rho|\varphi\rangle=0$, and output $\rho|\varphi\rangle/\|\rho|\varphi\rangle\|$; its output law is that of $\rho|\varphi\rangle/\|\rho|\varphi\rangle\|$ for $|\varphi\rangle$ uniform among stabilizer states with $\rho|\varphi\rangle\neq0$.
--   6. **Definition 4.** For $\varepsilon\ge0$, a distribution $\mathcal D'_\rho$ of pure states is a **relative error $\varepsilon$-approximate Scrooge 2-design** w.r.t. $\mathcal D_\rho$ if for every positive semidefinite $O$ on two copies
--   $$(1-\varepsilon)\operatorname{tr}\Big(O\,\mathbb E_{\psi\sim\mathcal D_\rho}|\psi\rangle\langle\psi|^{\otimes2}\Big)\le\operatorname{tr}\Big(O\,\mathbb E_{\psi'\sim\mathcal D'_\rho}|\psi'\rangle\langle\psi'|^{\otimes2}\Big)\le(1+\varepsilon)\operatorname{tr}\Big(O\,\mathbb E_{\psi\sim\mathcal D_\rho}|\psi\rangle\langle\psi|^{\otimes2}\Big).\tag{C21}$$
--
--   These definitions carry Lemmas 2–4, Corollary 1, Theorem 3, Claim 2 and the stabilizer version of the Scrooge Hypothesis.
--
--   **Formalization Note** States of discrete ensembles are rank-one projectors $|\psi\rangle\langle\psi|$ (no global phase) and a discrete ensemble is a finitely supported weight function on them. A uniformly random Clifford unitary of the ancilla, up to its irrelevant global phase, is a uniformly random element of the finite set of conjugation maps $X\mapsto(I\otimes U)X(I\otimes U)^\dagger$. Distributions $\mathcal D'_\rho$ in (C21) are probability measures on state vectors.
-- source:
--   Y. Liu, M. McGinley, T. Schuster, D. Gosset, Conditional dependence and Scrooge ensembles in shallow random quantum circuits, arXiv:2608.12255v1, Appendix C 1, PDF pp. 33–36: Definition 2 (p. 33), Definition 3 (p. 34), Definition 4 and Eq. (C21) (p. 36); Z-type stabilizers PDF p. 4 and p. 35

import Mathlib
import Definitions.hex_17.hex_17.Def_ScroogeSRQC_Main_Basic

/-!
# Pauli operators, Clifford unitaries, stabilizer states and the stabilizer Scrooge distribution

Liu, McGinley, Schuster, Gosset, arXiv:2608.12255v1, Appendix C 1 (PDF pp. 33–37):
Pauli group `±{I,X,Y,Z}^{⊗n}`, Z-type Paulis `±{I,Z}^{⊗n}` (PDF p. 4, p. 38), Clifford unitaries,
pure and mixed stabilizer states ("`ρ` has `2^k` stabilizers"), Z-type stabilizer subgroups local
on a region (PDF p. 35), Definition 2 (stabilizer Scrooge distribution `D_ρ`, PDF p. 33),
Definition 3 (alternative sampler, PDF p. 34) and Definition 4 (relative-error approximate
Scrooge 2-designs, PDF p. 36).

States of discrete ensembles are rank-one projectors `|ψ⟩⟨ψ|` (no global phase), and a discrete
ensemble is a weight function `Matrix ι ι ℂ → ℝ` with finite support.
-/

noncomputable section

namespace ScroogeSRQC.Main

open Matrix MeasureTheory
open scoped Matrix ComplexOrder MatrixOrder

/-! ## Pauli operators -/

/-- The single-qubit Paulis `I, X, Y, Z` (index `0, 1, 2, 3`) in the basis `false = |0⟩`,
`true = |1⟩`: `X = [[0,1],[1,0]]`, `Y = [[0,-i],[i,0]]`, `Z = diag(1,-1)`. -/
def pauli1 : Fin 4 → Matrix Bool Bool ℂ
  | 0 => fun a b => if a = b then 1 else 0
  | 1 => fun a b => if a = b then 0 else 1
  | 2 => fun a b => if a = b then 0 else if a then Complex.I else -Complex.I
  | 3 => fun a b => if a = b then (if a then -1 else 1) else 0

/-- The Pauli string `⊗_q σ_q` on the register `Q`. -/
def pauliStr {Q : Type} [Fintype Q] [DecidableEq Q] (σ : Q → Fin 4) : Matrix (Q → Bool) (Q → Bool) ℂ :=
  fun x y => ∏ q, pauli1 (σ q) (x q) (y q)

/-- The signed Pauli string `±⊗_q σ_q` (sign `-1` when `s = true`). -/
def signedPauli {Q : Type} [Fintype Q] [DecidableEq Q] (s : Bool) (σ : Q → Fin 4) :
    Matrix (Q → Bool) (Q → Bool) ℂ :=
  (if s then (-1 : ℂ) else 1) • pauliStr σ

/-- `M ∈ ±{I,X,Y,Z}^{⊗n}`: a Hermitian Pauli operator with sign `±1`. -/
def IsSignedPauli {Q : Type} [Fintype Q] [DecidableEq Q] (M : Matrix (Q → Bool) (Q → Bool) ℂ) : Prop :=
  ∃ s σ, M = signedPauli s σ

/-- The Z-type Pauli `±Z(z) = ±⊗_q Z^{z_q}` (an element of `±{I,Z}^{⊗n}`). -/
def zPauli {Q : Type} [Fintype Q] [DecidableEq Q] (s : Bool) (z : Q → Bool) : Matrix (Q → Bool) (Q → Bool) ℂ :=
  signedPauli s (fun q => if z q then 3 else 0)

/-- `M ∈ ±{I,Z}^{⊗n}`. -/
def IsZPauli {Q : Type} [Fintype Q] [DecidableEq Q] (M : Matrix (Q → Bool) (Q → Bool) ℂ) : Prop :=
  ∃ s z, M = zPauli s z

/-- A **Clifford unitary**: a unitary that maps every Pauli operator to a signed Pauli operator
under conjugation (it normalizes the Pauli group). -/
def IsClifford {Q : Type} [Fintype Q] [DecidableEq Q] (U : Matrix (Q → Bool) (Q → Bool) ℂ) : Prop :=
  U ∈ Matrix.unitaryGroup (Q → Bool) ℂ ∧ ∀ σ : Q → Fin 4, IsSignedPauli (U * pauliStr σ * Uᴴ)

/-! ## Stabilizers and stabilizer states -/

/-- The stabilizer group of a vector: the signed Paulis `P` with `P|ψ⟩ = |ψ⟩`. -/
def stabGroup {Q : Type} [Fintype Q] [DecidableEq Q] (ψ : (Q → Bool) → ℂ) : Set (Matrix (Q → Bool) (Q → Bool) ℂ) :=
  {M | IsSignedPauli M ∧ M *ᵥ ψ = ψ}

/-- The stabilizers of an operator `ρ`: the signed Paulis `P` with `Pρ = ρ`. For a mixed
stabilizer state `ρ = 2^{-n}Σ_{g∈S} g` these are exactly the elements of `S`, and "`ρ` has `2^k`
stabilizers" means that this set has `2^k` elements (PDF p. 35). -/
def stabOf {Q : Type} [Fintype Q] [DecidableEq Q] (ρ : Matrix (Q → Bool) (Q → Bool) ℂ) :
    Set (Matrix (Q → Bool) (Q → Bool) ℂ) :=
  {M | IsSignedPauli M ∧ M * ρ = ρ}

/-- A **pure stabilizer state** of `n = |Q|` qubits: a unit vector stabilized by `2^n` signed
Paulis. -/
def IsStabState {Q : Type} [Fintype Q] [DecidableEq Q] (ψ : (Q → Bool) → ℂ) : Prop :=
  normSq ψ = 1 ∧ (stabGroup ψ).ncard = 2 ^ Fintype.card Q

/-- The (finite) set of pure stabilizer states of the register `Q`, as projectors `|φ⟩⟨φ|`. -/
def stabProjSet (Q : Type) [Fintype Q] [DecidableEq Q] : Set (Matrix (Q → Bool) (Q → Bool) ℂ) :=
  {Pj | ∃ φ, IsStabState φ ∧ Pj = proj φ}

/-- A **mixed stabilizer state** (PDF p. 33): `ρ = 2^{-n} Σ_{g ∈ S} g` for a commuting group `S`
of signed Paulis not containing `-I`. -/
def IsMixedStab {Q : Type} [Fintype Q] [DecidableEq Q] (ρ : Matrix (Q → Bool) (Q → Bool) ℂ) : Prop :=
  ∃ S : Set (Matrix (Q → Bool) (Q → Bool) ℂ),
    (∀ M ∈ S, IsSignedPauli M) ∧ (1 : Matrix (Q → Bool) (Q → Bool) ℂ) ∈ S ∧
    (∀ M ∈ S, ∀ N ∈ S, M * N ∈ S) ∧ (∀ M ∈ S, ∀ N ∈ S, M * N = N * M) ∧
    (-1 : Matrix (Q → Bool) (Q → Bool) ℂ) ∉ S ∧
    ρ = ((2 : ℂ) ^ Fintype.card Q)⁻¹ • ∑ᶠ M ∈ S, M

/-- The **Z-type stabilizer subgroup of `ψ` local on `S`** (PDF p. 35, `S^Z_{ψ_A}`): the
Z-type Paulis supported on `S` (acting as the identity off `S`) that stabilize `ψ`. -/
def zStabLocal {Q : Type} [Fintype Q] [DecidableEq Q] (ψ : (Q → Bool) → ℂ) (S : Set Q) :
    Set (Matrix (Q → Bool) (Q → Bool) ℂ) :=
  {M | ∃ s z, (∀ q, z q = true → q ∈ S) ∧ M = zPauli s z ∧ M *ᵥ ψ = ψ}

/-- The **Z-type stabilizer subgroup of the operator `ρ` local on `S`** (PDF p. 35, `S^Z_{ρ_A}`):
Z-type Paulis supported on `S` with `Pρ = ρ`. -/
def zStabLocalOf {Q : Type} [Fintype Q] [DecidableEq Q] (ρ : Matrix (Q → Bool) (Q → Bool) ℂ) (S : Set Q) :
    Set (Matrix (Q → Bool) (Q → Bool) ℂ) :=
  {M | ∃ s z, (∀ q, z q = true → q ∈ S) ∧ M = zPauli s z ∧ M * ρ = ρ}

/-- The product `Π_{j ∈ T} g_j` of the operators `g_j` with indices in `T`, in increasing order of
`j` (the order is irrelevant for commuting generators). -/
def subsetProd {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (g : Fin k → Matrix ι ι ℂ)
    (T : Finset (Fin k)) : Matrix ι ι ℂ :=
  (((List.finRange k).filter (fun j => j ∈ T)).map g).prod

/-- The vector `|0^k⟩ ⊗ |φ⟩` on the register `Fin k ⊕ Fin l` (the first `k` qubits in `|0⟩`). -/
def zeroTensor {k l : ℕ} (φ : (Fin l → Bool) → ℂ) : ((Fin k ⊕ Fin l) → Bool) → ℂ :=
  fun x => if (∀ i, x (Sum.inl i) = false) then φ (fun j => x (Sum.inr j)) else 0

/-- The single-qubit Pauli `Z_q` on qubit `q`. -/
def zAt {Q : Type} [Fintype Q] [DecidableEq Q] (q : Q) : Matrix (Q → Bool) (Q → Bool) ℂ :=
  zPauli false (fun q' => decide (q' = q))

/-! ## Discrete ensembles of pure states -/

/-- The uniform distribution on a finite set `X` of states (as a weight function). -/
def unifOn {ι : Type} (X : Set (Matrix ι ι ℂ)) : Matrix ι ι ℂ → ℝ :=
  fun Pj => by classical exact if Pj ∈ X then ((X.ncard : ℝ))⁻¹ else 0

/-- The expectation `E_{Π∼w} f(Π) = Σ_Π w(Π) f(Π)` under a finitely supported weight function. -/
def ensExp {ι : Type} (w : Matrix ι ι ℂ → ℝ) (f : Matrix ι ι ℂ → ℝ) : ℝ :=
  ∑ᶠ Pj, w Pj * f Pj

/-- The probability of an event under a finitely supported weight function. -/
def ensProb {ι : Type} (w : Matrix ι ι ℂ → ℝ) (E : Matrix ι ι ℂ → Prop) : ℝ :=
  ∑ᶠ Pj, by classical exact if E Pj then w Pj else 0

/-- `tr(O Π^{⊗k})` for a `k`-copy operator `O` and an operator `Π` (real part). For
`Π = |ψ⟩⟨ψ|` this is `kMoment k O ψ`. -/
def projMoment {ι : Type} [Fintype ι] (k : ℕ) (O : Matrix (Fin k → ι) (Fin k → ι) ℂ)
    (Pj : Matrix ι ι ℂ) : ℝ :=
  (∑ a, ∑ b, O a b * ∏ c, Pj (b c) (a c)).re

/-! ## The stabilizer Scrooge distribution (Definition 2) -/

/-- The partial trace over the ancilla `R` of an operator on `Q ⊔ R`. -/
def ptraceR {Q R : Type} [Fintype R] [DecidableEq R] (M : Matrix ((Q ⊕ R) → Bool) ((Q ⊕ R) → Bool) ℂ) :
    Matrix (Q → Bool) (Q → Bool) ℂ :=
  fun a a' => ∑ c : R → Bool, M (Sum.elim a c) (Sum.elim a' c)

/-- `I_Q ⊗ U` for an operator `U` on the ancilla `R`. -/
def liftR {Q R : Type} [Fintype Q] [DecidableEq Q] (U : Matrix (R → Bool) (R → Bool) ℂ) :
    Matrix ((Q ⊕ R) → Bool) ((Q ⊕ R) → Bool) ℂ :=
  fun x y => if (fun q => x (Sum.inl q)) = (fun q => y (Sum.inl q)) then
    U (fun r => x (Sum.inr r)) (fun r => y (Sum.inr r)) else 0

/-- A **stabilizer purification** of `ρ` on `Q ⊔ R`: a pure stabilizer state `Ψ` with
`tr_R |Ψ⟩⟨Ψ| = ρ` (PDF p. 33, Definition 2). -/
def IsStabPurification {Q R : Type} [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R]
    (ρ : Matrix (Q → Bool) (Q → Bool) ℂ) (Ψ : ((Q ⊕ R) → Bool) → ℂ) : Prop :=
  IsStabState Ψ ∧ ptraceR (proj Ψ) = ρ

/-- The (finite) set of conjugation maps `X ↦ (I ⊗ U) X (I ⊗ U)†` by Clifford unitaries `U` of the
ancilla. A uniformly random Clifford unitary, up to its irrelevant global phase, is a uniformly
random element of this set. -/
def cliffordAdR (Q R : Type) [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R] :
    Set (Matrix ((Q ⊕ R) → Bool) ((Q ⊕ R) → Bool) ℂ →
      Matrix ((Q ⊕ R) → Bool) ((Q ⊕ R) → Bool) ℂ) :=
  {Φ | ∃ U : Matrix (R → Bool) (R → Bool) ℂ, IsClifford U ∧
    Φ = fun X => liftR (Q := Q) U * X * (liftR (Q := Q) U)ᴴ}

/-- The unnormalized post-measurement operator on `Q` after the outcome `x` on the ancilla:
`⟨x|_R M |x⟩_R`. -/
def postMeasR {Q R : Type} (M : Matrix ((Q ⊕ R) → Bool) ((Q ⊕ R) → Bool) ℂ) (x : R → Bool) :
    Matrix (Q → Bool) (Q → Bool) ℂ :=
  fun a a' => M (Sum.elim a x) (Sum.elim a' x)

/-- **Definition 2 (stabilizer Scrooge distribution), for a given stabilizer purification `Ψ`**
(PDF p. 33): the law of the normalized post-measurement state on `Q` obtained by applying a
uniformly random Clifford unitary to the ancilla `R` of `Ψ` and measuring `R` in the
computational basis, over the joint randomness of the Clifford and the outcome. -/
def stabScroogeOf {Q R : Type} [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R]
    (Ψ : ((Q ⊕ R) → Bool) → ℂ) : Matrix (Q → Bool) (Q → Bool) ℂ → ℝ :=
  fun Pj => ((cliffordAdR Q R).ncard : ℝ)⁻¹ *
    ∑ᶠ Φ ∈ cliffordAdR Q R, ∑ x : R → Bool,
      let M := postMeasR (Φ (proj Ψ)) x
      by classical exact
        if M.trace ≠ 0 ∧ (M.trace)⁻¹ • M = Pj then (M.trace).re else 0

/-- **The stabilizer Scrooge distribution `D_ρ`** of an `n`-qubit mixed stabilizer state `ρ`
(Definition 2, PDF p. 33), built from a stabilizer purification on an `n`-qubit ancilla
(which exists for every mixed stabilizer state); `0` if `ρ` has no such purification. -/
def stabScrooge {Q : Type} [Fintype Q] [DecidableEq Q] (ρ : Matrix (Q → Bool) (Q → Bool) ℂ) :
    Matrix (Q → Bool) (Q → Bool) ℂ → ℝ := by
  classical
  exact if h : ∃ Ψ : ((Q ⊕ Q) → Bool) → ℂ, IsStabPurification ρ Ψ then
    stabScroogeOf (Classical.choose h) else fun _ => 0

/-- **Definition 3 (alternative stabilizer Scrooge sampler)** (PDF p. 34), as the law of its
output: draw a uniformly random stabilizer state `|φ⟩`, condition on `ρ|φ⟩ ≠ 0` (the rejection
loop), and output `ρ|φ⟩/‖ρ|φ⟩‖`, i.e. the projector `ρ|φ⟩⟨φ|ρ / tr(ρ|φ⟩⟨φ|ρ)`. -/
def sampler3 {Q : Type} [Fintype Q] [DecidableEq Q] (ρ : Matrix (Q → Bool) (Q → Bool) ℂ) :
    Matrix (Q → Bool) (Q → Bool) ℂ → ℝ :=
  let X := {φ ∈ stabProjSet Q | ρ * φ * ρ ≠ 0}
  fun Pj => ((X.ncard : ℝ))⁻¹ *
    ∑ᶠ φ ∈ X, by classical exact if ((ρ * φ * ρ).trace)⁻¹ • (ρ * φ * ρ) = Pj then 1 else 0

/-! ## Relative-error approximate Scrooge 2-designs (Definition 4) -/

/-- Eq. (C21) (PDF p. 36) for a single observable `O` on two copies: the second moment of the
distribution `μ` of pure states is within relative error `ε` of that of `D_ρ`,
`(1-ε) tr(O E_{D_ρ}|ψ⟩⟨ψ|^{⊗2}) ≤ tr(O E_{μ}|ψ'⟩⟨ψ'|^{⊗2}) ≤ (1+ε) tr(O E_{D_ρ}|ψ⟩⟨ψ|^{⊗2})`. -/
def SatisfiesC21 {Q : Type} [Fintype Q] [DecidableEq Q] (ε : ℝ)
    (ρ : Matrix (Q → Bool) (Q → Bool) ℂ) (μ : Measure (EuclideanSpace ℂ (Q → Bool)))
    (O : Matrix (Fin 2 → Q → Bool) (Fin 2 → Q → Bool) ℂ) : Prop :=
  (1 - ε) * ensExp (stabScrooge ρ) (projMoment 2 O) ≤ ∫ ψ, kMoment 2 O (fun x => ψ x) ∂μ ∧
    ∫ ψ, kMoment 2 O (fun x => ψ x) ∂μ ≤ (1 + ε) * ensExp (stabScrooge ρ) (projMoment 2 O)

/-- **Definition 4** (PDF p. 36): `μ` is a relative error `ε`-approximate Scrooge 2-design with
respect to `D_ρ` if (C21) holds for every positive semidefinite `2^{2n} × 2^{2n}` matrix `O`. -/
def IsApproxScrooge2Design {Q : Type} [Fintype Q] [DecidableEq Q] (ε : ℝ)
    (ρ : Matrix (Q → Bool) (Q → Bool) ℂ) (μ : Measure (EuclideanSpace ℂ (Q → Bool))) : Prop :=
  0 ≤ ε ∧ ∀ O : Matrix (Fin 2 → Q → Bool) (Fin 2 → Q → Bool) ℂ, O.PosSemidef → SatisfiesC21 ε ρ μ O

end ScroogeSRQC.Main



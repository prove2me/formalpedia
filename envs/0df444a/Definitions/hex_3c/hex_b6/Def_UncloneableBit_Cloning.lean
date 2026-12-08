-- Prove2me | Definitions.hex_3c.hex_b6.Def_UncloneableBit_Cloning
-- name    : UncloneableBit_Cloning
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T04:55:55.525478+00:00
-- url     : https://prove2.me/theorems/3cb62cc3-232b-5583-9c8d-ec1440cecf05
-- title:
--   QECMs, cloning attacks, success probability $\mathfrak c(Q,A)$, cloning value $\mathfrak c(Q)$, the Haar-measure encryption $Q_{\mathcal U(d),2}$, unitarily-invariant, symmetric and pure attacks
-- statement:
--   - A **QECM** $Q=(K,X,A,\mu,\{\sigma^k_x\})$ consists of keys $K$ with key distribution $\mu$, finite messages $X$, a ciphertext register $A$ and ciphertexts $\sigma^k_x$. It is valid when $\mu$ is a probability measure, each $\sigma^k_x$ is a state and $k\mapsto\sigma^k_x$ is measurable; correct when $\operatorname{Tr}(\sigma^k_x\sigma^k_{x'})=0$ for $x\ne x'$.
--   - A **cloning attack** $(B,C,\{B^k_x\},\{C^k_x\},\Phi)$ on $Q$: finite registers $B$, $C$; for every key, POVMs $\{B^k_x\}_x$ on $\mathbb C^B$ and $\{C^k_x\}_x$ on $\mathbb C^C$, measurable in $k$; a channel $\Phi:B(\mathbb C^A)\to B(\mathbb C^{B}\otimes\mathbb C^C)$.
--   - **Success probability** $\mathfrak c(Q,A)=\int\frac1{|X|}\sum_x\operatorname{Tr}[(B^k_x\otimes C^k_x)\Phi(\sigma^k_x)]\,d\mu(k)$, and **cloning value** $\mathfrak c(Q)=\sup_A\mathfrak c(Q,A)$ over attacks on $\mathbb C^b,\mathbb C^c$ for all $b,c\in\mathbb N$.
--   - The **$d$-dimensional Haar-measure encryption** $Q_{\mathcal U(d),2}$, $d=2k$: $A=\{0,1\}\times[k]$, keys $U\in\mathcal U(\mathbb C^A)$ Haar distributed, messages $\{0,1\}$, ciphertexts $U\sigma_xU^\dagger$ with $\sigma_x=\frac2d|x\rangle\langle x|\otimes I$.
--   - For attacks on $Q_{\mathcal U(d),2}$: **invariant under** $\pi_B,\pi_C$ when $B^U_x=\pi_B(U)B^I_x\pi_B(U)^\dagger$ and $C^U_x=\pi_C(U)C^I_x\pi_C(U)^\dagger$; **unitarily invariant** when this holds for some continuous unitary representations; **symmetric** (Lemma 2) when $B=C$ and $B^U_x=C^U_x$; **symmetric unitarily invariant** when $B=C$, $\pi_B=\pi_C$ and $B^I_x=C^I_x$; **pure** (Corollary 4) when $B^I_0$ is a projector and $\Phi(\rho)=V\rho V^\dagger$ for an isometry $V$.
--
--   **Formalization Note** The trace in $\mathfrak c(Q,A)$ is real for every attack; its real part is integrated. Measurability is entrywise. Nothing is required of $\Phi$ in the invariance notions.
-- source:
--   Bhattacharyya, Broadbent and Culf, arXiv:2603.08916v2, Definitions 3-5, pp. 24-25; Definition 1, p. 3; Definition 2, p. 6; Lemma 2, p. 6; Corollary 4, p. 8

import Mathlib
import Definitions.hex_bf.hex_90.Def_UncloneableBit_Quantum

set_option autoImplicit false

open Matrix ComplexOrder Kronecker MeasureTheory QAdvFew.PoQOracle.Supplement

/-!
Quantum encryptions of classical messages, cloning attacks, their success probability and the
cloning value (Bhattacharyya–Broadbent–Culf, arXiv:2603.08916v2, Definitions 3, 4, 5, pp. 24-25),
the `d`-dimensional Haar-measure encryption `Q_{U(d),2}` (Definition 1, p. 3) and the
unitarily-invariant and symmetric cloning attacks of Definition 2 (p. 6).

Every register is finite and every Hilbert space finite-dimensional (p. 22): Bob's and Charlie's
registers are `Fin b`, `Fin c`, and the cloning value is the supremum over attacks of every finite
dimension.
-/

namespace UncloneableBit

/-- A quantum encryption of classical messages (QECM, Definition 3, p. 24)
`Q = (K, X, A, µ, {σ^k_x})`: keys `K` with key distribution `µ`, finite messages `X`, the
ciphertext register `A`, and the ciphertext `σ^k_x` of message `x` under key `k`. The conditions
(probability measure, density operators, measurable key dependence) are `QECM.IsValid`. -/
structure QECM (K X A : Type) [MeasurableSpace K] where
  /-- The key distribution `µ`. -/
  μ : Measure K
  /-- The encryption `σ^k_x` of message `x` with key `k`. -/
  σ : K → X → Matrix A A ℂ

/-- The conditions of Definition 3: `µ` is a probability measure, each `σ^k_x` is a density
operator, and `k ↦ σ^k_x` is measurable (entrywise). -/
def QECM.IsValid {K X A : Type} [MeasurableSpace K] [Fintype A] (Q : QECM K X A) : Prop :=
  IsProbabilityMeasure Q.μ ∧ (∀ k x, IsDensity (Q.σ k x)) ∧
    ∀ x i j, Measurable fun k => Q.σ k x i j

/-- Correctness (Definition 4, p. 24, in its equivalent orthogonality form): for every key the
ciphertexts of distinct messages are orthogonal, `Tr(σ^k_x σ^k_{x'}) = 0`. -/
def QECM.IsCorrect {K X A : Type} [MeasurableSpace K] [Fintype A] (Q : QECM K X A) : Prop :=
  ∀ k x x', x ≠ x' → (Q.σ k x * Q.σ k x').trace = 0

/-- A cloning attack (Definition 5, p. 24) `A = (B, C, {B^k_x}, {C^k_x}, Φ)` against the QECM `Q`
with Bob's register `B` and Charlie's register `C`: for each key `k` POVMs `{B^k_x}_x` on `H_B`
and `{C^k_x}_x` on `H_C`, depending measurably on the key (as required in the proof of Lemma 2,
p. 6), and a cloning channel `Φ : B(H_A) → B(H_B ⊗ H_C)`. -/
structure CloningAttack {K X A : Type} [MeasurableSpace K] [Fintype X] [Fintype A] [DecidableEq A]
    (Q : QECM K X A) (B C : Type) [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] where
  /-- Bob's measurement `B^k_x`. -/
  Bm : K → X → Matrix B B ℂ
  /-- Charlie's measurement `C^k_x`. -/
  Cm : K → X → Matrix C C ℂ
  /-- The cloning channel `Φ`. -/
  Φ : MatrixMap A (B × C) ℂ
  povmB : ∀ k, IsPOVM (Bm k)
  povmC : ∀ k, IsPOVM (Cm k)
  measB : ∀ x i j, Measurable fun k => Bm k x i j
  measC : ∀ x i j, Measurable fun k => Cm k x i j
  channel : IsChannel Φ

/-- The success probability (Eq. (2), p. 24)
`c(Q, A) = ∫ (1/|X|) ∑_x Tr[(B^k_x ⊗ C^k_x) Φ(σ^k_x)] dµ(k)`. -/
noncomputable def successProb {K X A : Type} [MeasurableSpace K] [Fintype X] [Fintype A]
    [DecidableEq A] {Q : QECM K X A} {B C : Type} [Fintype B] [DecidableEq B] [Fintype C]
    [DecidableEq C] (att : CloningAttack Q B C) : ℝ :=
  ∫ k, (1 / (Fintype.card X : ℝ)) *
    ∑ x, (((att.Bm k x ⊗ₖ att.Cm k x) * att.Φ (Q.σ k x)).trace).re ∂Q.μ

/-- The cloning value `c(Q) = sup_A c(Q, A)` (p. 24), the supremum over cloning attacks of every
finite dimension (Bob's register `Fin b`, Charlie's `Fin c`, all `b, c ∈ ℕ`). For a valid QECM the
set is nonempty and contained in `[0, 1]`, so this is the true supremum. -/
noncomputable def cloningValue {K X A : Type} [MeasurableSpace K] [Fintype X] [Fintype A]
    [DecidableEq A] (Q : QECM K X A) : ℝ :=
  sSup {p : ℝ | ∃ (b c : ℕ) (att : CloningAttack Q (Fin b) (Fin c)), successProb att = p}

/-- `σ_x = (2/d)|x⟩⟨x| ⊗ I` on `H_A = ℂ² ⊗ ℂ^{d/2}` with `d = 2k` (Definition 1, p. 3), so
`2/d = 1/k`. -/
noncomputable def sigma (k : ℕ) (x : Fin 2) : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ :=
  (1 / (k : ℂ)) • Abit k x

/-- The `d`-dimensional Haar-measure encryption of a bit `Q_{U(d),2}` (Definition 1, p. 3), for
`d = 2k`: keys `U ∈ U(H_A)`, `H_A = ℂ^{{0,1} × [k]}`, Haar distributed, messages `{0,1}`, and
ciphertext `U σ_x U†`. -/
noncomputable def haarQECM (k : ℕ) :
    QECM (Matrix.unitaryGroup (Fin 2 × Fin k) ℂ) (Fin 2) (Fin 2 × Fin k) where
  μ := haarU (Fin 2 × Fin k)
  σ := fun U x => (U : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ) * sigma k x *
    star (U : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ)

section Invariance

variable {A X : Type} [Fintype A] [DecidableEq A] [Fintype X]
  {Q : QECM (Matrix.unitaryGroup A ℂ) X A}
  {B C : Type} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]

/-- The attack's measurements are covariant under the given representations `π_B`, `π_C`
(Definition 2, p. 6): `B^U_x = π_B(U) B^I_x π_B(U)†` and `C^U_x = π_C(U) C^I_x π_C(U)†`. -/
def CloningAttack.IsInvariantWith (att : CloningAttack Q B C)
    (πB : Matrix.unitaryGroup A ℂ → Matrix B B ℂ) (πC : Matrix.unitaryGroup A ℂ → Matrix C C ℂ) :
    Prop :=
  ∀ U x, att.Bm U x = πB U * att.Bm 1 x * star (πB U) ∧
    att.Cm U x = πC U * att.Cm 1 x * star (πC U)

/-- A unitarily-invariant cloning attack (Definition 2, p. 6): there are continuous unitary
representations `π_B`, `π_C` of `U(d)` on `H_B`, `H_C` with `B^U_x = π_B(U)B^I_xπ_B(U)†` and
`C^U_x = π_C(U)C^I_xπ_C(U)†`. Nothing is required of `Φ`. -/
def CloningAttack.IsUnitarilyInvariant (att : CloningAttack Q B C) : Prop :=
  ∃ (πB : Matrix.unitaryGroup A ℂ → Matrix B B ℂ) (πC : Matrix.unitaryGroup A ℂ → Matrix C C ℂ),
    IsUnitaryRep πB ∧ IsUnitaryRep πC ∧ att.IsInvariantWith πB πC

/-- A symmetric cloning attack `(H, {B^U_x}, Φ)` (Lemma 2, p. 6): Bob and Charlie have the same
register and the same measurements `B^U_x = C^U_x`. -/
def CloningAttack.IsSymmetric (att : CloningAttack Q B B) : Prop :=
  ∀ U x, att.Bm U x = att.Cm U x

/-- A symmetric unitarily-invariant cloning attack `(H_B, {B^I_x}, π_B, Φ)` (Definition 2, p. 6):
Bob and Charlie have the same register, the same representation `π = π_B = π_C` and the same
reference measurement `B^I_x = C^I_x`. -/
def CloningAttack.IsSymmetricUnitarilyInvariant (att : CloningAttack Q B B) : Prop :=
  ∃ π : Matrix.unitaryGroup A ℂ → Matrix B B ℂ,
    IsUnitaryRep π ∧ (∀ x, att.Cm 1 x = att.Bm 1 x) ∧ att.IsInvariantWith π π

/-- A pure attack (Corollary 4, p. 8): `B^I_0` is a projector and `Φ(ρ) = VρV†` for an isometry
`V : H_A → H_B ⊗ H_C`. -/
def CloningAttack.IsPure (att : CloningAttack Q B C) (x₀ : X) : Prop :=
  IsProjector (att.Bm 1 x₀) ∧
    ∃ V : Matrix (B × C) A ℂ, Vᴴ * V = 1 ∧ ∀ ρ, att.Φ ρ = V * ρ * Vᴴ

end Invariance

end UncloneableBit



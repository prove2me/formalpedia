-- Prove2me | Definitions.hex_4a.hex_cc.Def_PrivCapNonAdd_Basic
-- name    : PrivCapNonAdd_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:34:24.734845+00:00
-- url     : https://prove2.me/theorems/4acc12b4-a813-5c82-8242-23b4b62a5298
-- title:
--   Operators, entropy in bits, Stinespring isometries and complementary channels, Haar measure on $U(\mathbb C^n)$
-- statement:
--   Finite-dimensional Hilbert spaces are $\mathbb C^a$ for finite types $a$ and operators are $a\times a$ complex matrices.
--
--   * A **density operator** is positive semidefinite with trace one.
--   * The **von Neumann entropy** in bits is $H(\rho)=-\operatorname{Tr}\rho\log_2\rho=\sum_\lambda-\lambda\log_2\lambda$ over the eigenvalues ($0\log0=0$; "log is always the binary logarithm", p. 1). The same spectral sum is used for blocks of block-diagonal operators. The **Shannon entropy** $H(p)=-\sum_jp_j\log_2p_j$ and the **binary entropy** $H(q,1-q)$ are in bits too.
--   * A **channel** $\mathcal N$ is given by an isometry $V:A\to B\otimes E$ ($V^\dagger V=\mathbb 1$): $\mathcal N(\rho)=\operatorname{Tr}_EV\rho V^\dagger$, with **complementary channel** $\tilde{\mathcal N}(\rho)=\operatorname{Tr}_BV\rho V^\dagger$ (p. 1). Kraus operators $K_l$ give the isometry $|\psi\rangle\mapsto\sum_lK_l|\psi\rangle\otimes|l\rangle$. Tensor products of isometries group the outputs and the environments.
--   * Further notation: partial traces, the tensor product $X\otimes Y$ of operators, $\mathrm{id}\otimes\Phi$ acting blockwise on the second factor, normalization $X/\operatorname{Tr}X$, and the canonical purification $|\varphi_\rho\rangle=\sum_{r,q}(\sqrt\rho)_{qr}|r\rangle_R|q\rangle_A$ with the reference $R$ a copy of $A$.
--   * The **normalized Haar measure** on the unitary group $U(\mathbb C^n)$ (compact, with the Borel $\sigma$-algebra) is Mathlib's Haar measure normalized to total mass one (p. 5, "Haar-distributed random unitary").
--
--   **Formalization Note** The entropy is $\operatorname{Re}\operatorname{Tr}(\mathrm{cfc}(\mathrm{negMulLog})\,X)/\ln2$. This is the paper's $H$ for density operators, and for positive blocks it is the spectral sum. No published definition is reused. The published von Neumann entropies are either in nats or tied to another carrier, and this paper's labelled-channel quantities need all of these objects together (captain brief hard rule 7). The Haar construction follows the pattern of a published definition (`AgainstProb_Haar`), restated here for an arbitrary finite index type.
-- source:
--   K. Li, A. Winter, X. Zou, G.-C. Guo, The private capacity of quantum channels is not additive, arXiv:0903.4308v2, p. 1 (channels via isometries, binary logarithm), p. 5 (Haar-random unitary)

import Mathlib

/-!
# Finite-dimensional quantum operations, entropy in bits, Stinespring isometries, Haar measure

Li, Winter, Zou, Guo, *The private capacity of quantum channels is not additive*,
arXiv:0903.4308v2, p. 1 (channels via isometries, entropy with `log` the binary logarithm),
p. 5 (Haar-distributed unitaries).

* Hilbert spaces are `ℂ^a` for finite types `a`; operators are `Matrix a a ℂ`.
* A channel `𝒩` is given by an isometry `V : A → B ⊗ E` (a matrix `Matrix (b × e) a ℂ` with
  `V† V = 1`), `𝒩(ρ) = Tr_E VρV†`, and its complement `𝒩̃(ρ) = Tr_B VρV†` (p. 1).
* Entropies are von Neumann entropies in bits, `H(ρ) = −Tr ρ log₂ ρ` (p. 1).
* `haarU n` is the normalized Haar measure on the unitary group `U(ℂ^n)` (p. 5).
-/

open Matrix MeasureTheory
open scoped ComplexOrder

noncomputable section

namespace PrivCapNonAdd

variable {a b e x : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype e] [DecidableEq e] [Fintype x] [DecidableEq x]

/-- A map from operators on `ℂ^a` to operators on `ℂ^b`. -/
abbrev Op (a b : Type) [Fintype a] [Fintype b] := Matrix a a ℂ → Matrix b b ℂ

/-- A density operator (quantum state): positive semidefinite with trace one. -/
def IsDensity (ρ : Matrix a a ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- Von Neumann entropy in bits, `H(X) = −Tr X log₂ X = Σ_λ −λ log₂ λ` over the eigenvalues of the
Hermitian operator `X` (with `0 log 0 = 0`; for a positive operator of trace `t ≠ 1` this is the
same spectral sum, as used for blocks of block-diagonal states). -/
def entropy (X : Matrix a a ℂ) : ℝ :=
  (Matrix.trace (cfc Real.negMulLog X)).re / Real.log 2

/-- Shannon entropy in bits of a function `p : a → ℝ`, `H(p) = −Σ_j p_j log₂ p_j`
(`0 log 0 = 0`). -/
def shannon (p : a → ℝ) : ℝ :=
  (∑ j, Real.negMulLog (p j)) / Real.log 2

/-- Binary entropy in bits, `H(q, 1 − q) = −q log₂ q − (1 − q) log₂ (1 − q)`. -/
def binEntropy (q : ℝ) : ℝ :=
  (Real.negMulLog q + Real.negMulLog (1 - q)) / Real.log 2

/-- Normalization `X / Tr X` (the operator `0` when `Tr X = 0`). -/
def normalize (X : Matrix a a ℂ) : Matrix a a ℂ :=
  (Matrix.trace X)⁻¹ • X

/-- Partial trace over the second factor: `Tr_2 X` on `ℂ^a ⊗ ℂ^e`. -/
def ptrace2 (X : Matrix (a × e) (a × e) ℂ) : Matrix a a ℂ :=
  fun i j => ∑ k, X (i, k) (j, k)

/-- Partial trace over the first factor: `Tr_1 X` on `ℂ^a ⊗ ℂ^e`. -/
def ptrace1 (X : Matrix (a × e) (a × e) ℂ) : Matrix e e ℂ :=
  fun i j => ∑ k, X (k, i) (k, j)

/-- Tensor product of operators `X ⊗ Y` on `ℂ^a ⊗ ℂ^b`. -/
def kron (X : Matrix a a ℂ) (Y : Matrix b b ℂ) : Matrix (a × b) (a × b) ℂ :=
  kroneckerMap (· * ·) X Y

/-- `id_x ⊗ Φ`: a map `Φ` applied to the second factor of `ℂ^x ⊗ ℂ^a`, block by block:
`(id ⊗ Φ)(X)_{(i,k),(j,l)} = Φ(X_{(i,·),(j,·)})_{k,l}` (the extension of a linear `Φ`). -/
def idTensor (x : Type) (Φ : Op a b) : Matrix (x × a) (x × a) ℂ → Matrix (x × b) (x × b) ℂ :=
  fun X i j => Φ (fun k l => X (i.1, k) (j.1, l)) i.2 j.2

/-- An isometry `V : ℂ^a → ℂ^b ⊗ ℂ^e`, i.e. `V† V = 1`. -/
def IsIsometry (V : Matrix (b × e) a ℂ) : Prop :=
  Vᴴ * V = 1

/-- The channel of an isometry, `𝒩(ρ) = Tr_E V ρ V†` (p. 1). -/
def channelOf (V : Matrix (b × e) a ℂ) : Op a b :=
  fun ρ => ptrace2 (V * ρ * Vᴴ)

/-- The complementary channel of an isometry, `𝒩̃(ρ) = Tr_B V ρ V†` (p. 1). -/
def complOf (V : Matrix (b × e) a ℂ) : Op a e :=
  fun ρ => ptrace1 (V * ρ * Vᴴ)

/-- The Stinespring isometry `|ψ⟩ ↦ Σ_l K_l|ψ⟩ ⊗ |l⟩` of a family of Kraus operators
`K_l : ℂ^a → ℂ^b`; it is an isometry iff `Σ_l K_l† K_l = 1`, and its channel is
`ρ ↦ Σ_l K_l ρ K_l†`. -/
def krausIso {ι : Type} [Fintype ι] (K : ι → Matrix b a ℂ) : Matrix (b × ι) a ℂ :=
  fun p j => K p.2 p.1 j

/-- Tensor product of two isometries `V₁ ⊗ V₂ : ℂ^{a₁} ⊗ ℂ^{a₂} → (ℂ^{b₁} ⊗ ℂ^{b₂}) ⊗ (ℂ^{e₁} ⊗ ℂ^{e₂})`,
with the outputs and the environments grouped. -/
def isoTensor {a₁ a₂ b₁ b₂ e₁ e₂ : Type} (V₁ : Matrix (b₁ × e₁) a₁ ℂ) (V₂ : Matrix (b₂ × e₂) a₂ ℂ) :
    Matrix ((b₁ × b₂) × (e₁ × e₂)) (a₁ × a₂) ℂ :=
  fun p q => V₁ (p.1.1, p.2.1) q.1 * V₂ (p.1.2, p.2.2) q.2

/-- Tensor product `⊗_{i < n} V_i` of `n` isometries, with the outputs and the environments grouped. -/
def isoPi {n : ℕ} {a b e : Type} (V : Fin n → Matrix (b × e) a ℂ) :
    Matrix ((Fin n → b) × (Fin n → e)) (Fin n → a) ℂ :=
  fun p q => ∏ i, V i (p.1 i, p.2 i) (q i)

/-- The canonical purification `|φ_ρ⟩ = Σ_{r,q} (√ρ)_{q r} |r⟩_R |q⟩_A` of `ρ` on `R A` with the
reference `R` a copy of `A`, as the projector `|φ_ρ⟩⟨φ_ρ|`; `Tr_R |φ_ρ⟩⟨φ_ρ| = ρ` for a density `ρ`. -/
def purification (ρ : Matrix a a ℂ) : Matrix (a × a) (a × a) ℂ :=
  vecMulVec (fun p : a × a => (cfc Real.sqrt ρ) p.2 p.1)
    (star (fun p : a × a => (cfc Real.sqrt ρ) p.2 p.1))

/-! ## The unitary group and its normalized Haar measure -/

/-- The unitary group `U(ℂ^n)`. -/
abbrev Ud (n : Type) [Fintype n] [DecidableEq n] : Type := Matrix.unitaryGroup n ℂ

/-- The Borel σ-algebra on `U(ℂ^n)`. -/
instance instMeasurableSpaceUd (n : Type) [Fintype n] [DecidableEq n] : MeasurableSpace (Ud n) :=
  borel _

instance instBorelSpaceUd (n : Type) [Fintype n] [DecidableEq n] : BorelSpace (Ud n) := ⟨rfl⟩

/-- `U(ℂ^n)` is compact: it is closed and its entries are bounded by one. -/
instance instCompactSpaceUd (n : Type) [Fintype n] [DecidableEq n] : CompactSpace (Ud n) := by
  refine isCompact_iff_compactSpace.mp ?_
  have hc : IsCompact (Set.pi Set.univ fun _ : n => Set.pi Set.univ fun _ : n =>
      Metric.closedBall (0 : ℂ) 1 : Set (Matrix n n ℂ)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  refine IsCompact.of_isClosed_subset hc isClosed_unitary ?_
  intro A hA i _ j _
  simpa using entry_norm_bound_of_unitary hA i j

/-- The normalized Haar measure on `U(ℂ^n)` (p. 5: "Haar-distributed random unitary"). -/
def haarU (n : Type) [Fintype n] [DecidableEq n] : Measure (Ud n) := Measure.haarMeasure ⊤

/-- `haarU n` is a probability measure. -/
instance instIsProbabilityMeasureHaarU (n : Type) [Fintype n] [DecidableEq n] :
    IsProbabilityMeasure (haarU n) := by
  constructor
  simpa [haarU] using Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (Ud n)))

/-- `haarU n` is left invariant (a Haar measure). -/
instance instIsHaarMeasureHaarU (n : Type) [Fintype n] [DecidableEq n] :
    (haarU n).IsHaarMeasure :=
  Measure.isHaarMeasure_haarMeasure _

/-- Conjugation `U X U†` by a unitary. -/
def conj {n : Type} [Fintype n] [DecidableEq n] (U : Ud n) (X : Matrix n n ℂ) : Matrix n n ℂ :=
  (U : Matrix n n ℂ) * X * (U : Matrix n n ℂ)ᴴ

end PrivCapNonAdd



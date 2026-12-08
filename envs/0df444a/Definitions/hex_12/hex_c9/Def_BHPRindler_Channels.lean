-- Prove2me | Definitions.hex_12.hex_c9.Def_BHPRindler_Channels
-- name    : BHPRindler_Channels
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:44:29.481578+00:00
-- url     : https://prove2.me/theorems/12c90219-5c2e-55db-b772-bd0700061ea2
-- title:
--   Countable Kraus channels, ampliation, isometric extensions, complementary channels, coherent and mutual information, covariance (Def. 16), conjugate degradability (Def. 18)
-- statement:
--   An operator on $\ell^2(\iota)$ (orthonormal basis indexed by a finite or countable type $\iota$) is its matrix; bipartite systems are product types with the left factor first, and sums over infinite index sets are `tsum`s.
--
--   * A **quantum channel** from $\ell^2(\iota)$ to $\ell^2(\kappa)$ (`KrausChannel ι κ`) is a countable Kraus family $K_m:\ell^2(\iota)\to\ell^2(\kappa)$, $m\in\mathbb N$, with $\sum_m K_m^\dagger K_m=I$ stated entrywise as an unconditional sum over $(m,a)$; it acts by $\Phi(X)_{ab}=\sum_m\sum_i K_m(a,i)\sum_jX_{ij}\overline{K_m(b,j)}$. Every CPTP map on trace-class operators of a separable space has this form; finite Kraus families are included.
--   * $(\mathrm{id}_R\otimes\Phi)(Y)$ applies $\Phi$ to each block $Y_{rr'}$ (`idTensor`).
--   * $\Phi_R=|\Phi\rangle\langle\Phi|$, $|\Phi\rangle=|R|^{-1/2}\sum_x|x\rangle|x\rangle$ on $R\otimes R'$ (so $\Phi_{2^k}$ for $R=\mathrm{Fin}\,2^k$), and $\pi_R=I/|R|$.
--   * For a linear map $V:\mathbb C^\kappa\to\ell^2(\alpha\times\gamma)$: the channel $X\mapsto\operatorname{Tr}_\gamma VXV^\dagger$, its **complementary channel** $X\mapsto\operatorname{Tr}_\alpha VXV^\dagger$ (p. 8: $E_c(\cdot)=\operatorname{Tr}_E U_E\cdot U_E^\dagger$), and $V^{\otimes n}$.
--   * $V:\mathbb C^a\to\mathbb C^b\otimes\mathbb C^c$ is an **isometric extension** of a finite-dimensional channel $N$ (Definition 3) if $V^\dagger V=I$ and $N(X)=\operatorname{Tr}_cVXV^\dagger$; then $N_c(X)=\operatorname{Tr}_bVXV^\dagger$.
--   * Coherent information $I(A'\rangle B)_\rho=H(B)_\rho-H(A'B)_\rho$ (bits, finite dimensions); the partial trace over a possibly infinite right factor; and $I(A';C)_\rho=H(A')+H(C)-H(A'C)$ for $A'$ finite and $C$ possibly infinite, from $[0,\infty]$-valued entropies (theorems using it assert finiteness).
--   * **Definition 16.** $K$ is covariant for representations $r_1,r_2$ of $G$ if $K(r_1(g)\rho r_1(g)^\dagger)=r_2(g)K(\rho)r_2(g)^\dagger$ for all $g$ and all density matrices $\rho$ (68).
--   * **Definition 18.** $E$ (with complementary channel $E_c$) is **conjugate degradable** if some channel $\check D$ satisfies $\check D\circ E=C\circ E_c$ (72), $C$ the entrywise complex conjugation in the fixed bases, required on density matrices.
--
--   **Formalization Note** Published definitions are reused (WildeQIT_QChannel, ZeroCapacityChannels_Basics, DepolGaussian_Operators). A new channel type is needed because the published channel types require finite output and input, while the Unruh channel has a countably infinite output and decoders act on it. In Definition 18 the identity is required on density matrices: on all operators $C\circ E_c$ is antilinear while $\check D\circ E$ is linear, so the paper’s $C$ (the transpose on Hermitian operators) is read there.
-- source:
--   Brádler, Hayden, Panangaden, Quantum Communication in Rindler Spacetime, arXiv:1007.0997v3, Sec. 1.2, pp. 4–5; Definition 3, p. 6; complementary channel, p. 8; Definition 16, p. 26; Definition 18, p. 28

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_06.hex_80.Def_ZeroCapacityChannels_Basics
import Definitions.hex_bd.hex_55.Def_DepolGaussian_Operators

open Matrix
open scoped Kronecker ComplexOrder ComplexConjugate

noncomputable section

namespace BHPRindler

/-!
# Channels, isometric extensions, ampliation and entropic quantities

Brádler, Hayden, Panangaden, *Quantum Communication in Rindler Spacetime*, arXiv:1007.0997v3,
Sec. 1.2 (Notation, pp. 4–5), Definition 3 (p. 6), the complementary channel (p. 8),
Definition 16 (p. 26) and Definition 18 (p. 28).

A Hilbert space with orthonormal basis indexed by a type `ι` (finite, or countably infinite such
as an occupation-number basis) is `ℓ²(ι)`; an operator on it is its matrix `Matrix ι ι ℂ`.
For infinite `ι` only matrix entries are used, and sums over `ι` are `tsum`s. A bipartite system
`R ⊗ B` is the product type `r × b`, the left factor first.

Published definitions used here: `WildeQIT.QChannel` (finite-dimensional channels in Kraus
form), `ZeroCapacityChannels.tensorPow` (`N^{⊗n}`), `ZeroCapacityChannels.ptraceLeft/ptraceRight`,
`ZeroCapacityChannels.vnEntropy` (bits, finite) and `ZeroCapacityChannels.qMutualInfo`, and
`DepolGaussian.traceNorm` (`‖X‖₁ ∈ [0, ∞]`, unhalved, also for infinite `ι`),
`DepolGaussian.vnEntropy` (bits, `∈ [0, ∞]`, also for infinite `ι`), `DepolGaussian.pureState`
(`|ψ⟩⟨ψ|`), `DepolGaussian.IsUnitVec` and `DepolGaussian.IsDensity`.
-/

/-- Kronecker delta `δ_{ij} ∈ ℂ` (classical decidability). -/
def kdelta {ι : Type} (i j : ι) : ℂ := by
  classical exact if i = j then 1 else 0

/-- A **quantum channel** from operators on `ℓ²(ι)` to operators on `ℓ²(κ)` (`ι`, `κ` finite or
countably infinite), given by a countable Kraus family `K m : ℓ²(ι) → ℓ²(κ)` (`m : ℕ`) with
`∑_m K_m† K_m = I`. The completeness relation is stated entrywise and as an unconditional sum
over `(m, a) ∈ ℕ × κ`: `∑_{m,a} \overline{K_m(a,i)} K_m(a,j) = δ_{ij}` (it forces every `K_m` to be
a contraction). Every completely positive trace-preserving map on trace-class operators of a
separable Hilbert space has such a representation, and finitely many Kraus operators are the
case `K_m = 0` for large `m`. -/
structure KrausChannel (ι κ : Type) where
  /-- The Kraus operators `K_m`, as matrices `κ × ι`. -/
  K : ℕ → Matrix κ ι ℂ
  /-- Completeness `∑_m K_m† K_m = I`, entrywise. -/
  complete : ∀ i j : ι,
    HasSum (fun p : ℕ × κ => star (K p.1 p.2 i) * K p.1 p.2 j) (kdelta i j)

/-- Action of a Kraus channel: `Φ(X)_{ab} = ∑_m ∑_i K_m(a,i) ∑_j X_{ij} \overline{K_m(b,j)}`
(for a trace-class `X` all three sums converge absolutely). -/
def KrausChannel.apply {ι κ : Type} (Φ : KrausChannel ι κ) (X : Matrix ι ι ℂ) : Matrix κ κ ℂ :=
  fun a b => ∑' m, ∑' i, Φ.K m a i * ∑' j, X i j * star (Φ.K m b j)

/-- The ampliation `(id_R ⊗ Φ)(Y)` of a map `Φ` on operators to a reference system `R` (the left
factor): `Φ` acts on each block `Y_{r r'} = (Y_{(r,i),(r',j)})_{i,j}`. For a linear `Φ` this is
the tensor product map `id_R ⊗ Φ`. -/
def idTensor {r ι ι' : Type} (Φ : Matrix ι ι ℂ → Matrix ι' ι' ℂ)
    (Y : Matrix (r × ι) (r × ι) ℂ) : Matrix (r × ι') (r × ι') ℂ :=
  fun p q => Φ (fun i j => Y (p.1, i) (q.1, j)) p.2 q.2

/-- The maximally entangled state `Φ_R = |Φ⟩⟨Φ|` on `R ⊗ R'` (`R' ≅ R`), with
`|Φ⟩ = |R|^{-1/2} ∑_x |x⟩|x⟩`; for `R = Fin (2^k)` this is `Φ_{2^k}` (Sec. 1.2). -/
def maxEnt (r : Type) [Fintype r] : Matrix (r × r) (r × r) ℂ :=
  fun p q => by
    classical exact if p.1 = p.2 ∧ q.1 = q.2 then ((Fintype.card r : ℂ))⁻¹ else 0

/-- The maximally mixed state `π_R = I_R / dim R` (Sec. 1.2). -/
def maxMixed (r : Type) [Fintype r] [DecidableEq r] : Matrix r r ℂ :=
  ((Fintype.card r : ℂ))⁻¹ • (1 : Matrix r r ℂ)

/-- The channel `X ↦ Tr_γ (V X V†)` of a linear map `V : ℂ^κ → ℓ²(α × γ)` (output `α`,
environment `γ`, possibly infinite; the trace over `γ` is a `tsum`). For an isometry `V` this
is the channel of which `V` is an isometric extension (Stinespring form). -/
def chanOfIso {κ α γ : Type} [Fintype κ] (V : Matrix (α × γ) κ ℂ) (X : Matrix κ κ ℂ) :
    Matrix α α ℂ :=
  fun x y => ∑' c, (V * X * Vᴴ) (x, c) (y, c)

/-- The complementary channel `X ↦ Tr_α (V X V†)` of `V : ℂ^κ → ℓ²(α × γ)`: the output on the
environment `γ` (p. 8: `E_c(·) = Tr_E U_E · U_E†`). -/
def compOfIso {κ α γ : Type} [Fintype κ] (V : Matrix (α × γ) κ ℂ) (X : Matrix κ κ ℂ) :
    Matrix γ γ ℂ :=
  fun c c' => ∑' x, (V * X * Vᴴ) (x, c) (x, c')

/-- The `n`-fold tensor power `V^{⊗n} : (ℂ^κ)^{⊗n} → ℓ²(α^n × γ^n)` of `V`, copy `t` being the
`t`-th factor: `V^{⊗n}((x, c), y) = ∏_t V((x_t, c_t), y_t)`. It is an isometric extension of
`N^{⊗n}` when `V` is one of `N`, and its complementary channel is `N_c^{⊗n}`. -/
def isoPow {κ α γ : Type} (V : Matrix (α × γ) κ ℂ) (n : ℕ) :
    Matrix ((Fin n → α) × (Fin n → γ)) (Fin n → κ) ℂ :=
  fun p y => ∏ t, V (p.1 t, p.2 t) (y t)

/-- `V : ℂ^a → ℂ^b ⊗ ℂ^c` is an **isometric extension** of the finite-dimensional channel `N`
(Definition 3): `V† V = I` and `N(X) = Tr_c (V X V†)` for every operator `X`. -/
def IsIsoExt {a b c : Type} [Fintype a] [DecidableEq a] [Fintype b] [Fintype c]
    (V : Matrix (b × c) a ℂ) (N : WildeQIT.QChannel a b) : Prop :=
  Vᴴ * V = 1 ∧ ∀ X : Matrix a a ℂ, N.apply X = ZeroCapacityChannels.ptraceRight (V * X * Vᴴ)

/-- The complementary channel `N_c(X) = Tr_b (V X V†)` of a finite-dimensional channel with
isometric extension `V : ℂ^a → ℂ^b ⊗ ℂ^c` (p. 8). -/
def complementOf {a b c : Type} [Fintype a] [Fintype b] [Fintype c]
    (V : Matrix (b × c) a ℂ) (X : Matrix a a ℂ) : Matrix c c ℂ :=
  ZeroCapacityChannels.ptraceLeft (V * X * Vᴴ)

/-- Coherent information `I(A'⟩B)_ρ = H(B)_ρ − H(A'B)_ρ` (bits) of a state `ρ` on `A' ⊗ B`
(`A'` the left factor), Sec. 1.2. -/
def cohInfo {r b : Type} [Fintype r] [DecidableEq r] [Fintype b] [DecidableEq b]
    (ρ : Matrix (r × b) (r × b) ℂ) : ℝ :=
  ZeroCapacityChannels.vnEntropy (ZeroCapacityChannels.ptraceLeft ρ) -
    ZeroCapacityChannels.vnEntropy ρ

/-- Partial trace over the right factor `γ` (possibly infinite, a `tsum`): `Tr_γ Y`. -/
def ptraceRightInf {r γ : Type} (Y : Matrix (r × γ) (r × γ) ℂ) : Matrix r r ℂ :=
  fun i j => ∑' c, Y (i, c) (j, c)

/-- Mutual information `I(A';C)_ρ = H(A') + H(C) − H(A'C)` (bits) of a state on `A' ⊗ C` with
`A'` finite and `C` possibly infinite-dimensional, from the `[0, ∞]`-valued von Neumann
entropies (each theorem using it also asserts that the three entropies are finite). -/
def mutualInfoInf {r γ : Type} [Fintype r] (ρ : Matrix (r × γ) (r × γ) ℂ) : ℝ :=
  (DepolGaussian.vnEntropy (ptraceRightInf ρ)).toReal +
    (DepolGaussian.vnEntropy (ZeroCapacityChannels.ptraceLeft ρ)).toReal -
    (DepolGaussian.vnEntropy ρ).toReal

/-- The conjugation `X ↦ R X R†` of an operator on `ℓ²(ι)` by a matrix `R` (possibly infinite
index set; for the block-diagonal `R` used here every sum has finitely many nonzero terms). -/
def conjInf {ι : Type} (R X : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  fun a b => ∑' c, ∑' c', R a c * X c c' * star (R b c')

/-- **Definition 16** (covariance). A channel `K : DM(H_in) → DM(H_out)` is covariant with respect
to the group `G` and the representations `r₁ : G → GL(H_in)`, `r₂ : G → GL(H_out)` if
`K(r₁(g) ρ r₁(g)†) = r₂(g) K(ρ) r₂(g)†` for all `g ∈ G` and all density matrices `ρ` (68).
The input is finite-dimensional; the output may be infinite-dimensional. -/
def IsCovariant {G κ ι : Type} [Fintype κ] (r₁ : G → Matrix κ κ ℂ) (r₂ : G → Matrix ι ι ℂ)
    (K : Matrix κ κ ℂ → Matrix ι ι ℂ) : Prop :=
  ∀ (g : G) (ρ : Matrix κ κ ℂ), DepolGaussian.IsDensity ρ →
    K (r₁ g * ρ * (r₁ g)ᴴ) = conjInf (r₂ g) (K ρ)

/-- **Definition 18** (conjugate degradability). A channel `E` with complementary channel `E_c`
is conjugate degradable if there is a quantum channel `Ď` (from the output space of `E` to the
output space of `E_c`, both possibly infinite-dimensional) with `Ď ∘ E = C ∘ E_c` (72), where `C`
is complex conjugation of the matrix entries in the fixed bases; the identity is required on
density matrices `ρ` (on which `C` is the transpose). -/
def IsConjDegradable {κ ι γ : Type} [Fintype κ] (E : Matrix κ κ ℂ → Matrix ι ι ℂ)
    (Ec : Matrix κ κ ℂ → Matrix γ γ ℂ) : Prop :=
  ∃ D : KrausChannel ι γ, ∀ ρ : Matrix κ κ ℂ, DepolGaussian.IsDensity ρ →
    D.apply (E ρ) = (Ec ρ).map star

end BHPRindler



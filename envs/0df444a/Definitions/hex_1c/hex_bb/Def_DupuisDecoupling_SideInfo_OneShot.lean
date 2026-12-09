-- Prove2me | Definitions.hex_1c.hex_bb.Def_DupuisDecoupling_SideInfo_OneShot
-- name    : DupuisDecoupling_SideInfo_OneShot
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-09T12:52:01.425827+00:00
-- url     : https://prove2.me/theorems/1cbb2fc6-1ff3-52d0-8b51-67db17a1421c
-- title:
--   Fidelity, the smoothing ball, $H_2$, $H^\varepsilon_2$, $H_{\max}$, $H^\varepsilon_{\max}$ and the one-shot protocol with side information
-- statement:
--   - `fidelity ρ σ` $=F(\rho,\sigma)=\|\sqrt\rho\sqrt\sigma\|_1$ (Definition 2.1) and `fidDist` $d_F=\sqrt{1-F^2}$ (Definition 2.2).
--   - `smoothBall ρ ε` $=\mathcal B(\rho,\varepsilon)=\{\tilde\rho\ge0:\mathrm{Tr}\,\tilde\rho\le1,\ d_F(\rho,\tilde\rho)\le\varepsilon\}$ (p. 19).
--   - `H2 ρ` $=H_2(A|B)_\rho=-\log\inf_{\sigma^B\in D(B),\sigma>0}\mathrm{Tr}[((I^A\otimes\sigma^B)^{-1/2}\rho^{AB})^2]$ (Definition 2.11) and `smoothH2 ε ρ` $=H^\varepsilon_2(A|B)_\rho=\max_{\tilde\rho\in\mathcal B(\rho,\varepsilon)}H_2(A|B)_{\tilde\rho}$ (Definition 2.14), in $[-\infty,+\infty]$.
--   - `Hmax ρ` $=H_{\max}(A)_\rho=-H_{\min}(A|C)_\psi$ for the canonical purification $\psi^{AC}$, $\psi(i,j)=(\sqrt\rho)_{ij}$ (Definition 2.12 with trivial conditioning; the value is purification-independent), and `smoothHmax ε ρ` $=\min_{\tilde\rho\in\mathcal B(\rho,\varepsilon)}H_{\max}(A)_{\tilde\rho}$ (Definition 2.15).
--   - `dilateVec U σ` is $|\omega\rangle^{A''CED}=U_{\mathcal N}|\sigma\rangle^{A''A'SD}$.
--   - `oneShotOutput E N D ψ φ` is $(\mathcal D\circ\mathcal N\circ\mathcal E)(\psi^{ABR}\otimes\phi^{SS'})$ with $\mathcal E^{AS'\to A'}$, $\mathcal N^{A'S\to C}$, $\mathcal D^{CB\to AB}$ (§4.2, p. 57).
-- source:
--   Dupuis, The decoupling approach to quantum information theory, arXiv:1004.1641v1, Definitions 2.1–2.2 p. 12, 2.10–2.12 pp. 17–18, 2.14–2.15 pp. 19–20, §4.2 p. 57

import Mathlib
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_58.hex_7a.Def_LeftoverQKD_Basic
import Definitions.hex_8c.hex_8f.Def_DupuisDecoupling_SideInfo_Basic
import Definitions.hex_e4.hex_96.Def_DupuisDecoupling_Coding_Entropy
import Definitions.hex_6a.hex_e7.Def_DupuisDecoupling_Decoupling_Basic

open Matrix
open scoped MatrixOrder Kronecker ComplexOrder ENNReal

set_option autoImplicit false

namespace DupuisDecoupling.SideInfo

/-!
# One-shot entropies and the one-shot coding protocol with side information

Dupuis, *The decoupling approach to quantum information theory*, arXiv:1004.1641v1,
Definitions 2.1–2.2 (p. 12), 2.10–2.12 (pp. 17–18), the ball `𝔅(ρ, ε)` and Definitions
2.14–2.15 (pp. 19–20), §4.2 (p. 57) and Theorem 4.3 (p. 59).

* Logarithms are base 2 (p. ix). One-shot entropies take values in `EReal`
  (`H_min(A|B)_0 = H₂(A|B)_0 = +∞`); `LeftoverQKD.log2E : ℝ≥0∞ → EReal` is `log₂` with
  `log₂ 0 = −∞`, and `LeftoverQKD.twoPow : EReal → ℝ≥0∞` is `x ↦ 2^x` with `2^{−∞} = 0`,
  `2^{+∞} = ∞` (published).
* The conditional min-entropy of Definition 2.10 is the published `LeftoverQKD.minEntropy`,
  `sup{λ : ρ^{AB} ⩽ 2^{−λ} I^A ⊗ σ^B, σ^B ∈ D(B)}`, which equals
  `−log min{Tr σ^B : σ^B ∈ Pos(B), ρ^{AB} ⩽ I^A ⊗ σ^B}` (rescale `σ^B`); it is `+∞` at `ρ = 0`.
* The trace norm is the published `WildeQIT.traceNorm`, `‖M‖₁ = Tr √(M†M)` (no factor `1/2`).
-/

/-- **Fidelity** (Definition 2.1, p. 12): `F(ρ, σ) = ‖√ρ √σ‖₁` (plain fidelity, unhalved trace
norm; `√·` is `CFC.sqrt`). -/
noncomputable def fidelity {A : Type} [Fintype A] [DecidableEq A] (ρ σ : Matrix A A ℂ) : ℝ :=
  WildeQIT.traceNorm (CFC.sqrt ρ * CFC.sqrt σ)

/-- The smoothing ball `𝔅(ρ, ε) = {ρ̃ : Tr[ρ̃] ⩽ 1, d_F(ρ, ρ̃) ⩽ ε}` (p. 19), `ρ̃ ∈ Pos`
(subnormalized operators). -/
def smoothBall {A : Type} [Fintype A] [DecidableEq A] (ρ : Matrix A A ℂ) (ε : ℝ) :
    Set (Matrix A A ℂ) :=
  {ρ' | ρ'.PosSemidef ∧ ρ'.trace.re ≤ 1 ∧ DupuisDecoupling.Coding.fidDist ρ ρ' ≤ ε}

/-- **Definition 2.11** (Quantum conditional 2-entropy), p. 17: for `ρ^{AB} ∈ Pos(A ⊗ B)`,
`H₂(A|B)_ρ = −log inf_{σ^B ∈ D(B), σ^B > 0} Tr[((σ^B ⊗ I^A)^{−1/2} ρ^{AB})²]`; the operator
`(σ^B ⊗ I^A)^{−1/2}` acting on `A ⊗ B` is `I^A ⊗ σ^{−1/2}` (`σ^{−1/2}` by the continuous
functional calculus). `−log 0 = +∞`. -/
noncomputable def H2 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) : EReal :=
  -LeftoverQKD.log2E (⨅ (σ : Matrix B B ℂ) (_ : σ.PosDef ∧ σ.trace = 1),
    ENNReal.ofReal
      ((((1 : Matrix A A ℂ) ⊗ₖ cfc (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) σ) * ρ) ^ 2).trace.re)

/-- **Definition 2.14** (Smooth conditional 2-entropy), p. 19:
`H^ε_2(A|B)_ρ = max_{σ^{AB} ∈ 𝔅(ρ, ε)} H₂(A|B)_σ`, as an `EReal` supremum. -/
noncomputable def smoothH2 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ε : ℝ) (ρ : Matrix (A × B) (A × B) ℂ) : EReal :=
  ⨆ ρ' ∈ smoothBall ρ ε, H2 ρ'

/-- **Definition 2.12** (max-entropy), p. 18, for a trivial conditioning system:
`H_max(A)_ρ = −H_min(A|C)_ψ` with `ψ^{AC}` a purification of `ρ^A`. The value does not depend on
the purification (p. 18); the canonical one `canonPurif ρ` is used. -/
noncomputable def Hmax {A : Type} [Fintype A] [DecidableEq A] (ρ : Matrix A A ℂ) : EReal :=
  -LeftoverQKD.minEntropy (DupuisDecoupling.Decoupling.proj (DupuisDecoupling.Coding.canonPurif ρ))

/-- **Definition 2.15** (Smooth max-entropy), pp. 19–20, for a trivial conditioning system:
`H^ε_max(A)_ρ = min_{σ ∈ 𝔅(ρ, ε)} H_max(A)_σ`, as an `EReal` infimum. -/
noncomputable def smoothHmax {A : Type} [Fintype A] [DecidableEq A] (ε : ℝ)
    (ρ : Matrix A A ℂ) : EReal :=
  ⨅ ρ' ∈ smoothBall ρ ε, Hmax ρ'

/-- `|ω⟩^{A″CED} = U_N |σ⟩^{A″A′SD}` (Theorem 4.3, p. 59): the Stinespring partial isometry
`U^{A′S→CE}` applied to the `A′S` factors of a vector on `A″ ⊗ (A′ ⊗ S) ⊗ D`. -/
def dilateVec {A'' A' S C E D : Type} [Fintype A'] [Fintype S]
    (U : Matrix (C × E) (A' × S) ℂ) (σ : A'' × ((A' × S) × D) → ℂ) :
    A'' × ((C × E) × D) → ℂ :=
  fun p => ∑ y : A' × S, U p.2.1 y * σ (p.1, (y, p.2.2))

/-- The one-shot protocol of §4.2 (p. 57) and Theorem 4.3: Alice and Bob share
`ψ^{ABR} ⊗ φ^{SS′}`; the encoder `E^{AS′→A′}` acts on `AS′`, the channel `N^{A′S→C}` on `A′S`,
the decoder `D^{CB→AB}` on `CB`; the result `(D ∘ N ∘ E)(ψ^{ABR} ⊗ φ^{SS′})` is an operator on
`ABR`. Each `submatrix` only regroups tensor factors (a bijection of basis indices). -/
noncomputable def oneShotOutput {A B R A' S S' C : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R]
    [Fintype A'] [DecidableEq A'] [Fintype S] [DecidableEq S] [Fintype S'] [DecidableEq S']
    [Fintype C] [DecidableEq C]
    (E : Matrix (A × S') (A × S') ℂ →ₗ[ℂ] Matrix A' A' ℂ)
    (N : Matrix (A' × S) (A' × S) ℂ →ₗ[ℂ] Matrix C C ℂ)
    (D : Matrix (C × B) (C × B) ℂ →ₗ[ℂ] Matrix (A × B) (A × B) ℂ)
    (ψ : (A × B) × R → ℂ) (φ : S × S' → ℂ) : Matrix ((A × B) × R) ((A × B) × R) ℂ :=
  -- the initial state `ψ^{ABR} ⊗ φ^{SS′}` on `((A × B) × R) × (S × S′)`
  let X0 := DupuisDecoupling.Decoupling.proj ψ ⊗ₖ DupuisDecoupling.Decoupling.proj φ
  -- regroup as `((B × R) × S) × (A × S′)` and apply `E` to `A S′`
  let g1 : ((B × R) × S) × (A × S') → ((A × B) × R) × (S × S') :=
    fun q => (((q.2.1, q.1.1.1), q.1.1.2), (q.1.2, q.2.2))
  let X1 := applySecond E (X0.submatrix g1 g1)
  -- regroup as `(B × R) × (A′ × S)` and apply `N` to `A′ S`
  let g2 : (B × R) × (A' × S) → ((B × R) × S) × A' := fun q => ((q.1, q.2.2), q.2.1)
  let X2 := applySecond N (X1.submatrix g2 g2)
  -- regroup as `R × (C × B)` and apply `D` to `C B`
  let g3 : R × (C × B) → (B × R) × C := fun q => ((q.2.2, q.1), q.2.1)
  let X3 := applySecond D (X2.submatrix g3 g3)
  -- regroup the output `R × (A × B)` as `(A × B) × R`
  let g4 : (A × B) × R → R × (A × B) := fun q => (q.2, q.1)
  X3.submatrix g4 g4

end DupuisDecoupling.SideInfo



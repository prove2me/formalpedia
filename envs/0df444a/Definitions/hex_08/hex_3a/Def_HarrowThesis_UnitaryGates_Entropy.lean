-- Prove2me | Definitions.hex_08.hex_3a.Def_HarrowThesis_UnitaryGates_Entropy
-- name    : HarrowThesis_UnitaryGates_Entropy
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T14:38:14.108886+00:00
-- url     : https://prove2.me/theorems/083a567d-a9ee-5b68-93c8-167561ee39b6
-- title:
--   Entropies in bits, Fannes' $\eta$, reduced states of pure vectors, entropy of entanglement and mutual information
-- statement:
--   Logarithms are base 2 (p. 24), $0\log0=0$. `shannon` $H(\lambda)=\sum_i-\lambda_i\log\lambda_i$; `binEntropy` $H_2(p)=-p\log p-(1-p)\log(1-p)$ (p. 24 prints the last factor as $\log p$, a typo); `vnEntropy` $H(\rho)=-\operatorname{Tr}\rho\log\rho$ from the eigenvalues of a Hermitian matrix (only applied to states and reduced states of vectors). `fannesEta` is the $\eta$ of Lemma 1.1 (p. 25): $\eta(\varepsilon)=-\varepsilon\log\varepsilon$ if $\varepsilon\le1/e$, else $(\log e)/e$. A pure state is a unit vector $\psi\in\mathbb C^X$; `reducedFst`/`reducedSnd` are the reduced matrices of $|\psi\rangle\langle\psi|$ on the first/second factor; the **entropy of entanglement** is $E(|\psi\rangle)=H(A)_\psi$, Alice's (first factor's) entropy (p. 57). `mutualInfo` $I(X;Y)_\rho=H(X)+H(Y)-H(XY)$ (p. 24); `IsProb` probability vectors; `cqState` $\sum_ip_i|i\rangle\langle i|\otimes\rho_i$.
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, §1.1.2, pp. 24–25; p. 57

import Mathlib
import Definitions.hex_fe.hex_dd.Def_HarrowThesis_UnitaryGates_UnitRes

/-!
# Entropies in bits, Fannes' `η`, pure bipartite vectors and the entropy of entanglement

Harrow, *Applications of coherent classical communication and the Schur transform to quantum
information theory*, arXiv:quant-ph/0512255v1, §1.1.2 (pp. 24–25) and §2.2 (p. 57).
Throughout the thesis `exp` and `log` are base 2 (p. 24); `0 log 0 = 0`.
-/

open scoped Matrix ComplexOrder ComplexConjugate

namespace HarrowThesis.UnitaryGates

/-- **Shannon entropy in bits** of a finite vector of weights, `H(λ) = Σ_i −λ_i log λ_i`
(`log` base 2, `0 log 0 = 0`; p. 24 and Eq. (2.7)). -/
noncomputable def shannon {ι : Type} [Fintype ι] (p : ι → ℝ) : ℝ :=
  ∑ i, Real.negMulLog (p i) / Real.log 2

/-- **Binary entropy in bits** `H₂(p) = −p log p − (1−p) log(1−p)` (p. 24; the page prints the
last factor as `log p`, a typo for `log(1 − p)`). -/
noncomputable def binEntropy (p : ℝ) : ℝ :=
  (Real.negMulLog p + Real.negMulLog (1 - p)) / Real.log 2

/-- **Von Neumann entropy in bits** `H(ρ) = −Tr ρ log ρ` (p. 24), computed from the eigenvalues
of the Hermitian matrix `ρ`. It is only applied to states (and to the positive semidefinite
reduced matrices of vectors); the value `0` on a non-Hermitian matrix is never used. -/
noncomputable def vnEntropy {X : Type} [Fintype X] [DecidableEq X] (ρ : Matrix X X ℂ) : ℝ :=
  if h : ρ.IsHermitian then shannon h.eigenvalues else 0

/-- Fannes' `η` "defined (somewhat unconventionally)" in Lemma 1.1 (p. 25):
`η(ε) = −ε log ε` if `ε ≤ 1/e`, and `(log e)/e` otherwise (logarithms base 2). -/
noncomputable def fannesEta (ε : ℝ) : ℝ :=
  if ε ≤ 1 / Real.exp 1 then Real.negMulLog ε / Real.log 2
  else Real.logb 2 (Real.exp 1) / Real.exp 1

/-- A vector `ψ ∈ ℂ^X` is a **unit vector** (a pure state `|ψ⟩`): `Σ_x |ψ_x|² = 1`. -/
def IsUnitVec {X : Type} [Fintype X] (ψ : X → ℂ) : Prop :=
  ∑ x, Complex.normSq (ψ x) = 1

/-- Reduced matrix on the first factor of the projector `|ψ⟩⟨ψ|` of `ψ ∈ ℂ^{X × Y}`:
`(Tr_Y |ψ⟩⟨ψ|)_{x x'} = Σ_y ψ_{x y} \overline{ψ_{x' y}}`. -/
def reducedFst {X Y : Type} [Fintype Y] (ψ : X × Y → ℂ) : Matrix X X ℂ :=
  fun x x' => ∑ y, ψ (x, y) * star (ψ (x', y))

/-- Reduced matrix on the second factor of `|ψ⟩⟨ψ|`:
`(Tr_X |ψ⟩⟨ψ|)_{y y'} = Σ_x ψ_{x y} \overline{ψ_{x y'}}`. -/
def reducedSnd {X Y : Type} [Fintype X] (ψ : X × Y → ℂ) : Matrix Y Y ℂ :=
  fun y y' => ∑ x, ψ (x, y) * star (ψ (x, y'))

/-- **Entropy of entanglement** of a bipartite pure state `|ψ⟩^{AB}` (p. 57):
`E(|ψ⟩) = H(A)_ψ`, the entropy in bits of Alice's reduced state (the first factor). -/
noncomputable def entEntropy {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    (ψ : X × Y → ℂ) : ℝ :=
  vnEntropy (reducedFst ψ)

/-- **Quantum mutual information** `I(X; Y)_ρ = H(X) + H(Y) − H(XY)` of a state on `X × Y`
(p. 24), in bits. -/
noncomputable def mutualInfo {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] (ρ : Matrix (X × Y) (X × Y) ℂ) : ℝ :=
  vnEntropy (HarrowThesis.Resources.ptraceSnd ρ) + vnEntropy (HarrowThesis.Resources.ptraceFst ρ) - vnEntropy ρ

/-- `p` is a probability vector: nonnegative entries summing to one. -/
def IsProb {ι : Type} [Fintype ι] (p : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

/-- The classical–quantum state `Σ_i p_i |i⟩⟨i|^{X} ⊗ ρ_i^{Y}` on `X × Y` (pp. 24, 63). -/
noncomputable def cqState {ι Y : Type} [DecidableEq ι] (p : ι → ℝ) (ρ : ι → Matrix Y Y ℂ) :
    Matrix (ι × Y) (ι × Y) ℂ :=
  fun i j => if i.1 = j.1 then (p i.1 : ℂ) * ρ i.1 i.2 j.2 else 0

end HarrowThesis.UnitaryGates



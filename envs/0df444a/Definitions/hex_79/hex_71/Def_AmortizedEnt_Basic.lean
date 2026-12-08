-- Prove2me | Definitions.hex_79.hex_71.Def_AmortizedEnt_Basic
-- name    : AmortizedEnt_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:09:22.138999+00:00
-- url     : https://prove2.me/theorems/79715538-5086-5bc8-a7ea-995cfec5f91d
-- title:
--   Systems, channels acting on parts of a system, half diamond distance, entropies, $g(\varepsilon)$
-- statement:
--   Finite-dimensional systems are finite index types and operators complex matrices; a bipartite operator on $C\otimes D$ is a matrix indexed by $C\times D$ (the cut $C:D$). Channels are finite Kraus families (CPTP maps). This module defines:
--
--   * $(\mathrm{id}_{A'}\otimes\mathcal N_{A\to B}\otimes\mathrm{id}_{B'})(\rho_{A'AB'})$ (`applyMid`) and the output regrouped for the cut $A':BB'$ (`amortOut`), as in Definition 1;
--   * the regroupings $(X\times Y)\times Z\cong X\times(Y\times Z)$ (`assocR`, `assocL`);
--   * the tensor product $\xi_{C_1D_1}\otimes\zeta_{C_2D_2}$ regrouped for the cut $C_1C_2:D_1D_2$ (`bipTensor`, Eqs. (2.26)–(2.27));
--   * the partial transpose $T_D$ of the second factor in the standard basis (p. 19);
--   * the maximally entangled state $\Phi_{CC}=|\Phi\rangle\langle\Phi|$, $|\Phi\rangle=|C|^{-1/2}\sum_i|ii\rangle$, and the Choi state $\Phi(\mathcal N)=\mathcal N_{A''\to B}(\Phi_{AA''})$;
--   * "$\Phi$ is a quantum channel" for a map of operators (`IsCPTPMap`), $\mathrm{id}_C\otimes\mathcal F$ for a map (`idTensorMap`), the tensor power $\nu^{\otimes n}$;
--   * half the diamond distance $\tfrac12\|\mathcal N-\mathcal M\|_\diamond$ (Eq. (2.42)), from the published diamond norm (supremum over every reference dimension);
--   * von Neumann entropy $H(\rho)=-\operatorname{Tr}\rho\log_2\rho$, mutual information $I(X;Y)=H(X)+H(Y)-H(XY)$, Shannon entropy, and $g(\varepsilon)=(\varepsilon+1)\log_2(\varepsilon+1)-\varepsilon\log_2\varepsilon$ (Theorem 12).
--
--   **Formalization Note** Logarithms are base 2; $0\log0=0$ comes from `Real.logb 2 0 = 0`. The diamond norm is the published full norm; the paper's conditions use half of it, which is `halfDiamondDist`.
-- source:
--   E. Kaur, M. M. Wilde, Amortized entanglement of a quantum channel and approximately teleportation-simulable channels, arXiv:1707.07721v3, p. 4 (Def. 1), p. 8 (Eqs. (2.26)–(2.27)), p. 10 (Eq. (2.42), Thm 12), p. 19 (transpose), p. 22 (Choi state), p. 28 (Lemma 25)

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_93.hex_a5.Def_WildeQIT_diamondNorm

open Matrix
open scoped Kronecker

noncomputable section

namespace AmortizedEnt

/-!
# Systems, channels on parts of a system, entropies (shared layer)

Kaur–Wilde, *Amortized entanglement of a quantum channel and approximately
teleportation-simulable channels*, arXiv:1707.07721v3, Sections 2–7 and Appendices A–B.

Finite-dimensional systems are finite index types (in `Type`); operators are complex matrices;
a bipartite operator on `C ⊗ D` is a matrix indexed by `C × D` (the cut `C : D`). Channels are the
published `WildeQIT.QChannel` (finite Kraus family with `∑ K†K = 1`, i.e. CPTP maps), states the
published `WildeQIT.IsDensityOperator` (PSD, trace one). Logarithms are base 2.
-/

/-- `(id_{A'} ⊗ N_{A→B} ⊗ id_{B'})(ρ_{A'AB'})` (Definition 1, p. 4: `θ_{A'BB'} ≡ N_{A→B}(ρ_{A'AB'})`):
the channel `N` (Kraus operators `K i`) acts on the middle factor of `(A' × A) × B'`; the result
lives on `(A' × B) × B'`. -/
def applyMid {a' a b b' : Type} [Fintype a'] [DecidableEq a'] [Fintype a] [DecidableEq a]
    [Fintype b] [Fintype b'] [DecidableEq b'] (N : WildeQIT.QChannel a b)
    (ρ : Matrix ((a' × a) × b') ((a' × a) × b') ℂ) : Matrix ((a' × b) × b') ((a' × b) × b') ℂ :=
  ∑ i, (((1 : Matrix a' a' ℂ) ⊗ₖ N.K i) ⊗ₖ (1 : Matrix b' b' ℂ)) * ρ *
    (((1 : Matrix a' a' ℂ) ⊗ₖ N.K i) ⊗ₖ (1 : Matrix b' b' ℂ))ᴴ

/-- Regrouping `(X × Y) × Z ≅ X × (Y × Z)` of a tripartite operator (a canonical relabelling of
basis vectors; it changes no cut other than by moving the bracket). -/
def assocR {x y z : Type} (ρ : Matrix ((x × y) × z) ((x × y) × z) ℂ) :
    Matrix (x × (y × z)) (x × (y × z)) ℂ :=
  Matrix.reindex (Equiv.prodAssoc x y z) (Equiv.prodAssoc x y z) ρ

/-- Regrouping `X × (Y × Z) ≅ (X × Y) × Z`. -/
def assocL {x y z : Type} (ρ : Matrix (x × (y × z)) (x × (y × z)) ℂ) :
    Matrix ((x × y) × z) ((x × y) × z) ℂ :=
  Matrix.reindex (Equiv.prodAssoc x y z).symm (Equiv.prodAssoc x y z).symm ρ

/-- The amortized output state `θ_{A'BB'}` of Definition 1 regrouped for the cut `A' : BB'`. -/
def amortOut {a' a b b' : Type} [Fintype a'] [DecidableEq a'] [Fintype a] [DecidableEq a]
    [Fintype b] [Fintype b'] [DecidableEq b'] (N : WildeQIT.QChannel a b)
    (ρ : Matrix ((a' × a) × b') ((a' × a) × b') ℂ) : Matrix (a' × (b × b')) (a' × (b × b')) ℂ :=
  assocR (applyMid N ρ)

/-- Tensor product `ξ_{C₁D₁} ⊗ ζ_{C₂D₂}` of two bipartite operators, regrouped for the cut
`C₁C₂ : D₁D₂` (Eqs. (2.26)–(2.27), p. 8). -/
def bipTensor {c₁ d₁ c₂ d₂ : Type} (ξ : Matrix (c₁ × d₁) (c₁ × d₁) ℂ)
    (ζ : Matrix (c₂ × d₂) (c₂ × d₂) ℂ) :
    Matrix ((c₁ × c₂) × (d₁ × d₂)) ((c₁ × c₂) × (d₁ × d₂)) ℂ :=
  Matrix.of fun p q => ξ (p.1.1, p.2.1) (q.1.1, q.2.1) * ζ (p.1.2, p.2.2) (q.1.2, q.2.2)

/-- Partial transpose `T_D` of the second factor of a bipartite operator on `C × D`, in the
standard basis (p. 19: `ρ ↦ ∑_{i,j} |i⟩⟨j| ρ |i⟩⟨j|` on `D`):
`(T_D X)_{(c,d),(c',d')} = X_{(c,d'),(c',d)}`. -/
def partialTransposeRight {c d : Type} (X : Matrix (c × d) (c × d) ℂ) : Matrix (c × d) (c × d) ℂ :=
  Matrix.of fun p q => X (p.1, q.2) (q.1, p.2)

/-- The maximally entangled state `Φ_{CC̄} = |Φ⟩⟨Φ|`, `|Φ⟩ = |C|^{-1/2} ∑_i |i⟩|i⟩`, on `C × C`
(Schmidt rank `|C|`; Eqs. (2.38), (3.15), Appendix B). -/
def maxEntangled (c : Type) [Fintype c] [DecidableEq c] : Matrix (c × c) (c × c) ℂ :=
  Matrix.of fun p q => if p.1 = p.2 ∧ q.1 = q.2 then ((Fintype.card c : ℂ))⁻¹ else 0

/-- The Choi state `Φ(N) = N_{A''→B}(Φ_{AA''})` of a channel `N : A → B` (p. 22 and (B.1)):
one share of `Φ_{AA}` (the second factor) is sent through `N`; the result lives on `A × B`. -/
def choiState {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (N : WildeQIT.QChannel a b) : Matrix (a × b) (a × b) ℂ :=
  N.tensorIdApply a (maxEntangled a)

/-- `N(ρ_{RA}) = (id_R ⊗ N)(ρ_{RA})`, reference first: the published
`WildeQIT.QChannel.tensorIdApply` (Kraus operators `I_R ⊗ K_i`). Abbreviation for readability. -/
abbrev applyRight {r a b : Type} [Fintype r] [DecidableEq r] [Fintype a] [DecidableEq a]
    [Fintype b] (N : WildeQIT.QChannel a b) (ρ : Matrix (r × a) (r × a) ℂ) :
    Matrix (r × b) (r × b) ℂ :=
  N.tensorIdApply r ρ

/-- A map of operators is a quantum channel (CPTP) when it agrees on every operator with some
channel in Kraus form (`WildeQIT.QChannel`). In finite dimension these are exactly the linear
completely positive trace-preserving maps. -/
def IsCPTPMap {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    (Φ : Matrix a a ℂ → Matrix b b ℂ) : Prop :=
  ∃ N : WildeQIT.QChannel a b, ∀ X, Φ X = N.apply X

/-- `id_C ⊗ F` for a map `F` of operators, reference `C` first: `F` is applied to every block
`(X_{(c,i),(c',i')})_{i,i'}` (for a linear `F` this is the tensor product with the identity). -/
def idTensorMap {c a b : Type} (F : Matrix a a ℂ → Matrix b b ℂ)
    (X : Matrix (c × a) (c × a) ℂ) : Matrix (c × b) (c × b) ℂ :=
  Matrix.of fun p q => F (Matrix.of fun i i' => X (p.1, i) (q.1, i')) p.2 q.2

/-- The `n`-fold tensor power `ν^{⊗n}` of an operator on `C`, on `Fin n → C`
(Eq. (7.9), p. 25). -/
def tensorPower {c : Type} (ν : Matrix c c ℂ) (n : ℕ) : Matrix (Fin n → c) (Fin n → c) ℂ :=
  Matrix.of fun x y => ∏ i, ν (x i) (y i)

/-- Half the diamond-norm distance `½‖N − M‖_⋄` (Eq. (2.42), p. 10), with the published
`WildeQIT.diamondNorm` = `sup` over every finite reference dimension `n` and every state `ρ` on
`R_n ⊗ A` of `‖(id ⊗ N)(ρ) − (id ⊗ M)(ρ)‖₁`. -/
def halfDiamondDist {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (N M : WildeQIT.QChannel a b) : ℝ :=
  WildeQIT.diamondNorm N M / 2

/-- von Neumann entropy in bits, `H(ρ) = −Tr ρ log₂ ρ` (with `0 log 0 = 0`, since
`Real.logb 2 0 = 0`). -/
def vnEntropy {n : Type} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ) : ℝ :=
  -(Matrix.trace (ρ * cfc (Real.logb 2) ρ)).re

/-- Quantum mutual information `I(X;Y)_ρ = H(X) + H(Y) − H(XY)` of an operator on `X × Y`
(bits). -/
def mutualInfo {x y : Type} [Fintype x] [DecidableEq x] [Fintype y] [DecidableEq y]
    (ρ : Matrix (x × y) (x × y) ℂ) : ℝ :=
  vnEntropy (WildeQIT.partialTraceRight ρ) + vnEntropy (WildeQIT.partialTraceLeft ρ) - vnEntropy ρ

/-- Shannon entropy in bits, `H(p) = −∑_x p(x) log₂ p(x)` (Lemma 25, p. 28). -/
def shannonEntropy {x : Type} [Fintype x] (p : x → ℝ) : ℝ :=
  -∑ i, p i * Real.logb 2 (p i)

/-- `g(ε) ≡ (ε + 1) log₂(ε + 1) − ε log₂ ε` (Theorem 12, p. 10); `g(0) = 0` since
`Real.logb 2 0 = 0`. -/
def gFun (ε : ℝ) : ℝ :=
  (ε + 1) * Real.logb 2 (ε + 1) - ε * Real.logb 2 ε

example : gFun 0 = 0 := by simp [gFun]

example {c : Type} (X : Matrix (c × Unit) (c × Unit) ℂ) :
    partialTransposeRight X = X := by
  ext p q; rfl

end AmortizedEnt



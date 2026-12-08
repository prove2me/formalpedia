-- Prove2me | Definitions.hex_55.hex_82.Def_ApproxHolevo_Entropic
-- name    : ApproxHolevo_Entropic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:11:30.666488+00:00
-- url     : https://prove2.me/theorems/5582e923-2844-5496-aeb1-f2262990b272
-- title:
--   Classical–quantum states, marginals, Holevo information $\chi(\mathcal N)$, classical capacity $C(\mathcal N)$ and the entropic quantities of Theorems III.14-III.16
-- statement:
--   Entropies are von Neumann entropies in bits, $S(\rho)=-\operatorname{Tr}\rho\log\rho$ (the published `ShadowTomography.QuantumLB.vnEntropy`).
--
--   - The cq operator $\sum_xp(x)|x\rangle\langle x|_X\otimes\rho_x$ (Eq. (5)) and the marginals of an operator on $X\otimes(Q\otimes T)$.
--   - The **Holevo quantity** of an ensemble $\mathcal E=\{p_X(x),\rho^x_A\}$: $\chi(\mathcal N,\mathcal E)=S(\sum_xp_X(x)\mathcal N(\rho^x))-\sum_xp_X(x)S(\mathcal N(\rho^x))$; the **Holevo information** $\chi(\mathcal N)=\max_{\mathcal E}\chi(\mathcal N,\mathcal E)$ over all finite ensembles of states (Eq. (4)).
--   - The **classical capacity** (Eq. (7)) $C(\mathcal N)=\lim_n\frac1n\chi(\mathcal N^{\otimes n})$.
--   - For a state $\omega_{XAB}$: $I(AX;B)=H(AX)+H(B)-H(AXB)$, the coherent information $I(A\rangle BX)=H(BX)-H(ABX)$ (p. 11), $I(X;B)=H(X)+H(B)-H(XB)$.
--   - For a state $\xi_{XEF}$: $H(FE)_\xi$ and $H(E|X)_\xi=H(XE)-H(X)$.
--
--   **Formalization Note** $\chi$ is a real `sSup` over finite ensembles of mixed states; for a channel the set is nonempty and bounded by $\log|B|$, and the maximum is attained, so it is the paper's max. $C(\mathcal N)$ is encoded as $\sup_{n\ge1}\chi(\mathcal N^{\otimes n})/n$: by superadditivity of $\chi$ and Fekete's lemma the limit (7) exists and equals this supremum.
-- source:
--   F. Leditzky, E. Kaur, N. Datta, M. M. Wilde, arXiv:1709.01111v3, Section II D, Eqs. (4)-(7), pp. 5-6; p. 11

import Mathlib
import Definitions.hex_f7.hex_1f.Def_ShadowTomography_QuantumLB_vnEntropy
import Definitions.hex_3c.hex_ca.Def_ApproxHolevo_Channels

/-!
# Classical–quantum states, marginals, Holevo information `χ` and classical capacity `C`

arXiv:1709.01111v3, Section II D (pp. 5-6, Eqs. (4)-(7)), Theorems III.14-III.16 (pp. 10-11).
Entropies are the published `ShadowTomography.QuantumLB.vnEntropy` (base 2, `0 log 0 = 0`).
-/

noncomputable section

namespace ApproxHolevo

open Matrix
open scoped ComplexOrder

/-- The von Neumann entropy `S(ρ) = −Tr ρ log₂ ρ` (p. 3). -/
abbrev S {H : Type} [Fintype H] [DecidableEq H] (ρ : Matrix H H ℂ) : ℝ :=
  ShadowTomography.QuantumLB.vnEntropy ρ

/-- The classical–quantum operator `∑ₓ p(x) |x⟩⟨x|_X ⊗ ρₓ` on `X ⊗ H` (Eq. (5)). -/
def cqState {X H : Type} [DecidableEq X] (p : X → ℝ) (ρ : X → Matrix H H ℂ) :
    Matrix (X × H) (X × H) ℂ :=
  Matrix.of fun i j => if i.1 = j.1 then (p i.1 : ℂ) * ρ i.1 i.2 j.2 else 0

/-- Marginal on `P ⊗ Q` of an operator on `P ⊗ (Q ⊗ S)` (trace out the third system). -/
def tr3 {P Q T : Type} [Fintype T] (Z : Matrix (P × (Q × T)) (P × (Q × T)) ℂ) :
    Matrix (P × Q) (P × Q) ℂ :=
  Matrix.of fun i j => ∑ t, Z (i.1, (i.2, t)) (j.1, (j.2, t))

/-- Marginal on `P ⊗ T` of an operator on `P ⊗ (Q ⊗ T)` (trace out the second system). -/
def tr2 {P Q T : Type} [Fintype Q] (Z : Matrix (P × (Q × T)) (P × (Q × T)) ℂ) :
    Matrix (P × T) (P × T) ℂ :=
  Matrix.of fun i j => ∑ q, Z (i.1, (q, i.2)) (j.1, (q, j.2))

/-- The Holevo quantity `χ(N, E) = S(∑ₓ pₓ N(ρₓ)) − ∑ₓ pₓ S(N(ρₓ))` of an ensemble (p. 5). -/
def holevoQ {A B : Type} [Fintype B] [DecidableEq B] (N : Matrix A A ℂ → Matrix B B ℂ)
    {m : ℕ} (p : Fin m → ℝ) (ρ : Fin m → Matrix A A ℂ) : ℝ :=
  S (∑ x, (p x : ℂ) • N (ρ x)) - ∑ x, p x * S (N (ρ x))

/-- The Holevo information `χ(N) = max_E χ(N, E)` (Eq. (4)) over all finite ensembles
`E = {pₓ, ρₓ}` of (mixed) states. For a channel the set is nonempty and bounded above by
`log |B|`, so the `sSup` is the paper's maximum. -/
def chi {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (N : Matrix A A ℂ → Matrix B B ℂ) : ℝ :=
  sSup {c : ℝ | ∃ (m : ℕ) (p : Fin m → ℝ) (ρ : Fin m → Matrix A A ℂ),
    IsProbVec p ∧ (∀ x, IsState (ρ x)) ∧ c = holevoQ N p ρ}

/-- The classical capacity `C(N) = lim_n χ(N^{⊗n})/n` (Eq. (7)), encoded as
`sup_{n ≥ 1} χ(N^{⊗n})/n`; by superadditivity of `χ` and Fekete's lemma the limit exists and
equals this supremum (bounded by `log |B|` for a channel). -/
def capC {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (N : Matrix A A ℂ → Matrix B B ℂ) : ℝ :=
  ⨆ n : ℕ, chi (chanPow (n + 1) N) / ((n : ℝ) + 1)

/-! ### Entropic quantities of a tripartite state `ω_{XAB}` on `X ⊗ (A ⊗ B)` -/

/-- `I(AX; B)_ω = H(AX) + H(B) − H(AXB)`. -/
def mutInfAX_B {X A B : Type} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (ω : Matrix (X × (A × B)) (X × (A × B)) ℂ) : ℝ :=
  S (tr3 ω) + S (ptraceL (ptraceL ω)) - S ω

/-- The coherent information `I(A⟩BX)_ω = H(BX) − H(ABX)` (p. 11). -/
def cohA_BX {X A B : Type} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (ω : Matrix (X × (A × B)) (X × (A × B)) ℂ) : ℝ :=
  S (tr2 ω) - S ω

/-- `I(X; B)_ω = H(X) + H(B) − H(XB)`. -/
def mutInfX_B {X A B : Type} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (ω : Matrix (X × (A × B)) (X × (A × B)) ℂ) : ℝ :=
  S (ptraceR (tr3 ω)) + S (ptraceL (ptraceL ω)) - S (tr2 ω)

/-- `H(FE)_ξ = H(EF)_ξ` for `ξ` on `X ⊗ (E ⊗ F)`. -/
def entEF {X E F : Type} [Fintype X] [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
    (ξ : Matrix (X × (E × F)) (X × (E × F)) ℂ) : ℝ :=
  S (ptraceL ξ)

/-- The conditional entropy `H(E|X)_ξ = H(XE) − H(X)` for `ξ` on `X ⊗ (E ⊗ F)`. -/
def condEntE_X {X E F : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
    [Fintype F] (ξ : Matrix (X × (E × F)) (X × (E × F)) ℂ) : ℝ :=
  S (tr3 ξ) - S (ptraceR (tr3 ξ))

end ApproxHolevo



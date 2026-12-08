-- Prove2me | Definitions.hex_17.hex_f2.Def_QCapStrongConverse_Tilted
-- name    : QCapStrongConverse_Tilted
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:05:41.348584+00:00
-- url     : https://prove2.me/theorems/17f2e101-d23c-522b-ad79-582feaa741de
-- title:
--   Tilted states: optimizers of (34), the tilted state (35), Holevo saddle data and the tilted c-q states (55)-(56)
-- statement:
--   * For $\omega_{BE}$ and $0<s<1$: the objective $\mathrm{Tr}[\omega_{BE}(\sigma_B^{-s}\otimes\tau_E^s)]$ of (34), its inner maximum over density operators $\tau_E$, and the normalized tilted operator $(\sigma^{-s/2}\otimes\tau^{s/2})\omega_{BE}(\sigma^{-s/2}\otimes\tau^{s/2})/\mathrm{Tr}[\omega_{BE}(\sigma^{-s}\otimes\tau^s)]$ (35).
--   * An optimizer pair: $\sigma^\star$ a density operator positive on $\mathrm{supp}\,\omega_B$ minimizing the inner maximum among such states, $\tau^\star$ attaining the inner maximum at $\sigma^\star$. `tiltedState ω_BE s` is the tilted state (35) of the optimizer pair (unique by Lemma 6; for singular $\omega_B$, $\omega_E$ the restriction to supports of p. 14), defined for every input.
--   * For a finite family of pure states $\omega^x_{BE}=|\varphi_x\rangle\langle\varphi_x|$: comparison states positive on $\mathrm{supp}\sum_x\omega^x_B$ (p. 11); the norms $\|\sigma^{-s/2}\omega^x_B\sigma^{-s/2}\|_\alpha$, $\alpha=1/(1-s)$; the radius $\max_x$ (51); the payoff $\sum_xp_x\|\cdot\|_\alpha$ and its infimum over comparison states (52); the family Rényi Holevo quantity $C^{(1)}_\alpha(\{\omega^x_B\}_x)$ (probabilities optimized, states fixed); saddle pairs of (52) and saddle data (with maximizers $\tau^{x,\star}$ of (54)); the tilted states $\xi^x_{BE}$ (55), $\xi_{XBE}=\sum_xp^\star_x|x\rangle\langle x|\otimes\xi^x_{BE}$ (56) and its $XB$ marginal.
--
--   **Formalization Note** "$\sigma_B>0$" in Sec. III C means positive on the support $S=\mathrm{supp}\sum_x\omega^x_B$, encoded as a density operator with $\mathrm{supp}\,\sigma=S$; when $\sum_x\omega^x_B>0$ this is positive definiteness. `tiltedState` is chosen from the (unique) optimizer pair by `Classical.choose` and is $0$ only if no optimizer pair exists, which Lemma 6 excludes; Lemma 6 states that it equals (35) for the optimizers. Real suprema and infima here are over nonempty bounded sets (the inner maximum is at most $\mathrm{Tr}[\omega(\sigma^{-s}\otimes I)]$; the norms are nonnegative).
-- source:
--   Hao-Chung Cheng and Marco Tomamichel, No information transmission through quantum channels above capacity, arXiv:2609.08998v1, Sec. III B, Eqs. (34)-(35), p. 9; Sec. III C, Eqs. (51)-(56), p. 11; Sec. III D, p. 14; Eqs. (79)-(82), p. 15

import Mathlib
import Definitions.hex_19.hex_db.Def_QCapStrongConverse_Basic

open Matrix
open scoped ComplexOrder Kronecker

noncomputable section

namespace QCapStrongConverse

/-!
# Tilted states

Cheng–Tomamichel, arXiv:2609.08998v1, Sec. III B, Eqs. (34)–(35), p. 9; Sec. III C,
Eqs. (51)–(56), p. 11; Sec. III D, p. 14 (support restriction); Sec. IV, Eqs. (79)–(82), p. 15.

**Quantum tilted state.** For an operator `ω_BE` (the `BE` marginal of a pure `ω_RBE`) and
`0 < s < 1`, the objective of (34) is `Tr[ω_BE(σ_B^{−s} ⊗ τ_E^{s})]` (powers on the support). Its
optimizers are a comparison state `σ⋆` that is a density operator positive on `supp ω_B`
(`supp σ = supp ω_B`; for `ω_B > 0` this is `σ > 0`, and for singular `ω_B` it is the restriction
of `B` to `supp ω_B` described on p. 14) minimizing `max_τ Tr[ω_BE(σ^{−s} ⊗ τ^s)]`, and a density
operator `τ⋆` attaining that maximum at `σ⋆`. The tilted state (35) is
`ζ_BE = (σ⋆^{−s/2} ⊗ τ⋆^{s/2}) ω_BE (σ⋆^{−s/2} ⊗ τ⋆^{s/2}) / Tr[ω_BE(σ⋆^{−s} ⊗ τ⋆^{s})]`.
`tiltedState ω_BE s` is this state for the optimizers (unique by Lemma 6 and its support-restricted
version, p. 14); it is defined for every input, and is `0` only if no optimizer pair exists.

**Holevo tilted states.** For a finite family of vectors `φ_x` on `B ⊗ E` (pure `ω^x_BE`,
`x ∈ Fin k`), comparison states are density operators positive on
`S = supp Σ_x ω^x_B` (p. 11). The order is `α = 1/(1 − s)`. Saddle data at `s` are a
probability vector `p⋆`, a comparison state `σ⋆` such that `(p⋆, σ⋆)` is a saddle pair of
`(p, σ) ↦ Σ_x p_x ‖σ^{−s/2} ω^x_B σ^{−s/2}‖_α` (52), and states `τ^{x,⋆}_E` maximizing
`Tr[ω^x_BE(σ⋆^{−s} ⊗ τ^s)]` (54). From them `ξ^x_BE` (55) and `ξ_XBE`, `τ⋆_XE` (56) are formed.
-/

variable {B E : Type*} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]

attribute [local instance] Classical.propDecidable

/-- The objective of (34), `Tr[ω_BE (σ_B^{−s} ⊗ τ_E^{s})]`. -/
def tiltObj (ω : Matrix (B × E) (B × E) ℂ) (s : ℝ) (σ : Matrix B B ℂ) (τ : Matrix E E ℂ) : ℝ :=
  (Matrix.trace (ω * (gpow σ (-s) ⊗ₖ gpow τ s))).re

/-- The inner maximum of (34) (and of (54)), `max_{τ_E} Tr[ω_BE (σ_B^{−s} ⊗ τ_E^{s})]`, a real
supremum over density operators `τ_E` (bounded by `Tr[ω_BE(σ^{−s} ⊗ I)]` since `τ^s ≤ I`). -/
def tiltMax (ω : Matrix (B × E) (B × E) ℂ) (s : ℝ) (σ : Matrix B B ℂ) : ℝ :=
  ⨆ τ : {τ : Matrix E E ℂ // IsDensity τ}, tiltObj ω s σ τ.1

/-- The normalized tilted operator of (35) / (55) built from `σ`, `τ`. -/
def tiltForm (ω : Matrix (B × E) (B × E) ℂ) (s : ℝ) (σ : Matrix B B ℂ) (τ : Matrix E E ℂ) :
    Matrix (B × E) (B × E) ℂ :=
  (1 / (tiltObj ω s σ τ : ℂ)) •
    ((gpow σ (-s / 2) ⊗ₖ gpow τ (s / 2)) * ω * (gpow σ (-s / 2) ⊗ₖ gpow τ (s / 2)))

/-- `σ` is a comparison state positive on `supp ρ`: a density operator with `supp σ = supp ρ`. -/
def IsFaithfulOn (σ ρ : Matrix B B ℂ) : Prop :=
  IsDensity σ ∧ supp σ = supp ρ

/-- `(σ, τ)` is an optimizer pair of (34) for `ω_BE` at `s`: `σ` positive on `supp ω_B` minimizes
the inner maximum among such states and `τ` attains the inner maximum at `σ`. -/
def IsTiltOptimizer (ω : Matrix (B × E) (B × E) ℂ) (s : ℝ) (σ : Matrix B B ℂ)
    (τ : Matrix E E ℂ) : Prop :=
  IsFaithfulOn σ (ptraceRight ω) ∧ IsDensity τ ∧ tiltObj ω s σ τ = tiltMax ω s σ ∧
    ∀ σ' : Matrix B B ℂ, IsFaithfulOn σ' (ptraceRight ω) → tiltMax ω s σ ≤ tiltMax ω s σ'

/-- The quantum tilted state `ζ_BE` (35) at parameter `s`, built from the optimizers of (34)
(with `B` restricted to `supp ω_B`, p. 14); `0` if no optimizer pair exists. -/
def tiltedState (ω : Matrix (B × E) (B × E) ℂ) (s : ℝ) : Matrix (B × E) (B × E) ℂ :=
  if h : ∃ p : Matrix B B ℂ × Matrix E E ℂ, IsTiltOptimizer ω s p.1 p.2 then
    tiltForm ω s h.choose.1 h.choose.2
  else 0

variable {k : ℕ}

/-- The `B` marginals `ω^x_B` of the pure family `ω^x_BE = |φ_x⟩⟨φ_x|`. -/
def famB (φ : Fin k → (B × E → ℂ)) (x : Fin k) : Matrix B B ℂ :=
  ptraceRight (ketbra (φ x))

/-- `S`-supported comparison states: density operators positive on `supp Σ_x ω^x_B` (p. 11). -/
def IsFamComparison (φ : Fin k → (B × E → ℂ)) (σ : Matrix B B ℂ) : Prop :=
  IsFaithfulOn σ (∑ x, famB φ x)

/-- `‖σ^{−s/2} ω σ^{−s/2}‖_α` with `α = 1/(1 − s)`, the norms in (51)–(54). -/
def normTerm (s : ℝ) (σ ω : Matrix B B ℂ) : ℝ :=
  schattenPSD (1 / (1 - s)) (gpow σ (-s / 2) * ω * gpow σ (-s / 2))

/-- The information-radius objective of (51), `max_x ‖σ^{−s/2} ω^x_B σ^{−s/2}‖_α`. -/
def radiusObj (φ : Fin k → (B × E → ℂ)) (s : ℝ) (σ : Matrix B B ℂ) : ℝ :=
  ⨆ x : Fin k, normTerm s σ (famB φ x)

/-- The payoff of (52), `Σ_x p_x ‖σ^{−s/2} ω^x_B σ^{−s/2}‖_α`. -/
def saddleObj (φ : Fin k → (B × E → ℂ)) (s : ℝ) (p : Fin k → ℝ) (σ : Matrix B B ℂ) : ℝ :=
  ∑ x, p x * normTerm s σ (famB φ x)

/-- `inf_{σ_B > 0} Σ_x p_x ‖σ^{−s/2} ω^x_B σ^{−s/2}‖_α` (52), over `S`-supported comparison
states (a nonempty set of nonnegative values). -/
def saddleInf (φ : Fin k → (B × E → ℂ)) (s : ℝ) (p : Fin k → ℝ) : ℝ :=
  ⨅ σ : {σ : Matrix B B ℂ // IsFamComparison φ σ}, saddleObj φ s p σ.1

/-- The family Rényi Holevo quantity `C^{(1)}_α({ω^x_B}_x)`: the supremum over probability vectors
`p` of `I_α(X;B)` of `Σ_x p_x |x⟩⟨x| ⊗ ω^x_B` (states fixed, p. 11). -/
def famRenyiHolevo (α : ℝ) (φ : Fin k → (B × E → ℂ)) : ℝ :=
  ⨆ p : {p : Fin k → ℝ // IsProbVec p}, renyiMutualInfo α (cqState p.1 (famB φ))

/-- `(p, σ)` is a saddle pair of (52) at parameter `s`. -/
def IsSaddlePair (φ : Fin k → (B × E → ℂ)) (s : ℝ) (p : Fin k → ℝ) (σ : Matrix B B ℂ) : Prop :=
  IsProbVec p ∧ IsFamComparison φ σ ∧
    (∀ p' : Fin k → ℝ, IsProbVec p' → saddleObj φ s p' σ ≤ saddleObj φ s p σ) ∧
    (∀ σ' : Matrix B B ℂ, IsFamComparison φ σ' → saddleObj φ s p σ ≤ saddleObj φ s p σ')

/-- Saddle data `(p⋆, σ⋆, {τ^{x,⋆}_E})` of Lemma 9 at parameter `s`: a saddle pair and, for every
letter, a maximizer of (54) at `σ⋆`. -/
def IsSaddleData (φ : Fin k → (B × E → ℂ)) (s : ℝ) (p : Fin k → ℝ) (σ : Matrix B B ℂ)
    (τ : Fin k → Matrix E E ℂ) : Prop :=
  IsSaddlePair φ s p σ ∧
    ∀ x, IsDensity (τ x) ∧ tiltObj (ketbra (φ x)) s σ (τ x) = tiltMax (ketbra (φ x)) s σ

/-- The tilted states `ξ^x_BE` of (55). -/
def xiLetter (φ : Fin k → (B × E → ℂ)) (s : ℝ) (σ : Matrix B B ℂ) (τ : Fin k → Matrix E E ℂ)
    (x : Fin k) : Matrix (B × E) (B × E) ℂ :=
  tiltForm (ketbra (φ x)) s σ (τ x)

/-- `ξ_XBE = Σ_x p⋆_x |x⟩⟨x| ⊗ ξ^x_BE` (56). -/
def xiXBE (φ : Fin k → (B × E → ℂ)) (s : ℝ) (p : Fin k → ℝ) (σ : Matrix B B ℂ)
    (τ : Fin k → Matrix E E ℂ) : Matrix (Fin k × (B × E)) (Fin k × (B × E)) ℂ :=
  cqState p (xiLetter φ s σ τ)

/-- The `XB` marginal `ξ_XB = Σ_x p⋆_x |x⟩⟨x| ⊗ ξ^x_B`. -/
def xiXB (φ : Fin k → (B × E → ℂ)) (s : ℝ) (p : Fin k → ℝ) (σ : Matrix B B ℂ)
    (τ : Fin k → Matrix E E ℂ) : Matrix (Fin k × B) (Fin k × B) ℂ :=
  ptraceThird (xiXBE φ s p σ τ)

end QCapStrongConverse



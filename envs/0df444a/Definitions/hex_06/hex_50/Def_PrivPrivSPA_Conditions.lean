-- Prove2me | Definitions.hex_06.hex_50.Def_PrivPrivSPA_Conditions
-- name    : PrivPrivSPA_Conditions
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:11:56.980742+00:00
-- url     : https://prove2.me/theorems/06508386-8c06-55ab-bd47-8487f4603a89
-- title:
--   Posteriors, Winner-Dominance, No-Rent Winner, symmetric private private structures, tie-weighted prior, Lemma 3.7 conditions
-- statement:
--   For real signals and a joint law $\rho$ of (values, signals):
--
--   1. **Posterior** $H(s)$ (Definition 3.2): the conditional law of $v$ given $s$ (a disintegration of $\rho$); $x_i(s)=\mathbb E[v_i\mid s]$.
--   2. **Winner-Dominance** at $(s,i)$: if $s_i=\max(s)$ then $v_i=\max(v)$ on the support of $H(s)$. **No-Rent Winner** at $(s,i)$: if $s_i=\max(s)$ then $x_i(s)=\mathrm{secmax}(s)$ (Definitions 3.2–3.3). Each holds for almost every signal profile (or almost every profile with a unique highest signal).
--   3. **Symmetric private private on $(a,b)$** (Definition 3.1 with Section 3.2's interval): independent signals, each uniform on $(a,b)$, and $\rho$ invariant under every permutation acting on both profiles.
--   4. $V(i)=\{v:v_i=\max(v)\}$, $\bar S(i)=\{s\in(a,b)^N:s_i=\max(s)\}$, $\hat S(i)$ its unique-maximum part, $\phi^{(i)}$ the uniform law on $\bar S(i)$; the **tie-weighted law** $\hat\lambda^{(i)}(v)\propto\lambda(v)/m(v)$ on $V(i)$ (Eq. (4)) and its $v_i$-marginal $\hat\lambda_i$ (Eq. (3)).
--   5. **Lemma 3.7 conditions** for $\varepsilon$: symmetric private private on $(a,b)\subseteq[0,\bar v]$ with $0<b-a\le\varepsilon$, and at almost every profile with unique top bidder $i$: (2a) $x_i(s)=\mathrm{secmax}(s)-(\mathrm{secmax}(s)-a)\varepsilon/(2N)$ if $\mathrm{secmax}(s)<(s_i+a)/2$, else $\mathrm{secmax}(s)+(s_i-\mathrm{secmax}(s))\varepsilon/N$; (2b) $x_k(s)\le x_i(s)$ for every $k\ne i$.
--
--   **Formalization Note** Posteriors are determined up to null sets, so every "for all $s$" condition on them is stated almost everywhere.
-- source:
--   Liu, Tang, Wang and Zhang, Private Private Information in Second-Price Auction, arXiv:2604.24530v2, Definitions 3.1–3.3, pp. 10–12; Section 3.2, pp. 16–18, Eqs. (3)–(4); Lemma 3.7, p. 19

import Mathlib
import Definitions.hex_90.hex_7a.Def_PrivPrivSPA_Game

/-!
# Posteriors, Winner-Dominance, No-Rent Winner, symmetric private private structures, the
# tie-weighted prior and the Lemma 3.7 conditions

Liu, Tang, Wang and Zhang, *Private Private Information in Second-Price Auction*,
arXiv:2604.24530v2, Definitions 3.1–3.3 (pp. 10–12), Section 3.2 (pp. 16–18, Eqs. (3)–(4)),
Lemma 3.7's conditions (p. 19).

**Formalization Note.**
* Signals are real (`RealInfo`); a joint law of values and signals is a measure on
  `(Fin N → ℝ) × (Fin N → ℝ)`. The posterior `H(s)` (Definition 3.2) is the conditional kernel
  `postOf ρ` of the value profile given the signal profile (a disintegration of `ρ`); it is
  determined up to a null set of signal profiles, so every "for all `s`" condition on
  posteriors is stated for almost every `s` with respect to the signal law.
* `x_i(s) = E[v_i | s]` is `interim κ s i = ∫ v_i d(κ s)`.
* Winner-Dominance at `(s, i)`: if `s_i = max(s)` then `v_i = max(v)` on the posterior support,
  i.e. the open set `{v | v_i < max(v)}` has posterior measure `0`. No-Rent Winner at `(s, i)`:
  if `s_i = max(s)` then `x_i(s) = secmax(s)`.
* `WinnerDominance`/`NoRentWinner`: for almost every signal profile, for every bidder (the
  definitions as printed, a.e.). The `…UniqueTop` variants require it only for profiles where
  `i` holds the unique highest signal (Lemma 3.3's hypothesis, Proposition 3.8's conclusion).
* Symmetric private private structure on the interval `S̄ = (a, b)` (Definition 3.1, with the
  common signal space of Section 3.2, p. 16): independent signals, each uniform on `(a, b)`,
  and `π` invariant under every permutation `ξ` acting on both profiles,
  `(ξ v)_i = v_{ξ(i)}`, i.e. `v ↦ v ∘ ξ`.
* `tieWeightedLaw P i` is `λ̂^{(i)}` (Eq. (4), p. 18): `λ(v)/m(v)` on `V(i) = {v | v_i = max(v)}`,
  normalized. Its `v_i`-marginal is `λ̂_i` (Eq. (3)).
* `sbar a b i = S̄(i)`, `shat a b i = Ŝ(i)` (p. 17); `phiWin a b i = ϕ^{(i)}`, the normalized
  Lebesgue (uniform) measure on `S̄(i)`.
* `Lemma37Conditions I a b ε`: conditions 1–2 of Lemma 3.7 (p. 19) for a symmetric private
  private structure with common signal space `(a, b) ⊆ [0, v̄]`.
-/

open MeasureTheory ProbabilityTheory

namespace PrivPrivSPA

variable {N : ℕ}

/-- The posterior kernel `H` of a joint law `ρ` of (values, signals): the conditional law of the
value profile given the signal profile. -/
noncomputable def postOf (ρ : Measure ((Fin N → ℝ) × (Fin N → ℝ))) [IsFiniteMeasure ρ] :
    Kernel (Fin N → ℝ) (Fin N → ℝ) :=
  (ρ.map Prod.swap).condKernel

/-- `x_i(s) = E[v_i | s]` under the posterior kernel `κ`. -/
noncomputable def interim (κ : Kernel (Fin N → ℝ) (Fin N → ℝ)) (s : Fin N → ℝ) (i : Fin N) :
    ℝ :=
  ∫ v, v i ∂(κ s)

/-- Bidder `i` holds the unique highest signal of `s`. -/
def IsUniqueTop (s : Fin N → ℝ) (i : Fin N) : Prop := ∀ j, j ≠ i → s j < s i

/-- Winner-Dominance at `(s, i)` (Definition 3.2) for the posterior `μ = H(s)`. -/
def WDAt (μ : Measure (Fin N → ℝ)) (s : Fin N → ℝ) (i : Fin N) : Prop :=
  s i = maxv s → μ {v | v i < maxv v} = 0

/-- No-Rent Winner at `(s, i)` (Definition 3.3) for the posterior `μ = H(s)`. -/
def NRWAt (μ : Measure (Fin N → ℝ)) (s : Fin N → ℝ) (i : Fin N) : Prop :=
  s i = maxv s → ∫ v, v i ∂μ = secmax s

variable {P : SymPrior N}

/-- Winner-Dominance (Definition 3.2), for almost every signal profile. -/
def WinnerDominance (I : RealInfo P) : Prop :=
  ∀ᵐ s ∂I.sigLaw, ∀ i, WDAt (postOf I.π s) s i

/-- No-Rent Winner (Definition 3.3), for almost every signal profile. -/
def NoRentWinner (I : RealInfo P) : Prop :=
  ∀ᵐ s ∂I.sigLaw, ∀ i, NRWAt (postOf I.π s) s i

/-- Winner-Dominance for almost every signal profile with a unique highest signal. -/
def WinnerDominanceUniqueTop (I : RealInfo P) : Prop :=
  ∀ᵐ s ∂I.sigLaw, ∀ i, IsUniqueTop s i → WDAt (postOf I.π s) s i

/-- No-Rent Winner for almost every signal profile with a unique highest signal. -/
def NoRentWinnerUniqueTop (I : RealInfo P) : Prop :=
  ∀ᵐ s ∂I.sigLaw, ∀ i, IsUniqueTop s i → NRWAt (postOf I.π s) s i

/-- The uniform distribution on the interval `(a, b)`. -/
noncomputable def uniformIoo (a b : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (b - a))⁻¹ • volume.restrict (Set.Ioo a b)

/-- A symmetric private private joint law on the common signal space `(a, b)`
(Definition 3.1): independent signals, uniform marginals on `(a, b)`, permutation invariance. -/
def IsSymPP (ρ : Measure ((Fin N → ℝ) × (Fin N → ℝ))) (a b : ℝ) : Prop :=
  a < b ∧
    iIndepFun (fun i (p : (Fin N → ℝ) × (Fin N → ℝ)) => p.2 i) ρ ∧
    (∀ i, ρ.map (fun p => p.2 i) = uniformIoo a b) ∧
    ∀ ξ : Equiv.Perm (Fin N), ρ.map (fun p => (p.1 ∘ ξ, p.2 ∘ ξ)) = ρ

/-- `V(i) = {v | v_i = max(v)}` (p. 17). -/
def winSet (i : Fin N) : Set (Fin N → ℝ) := {v | v i = maxv v}

/-- `S̄(i) = {s ∈ (a, b)^N | s_i = max(s)}` (p. 17). -/
def sbar (a b : ℝ) (i : Fin N) : Set (Fin N → ℝ) :=
  {s | (∀ j, s j ∈ Set.Ioo a b) ∧ s i = maxv s}

/-- `Ŝ(i) = {s ∈ (a, b)^N | s_i > max_{j ≠ i} s_j}` (p. 17). -/
def shat (a b : ℝ) (i : Fin N) : Set (Fin N → ℝ) :=
  {s | (∀ j, s j ∈ Set.Ioo a b) ∧ IsUniqueTop s i}

/-- `ϕ^{(i)}`: the uniform (normalized Lebesgue) probability measure on `S̄(i)` (p. 18). -/
noncomputable def phiWin (a b : ℝ) (i : Fin N) : Measure (Fin N → ℝ) :=
  (volume (sbar a b i))⁻¹ • volume.restrict (sbar a b i)

/-- The tie weight `1{v_i = max(v)}/m(v)` of Eqs. (3)–(4). -/
noncomputable def tieWeight (i : Fin N) (v : Fin N → ℝ) : ENNReal :=
  if v i = maxv v then ((numMax v : ℕ) : ENNReal)⁻¹ else 0

/-- The tie-weighted distribution `λ̂^{(i)} ∈ Δ(V(i))` (Eq. (4), p. 18). -/
noncomputable def tieWeightedLaw (P : SymPrior N) (i : Fin N) : Measure (Fin N → ℝ) :=
  (∫⁻ v, tieWeight i v ∂P.law)⁻¹ • P.law.withDensity (tieWeight i)

/-- The modified prior `λ̂_i` (Eq. (3), p. 17): the `v_i`-marginal of `λ̂^{(i)}`. -/
noncomputable def modifiedPrior (P : SymPrior N) (i : Fin N) : Measure ℝ :=
  (tieWeightedLaw P i).map (fun v => v i)

/-- The conditions of Lemma 3.7 (p. 19) for `ε` and the common signal space `(a, b)`. -/
def Lemma37Conditions (I : RealInfo P) (a b ε : ℝ) : Prop :=
  IsSymPP I.π a b ∧ 0 ≤ a ∧ b ≤ P.vbar ∧ 0 < b - a ∧ b - a ≤ ε ∧
    (∀ᵐ s ∂I.sigLaw, ∀ i, IsUniqueTop s i →
      interim (postOf I.π) s i =
        if secmax s < (s i + a) / 2 then secmax s - (secmax s - a) * ε / (2 * N)
        else secmax s + (s i - secmax s) * ε / N) ∧
    (∀ᵐ s ∂I.sigLaw, ∀ i j, IsUniqueTop s j → i ≠ j →
      interim (postOf I.π) s i ≤ interim (postOf I.π) s j)

end PrivPrivSPA



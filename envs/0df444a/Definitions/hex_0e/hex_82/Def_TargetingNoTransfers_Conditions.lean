-- Prove2me | Definitions.hex_0e.hex_82.Def_TargetingNoTransfers_Conditions
-- name    : TargetingNoTransfers_Conditions
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:56:46.425291+00:00
-- url     : https://prove2.me/theorems/0e822ad2-dc96-5b77-a707-5157e6b9f92a
-- title:
--   Stochastic monotonicity (Definition 6), exchangeability, $C^k(\Gamma)$ norms, stability (Definition 7), upper-set slack (Definition 8), Pareto efficiency subject to (S')
-- statement:
--   1. **Stochastic dominance**: $L_1$ $\succeq$-dominates $L_2$ if $L_2(B)\le L_1(B)$ for every measurable $\succeq$-upper set $B$. With $L(X\mid A)$ the conditional law, $X$ is **$\succeq$-stochastically decreasing in $Y$ conditional on $E$** (Definition 6) if $P(E)>0$ and, for all $t>t'$ with $P(Y\ge t,E)>0$, $L(X\mid Y\ge t',E)$ dominates $L(X\mid Y\ge t,E)$.
--   2. **Exchangeable** $f$: invariant under every permutation of coordinates, $m$-a.e. on $\Gamma$.
--   3. **$C^k(\Gamma)$ norm**: $\|f\|_{C^k}=\sum_{j\le k}\sup_{\theta\in\Gamma}\|D^jf(\theta)|_{TH}\|$ for $C^k$ functions $f$ on $\mathbb R^N$.
--   4. **Stability** (Definition 7) of a property at $(\lambda^*,g^*,s^*)$: some $\varepsilon>0$ such that the property holds for every admissible $(\lambda,g,s)$ with $\lambda=e^\ell\lambda^*$, $g=e^hg^*/\int_\Gamma e^hg^*dm$ on $\Gamma$, and $\|\ell\|_{C^1}+\|h\|_{C^2}+\|s-s^*\|<\varepsilon$.
--   5. **Upper-set slack** (Definition 8): $C\subseteq\Gamma_i$ is a $\succ_i$-upper set if $\theta\in C$, $\theta'\succ_i\theta$, $\theta'\in\Gamma_i$ imply $\theta'\in C$; with $\alpha=m|_\Gamma+\sigma|_{\partial\Gamma}$, there is $\eta>0$ with $\mu(C)\ge\eta\min\{\alpha(C),\alpha(\Gamma_i\setminus C)\}$ for every $i$ and every closed $\succ_i$-upper set $C\subseteq\Gamma_i$ (BUS).
--   6. **Pareto efficiency subject to (S')** (Proposition 4): $x$ satisfies (S') and there is no allocation rule $\tilde x$ satisfying (S') with $\theta\cdot\tilde x(\theta)\ge\theta\cdot x(\theta)$ for all $\theta$ and strict inequality on a set of positive $G$-mass.
--
--   **Formalization Note** "Admissible primitive vector" is undefined in the paper and is read as "satisfying the standing assumptions". $C^k(\Gamma)$ functions are represented by $C^k$ functions on $\mathbb R^N$ (every $C^k(\Gamma)$ function on the polytope $\Gamma$ extends); the norm uses only derivatives along $TH$ on $\Gamma$.
-- source:
--   Tokarski, Targeting Without Transfers, arXiv:2602.00487v7, Definitions 6–8 and Propositions 2, 4, pp. 17–21

import Mathlib
import Definitions.hex_70.hex_1f.Def_TargetingNoTransfers_Simplex
import Definitions.hex_87.hex_63.Def_TargetingNoTransfers_Problem1
import Definitions.hex_02.hex_db.Def_TargetingNoTransfers_Primitives
import Definitions.hex_d4.hex_31.Def_TargetingNoTransfers_PureOption
import Definitions.hex_e4.hex_55.Def_TargetingNoTransfers_RentMeasure

open MeasureTheory

namespace TargetingNoTransfers

/-!
# Stochastic monotonicity (Definition 6), exchangeability, `C^k(Γ)` norms, stability
# (Definition 7), upper-set slack (Definition 8), Pareto efficiency subject to (S')

Tokarski, *Targeting Without Transfers*, arXiv:2602.00487v7: Definition 6 (p. 17),
Proposition 2 (p. 18), Definition 7 (p. 19), Definition 8 (p. 20), Proposition 4 (pp. 20–21).

**Formalization Note.**
* `StochDominates le L₁ L₂` ("`L₁` `⪰`-stochastically dominates `L₂`", first order): `L₂(B) ≤
  L₁(B)` for every measurable `⪰`-upper set `B` (`le a b` is `a ⪯ b`).
* `condLaw μ X A = μ(A)⁻¹ · (μ|_A) ∘ X⁻¹` is `L(X ∣ A)`. `IsStochDecreasing μ X Y E le` is
  Definition 6: `μ(E) > 0`, and for all `t > t'` with `μ(Y ≥ t, E) > 0`, `L(X ∣ Y ≥ t', E)`
  dominates `L(X ∣ Y ≥ t, E)`.
* Exchangeability of `g` and `λ`: invariance under every permutation of coordinates,
  `m`-a.e. on `Γ` (for the density this is exchangeability of `G`).
* `C^k(Γ)` functions are represented by `C^k` functions on `ℝ^N` (every `C^k(Γ)` function on
  the polytope `Γ` extends, Whitney); `ckNorm k f = ∑_{j ≤ k} sup_{θ ∈ Γ} ‖D^j f(θ)|_{TH}‖` uses
  the intrinsic derivatives (restricted to `TH`), so it depends only on `f` near `Γ` in `H`.
* Definition 7, stability at `P₀`: some `ε > 0` such that the property holds for every
  admissible `(λ, g, s)` with `λ = e^ℓ λ*`, `g = e^h g* / ∫_Γ e^h g* dm` (on `Γ`) and
  `‖ℓ‖_{C¹} + ‖h‖_{C²} + ‖s − s*‖ < ε`. "Admissible primitive vector" is not defined in the paper;
  it is read as "satisfying the standing assumptions" (`Primitives.Standing`; the weak gradient
  and trace fields are those of the new `g`, unique a.e.).
* Definition 8: `C ⊆ Γ_i` is a `≻_i`-upper set if `θ ∈ C`, `θ' ≻_i θ`, `θ' ∈ Γ_i` give `θ' ∈ C`;
  `α = m|_Γ + σ|_∂Γ` (both finite on the compact `Γ`), and (BUS) is
  `µ(C) ≥ η min{α(C), α(Γ_i ∖ C)}` for every closed `≻_i`-upper `C ⊆ Γ_i`.
* Pareto efficiency subject to (S') (Proposition 4): `x` is an allocation rule satisfying (S'),
  and no allocation rule `x̃` satisfying (S') has `θ · x̃(θ) ≥ θ · x(θ)` for all `θ ∈ Γ` with
  strict inequality on a set of positive `G`-mass.
-/

/-- `L₁` `⪰`-stochastically dominates `L₂`: `L₂(B) ≤ L₁(B)` for every measurable upper set `B`. -/
def StochDominates {α : Type*} [MeasurableSpace α] (le : α → α → Prop) (L₁ L₂ : Measure α) :
    Prop :=
  ∀ B : Set α, MeasurableSet B → (∀ a ∈ B, ∀ b, le a b → b ∈ B) → L₂ B ≤ L₁ B

/-- The conditional law `L(X ∣ A)`. -/
noncomputable def condLaw {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] (μ : Measure Ω)
    (X : Ω → α) (A : Set Ω) : Measure α :=
  (μ A)⁻¹ • (μ.restrict A).map X

/-- Definition 6: `X` is `⪰`-stochastically decreasing in `Y` conditional on `E`. -/
def IsStochDecreasing {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] (μ : Measure Ω)
    (X : Ω → α) (Y : Ω → ℝ) (E : Set Ω) (le : α → α → Prop) : Prop :=
  0 < μ E ∧
    ∀ t t' : ℝ, t' < t → 0 < μ ({ω | t ≤ Y ω} ∩ E) →
      StochDominates le (condLaw μ X ({ω | t' ≤ Y ω} ∩ E)) (condLaw μ X ({ω | t ≤ Y ω} ∩ E))

/-- `f` is exchangeable on `Γ` (invariant under coordinate permutations, `m`-a.e.). -/
def IsExchangeable {N : ℕ} (f : Pt N → ℝ) : Prop :=
  ∀ σ : Equiv.Perm (Fin N), (fun θ => f (permute σ θ)) =ᵐ[(volH N).restrict (simplex N)] f

/-- The `C^k(Γ)` norm `∑_{j ≤ k} sup_Γ ‖D^j f|_{TH}‖`. -/
noncomputable def ckNorm {N : ℕ} (k : ℕ) (f : Pt N → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1),
    sSup ((fun θ => ‖(iteratedFDeriv ℝ j f θ).compContinuousLinearMap
      (fun _ => (tangentSubspace N).subtypeL)‖) '' simplex N)

/-- Definition 7: a property of primitives is stable at `P₀`. -/
def IsStableAt {N : ℕ} (P₀ : Primitives N) (prop : Primitives N → Prop) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧
    ∀ ℓ h : Pt N → ℝ, ContDiff ℝ 1 ℓ → ContDiff ℝ 2 h → ∀ s : Pt N,
      ckNorm 1 ℓ + ckNorm 2 h + ‖s - P₀.s‖ < ε →
      ∀ P : Primitives N, P.Standing →
        (∀ θ ∈ simplex N, P.lam θ = Real.exp (ℓ θ) * P₀.lam θ) →
        (∀ θ ∈ simplex N, P.g θ = Real.exp (h θ) * P₀.g θ /
          ∫ θ' in simplex N, Real.exp (h θ') * P₀.g θ' ∂(volH N)) →
        P.s = s → prop P

/-- Definition 8: `C ⊆ Γ_i` is a `≻_i`-upper set (within `Γ_i`). -/
def IsUpperSetIn {N : ℕ} (q : Pt N) (i : Fin N) (C : Set (Pt N)) : Prop :=
  C ⊆ region q i ∧ ∀ θ ∈ C, ∀ θ' ∈ region q i, closerTo i θ' θ → θ' ∈ C

/-- `α = m + σ`: `m` on `Γ`, `σ` on `∂Γ`. -/
noncomputable def alphaMeasure (N : ℕ) : Measure (Pt N) :=
  (volH N).restrict (simplex N) + (surf N).restrict (relBoundary N)

/-- Definition 8: upper-set slack (BUS) with the pure options `q`. -/
def HasUpperSetSlack {N : ℕ} (P : Primitives N) (q : Pt N) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ i, ∀ C : Set (Pt N), IsClosed C → IsUpperSetIn q i C →
    η * min (alphaMeasure N C).toReal (alphaMeasure N (region q i \ C)).toReal ≤
      rentMeasure P q C

/-- Proposition 4: `x` is Pareto-efficient subject to the supply constraint (S'). -/
def IsParetoSubjectToS {N : ℕ} (G : Measure (Pt N)) (s : Pt N) (x : Pt N → Pt N) : Prop :=
  IsAllocation x ∧ SupplyOK G s x ∧
    ¬ ∃ x' : Pt N → Pt N, IsAllocation x' ∧ SupplyOK G s x' ∧
      (∀ θ ∈ simplex N, dot θ (x θ) ≤ dot θ (x' θ)) ∧
      0 < G {θ | θ ∈ simplex N ∧ dot θ (x θ) < dot θ (x' θ)}

end TargetingNoTransfers



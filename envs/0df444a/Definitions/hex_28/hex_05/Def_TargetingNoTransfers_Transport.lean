-- Prove2me | Definitions.hex_28.hex_05.Def_TargetingNoTransfers_Transport
-- name    : TargetingNoTransfers_Transport
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T22:02:14.9407+00:00
-- url     : https://prove2.me/theorems/28052911-71f2-5cd2-9cbf-dd5b8dfe4fcc
-- title:
--   Monotone transport plans (Definition 5) and the preprocessing and regionwise transport conditions of Theorem 1
-- statement:
--   1. **Monotone transport plan** (Definition 5): for $\Omega\subseteq\mathbb R^N$, a relation $\preceq$ and measures $\rho,\tau$, a finite nonnegative Borel measure $\pi$ on $\Omega\times\Omega$ concentrated on $\{(x,y):x\preceq y\}$ with $\pi(A\times\Omega)=\rho(A)$ and $\pi(\Omega\times A)=\tau(A)$ for every Borel $A\subseteq\Omega$.
--   2. **Preprocessing** for signed measures $(\tilde\mu_1,\dots,\tilde\mu_N)$: for every continuous, convex $U:\Gamma\to\mathbb R_+$, $\int_\Gamma\frac{U}{\theta^*}d\mu\le\sum_i\int_{\Gamma_i}\frac{U(\theta)}{\theta_i}d\tilde\mu_i(\theta)$.
--   3. **Regionwise transport:** for each $i$, a $\succ_i$-monotone transport plan on $\Gamma_i$ from $\tilde\mu_i^-$ to $\tilde\mu_i^+$ ($x\preceq y$ meaning $y\succ_ix$: mass moves toward $e_i$).
--   4. The right-hand side of Theorem 1: finite signed Borel measures $\tilde\mu_i$ on $\Gamma_i$ (vanishing off $\Gamma_i$) satisfying 2 and 3.
--
--   **Formalization Note** "Supported on" is read as "concentrated on"; on $\Gamma_i\times\Gamma_i$ the set $\{y\succ_ix\}$ is closed, so the readings agree. $\tilde\mu_i^\pm$ are the Jordan parts of $\tilde\mu_i$.
-- source:
--   Tokarski, Targeting Without Transfers, arXiv:2602.00487v7, Definition 5 and Theorem 1, p. 16

import Mathlib
import Definitions.hex_70.hex_1f.Def_TargetingNoTransfers_Simplex
import Definitions.hex_02.hex_db.Def_TargetingNoTransfers_Primitives
import Definitions.hex_d4.hex_31.Def_TargetingNoTransfers_PureOption
import Definitions.hex_e4.hex_55.Def_TargetingNoTransfers_RentMeasure

open MeasureTheory

namespace TargetingNoTransfers

/-!
# Monotone transport plans (Definition 5) and the conditions of Theorem 1

Tokarski, *Targeting Without Transfers*, arXiv:2602.00487v7: Definition 5 (p. 16) and the
preprocessing and regionwise transport conditions of Theorem 1 (p. 16).

**Formalization Note.**
* `IsMonotoneTransport Ω le ρ τ π`, with `le x y` meaning `x ⪯ y`: `π` is a finite Borel
  measure on `ℝ^N × ℝ^N` concentrated on `{(x, y) ∈ Ω × Ω : x ⪯ y}`, with `π(A × Ω) = ρ(A)` and
  `π(Ω × A) = τ(A)` for every Borel `A ⊆ Ω`. The paper's "supported on" is read as
  "concentrated on"; in every use (`Ω = Γ_i`, `⪯` the reverse of `≻_i`) the set is closed in
  `Ω × Ω` (on `Γ_i`, `θ_i ≥ θ⁰_i > 0`), so the two readings agree. `ρ(Ω) = τ(Ω)` follows from
  the marginal conditions (take `A = Ω`).
* `μ̃_i` "defined on `Γ_i`" is a finite signed Borel measure on `ℝ^N` whose restriction to
  `Γ_iᶜ` vanishes; `μ̃_i^±` are its Jordan parts (Mathlib `toJordanDecomposition`).
* Preprocessing quantifies over every `U : Γ → ℝ_+` continuous and convex on `Γ` (values off
  `Γ` play no role: all measures involved live on `Γ`).
* Regionwise transport: for each `i` a `≻_i`-monotone transport plan from `μ̃_i⁻` to `μ̃_i⁺`
  on `Γ_i`; `x ⪯ y` is `y ≻_i x` (mass moves toward `e_i`).
-/

/-- Definition 5: `π` is a `⪯`-monotone transport plan from `ρ` to `τ` on `Ω`
(`le x y` is `x ⪯ y`). -/
def IsMonotoneTransport {N : ℕ} (Ω : Set (Pt N)) (le : Pt N → Pt N → Prop)
    (ρ τ : Measure (Pt N)) (π : Measure (Pt N × Pt N)) : Prop :=
  IsFiniteMeasure π ∧ π {p | ¬ (p.1 ∈ Ω ∧ p.2 ∈ Ω ∧ le p.1 p.2)} = 0 ∧
    ∀ A : Set (Pt N), MeasurableSet A → A ⊆ Ω → π (A ×ˢ Ω) = ρ A ∧ π (Ω ×ˢ A) = τ A

/-- Theorem 1, condition 1 (preprocessing). -/
def Preprocessing {N : ℕ} (P : Primitives N) (q : Pt N) (μt : Fin N → SignedMeasure (Pt N)) :
    Prop :=
  ∀ U : Pt N → ℝ, ContinuousOn U (simplex N) → ConvexOn ℝ (simplex N) U →
    (∀ θ ∈ simplex N, 0 ≤ U θ) →
      sint (rentMeasure P q) (fun θ => U θ / thetaStar q θ) ≤
        ∑ i, sint (μt i) (fun θ => U θ / θ i)

/-- Theorem 1, condition 2 (regionwise transport). -/
def RegionwiseTransport {N : ℕ} (q : Pt N) (μt : Fin N → SignedMeasure (Pt N)) : Prop :=
  ∀ i, ∃ π : Measure (Pt N × Pt N),
    IsMonotoneTransport (region q i) (fun x y => closerTo i y x)
      (μt i).toJordanDecomposition.negPart (μt i).toJordanDecomposition.posPart π

/-- The right-hand side of Theorem 1: finite signed Borel measures `μ̃_i` on `Γ_i` satisfying
preprocessing and regionwise transport. -/
def PreprocTransport {N : ℕ} (P : Primitives N) (q : Pt N) : Prop :=
  ∃ μt : Fin N → SignedMeasure (Pt N),
    (∀ i, (μt i).restrict (region q i)ᶜ = 0) ∧ Preprocessing P q μt ∧ RegionwiseTransport q μt

end TargetingNoTransfers



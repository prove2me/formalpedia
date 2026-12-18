-- Prove2me | Definitions.hex_31.hex_a6.Def_ScreeningFrontiers_Bundling
-- name    : ScreeningFrontiers_Bundling
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:59:44.671942+00:00
-- url     : https://prove2.me/theorems/31a68992-d6b5-5094-b616-e63fa30d0354
-- title:
--   Bundles, multidimensional bundle values, pure bundling and stochastic ratio-monotonicity (§5.1)
-- statement:
--   Bundles are indicators $b:\mathrm{Fin}\,n\to\mathrm{Bool}$ ($\emptyset=\bot$, grand bundle $\bar b=\top$). A type is a vector $v=(v_b)_b$; a stochastic mechanism assigns a probability vector over bundles and a payment, IC and IR on a type space $K$; its objective is $E[\Lambda(v_{\bar b})(a(v)\cdot v-p(v))+p(v)]$, where $\Lambda(v_{\bar b})=E[\lambda\mid v]=E[\lambda\mid v_{\bar b}]$. Pure bundling at price $p$ sells $\bar b$ at $p$. The value law is that of $t\cdot r$ with $t=v_{\bar b}\sim\rho$ and the ratio vector $r=v/v_{\bar b}$ drawn from $\kappa(t)$; stochastic ratio-monotonicity says $\kappa(t)$ increases in the usual multivariate stochastic order. Also: the set of optimal grand-bundle prices in $[\underline t,\overline t]$ and the strong set order.
-- source:
--   Frank Yang, Screening Frontiers, arXiv:2602.20087v2, Section 5.1, pp. 28–31; proof of Corollary 3, pp. 71–72

import Mathlib
import Definitions.hex_e4.hex_4d.Def_ScreeningFrontiers_Mechanisms

open MeasureTheory Set ProbabilityTheory

namespace ScreeningFrontiers

/-- Bundles of `n` goods (arXiv:2602.20087v2, Section 5.1, p. 28): a bundle `b ∈ 2^G` is encoded
by its indicator `Fin n → Bool`; set inclusion is the pointwise order, `∅ = ⊥` and the grand
bundle `b̄ = ⊤`. -/
abbrev Bundle (n : ℕ) : Type := Fin n → Bool

/-- A vector of bundle values `v = (v_b)_{b ∈ 2^G}` (the multidimensional type of Section 5.1). -/
abbrev BundleValues (n : ℕ) : Type := Bundle n → ℝ

/-- A stochastic bundling mechanism on value vectors (arXiv:2602.20087v2, p. 31): a lottery
`alloc w` over bundles, encoded as a probability vector `Bundle n → ℝ`, and a payment. -/
structure BundleMech (n : ℕ) where
  /-- the lottery over bundles assigned to the reported value vector -/
  alloc : BundleValues n → (Bundle n → ℝ)
  /-- the payment -/
  pay : BundleValues n → ℝ

variable {n : ℕ}

/-- Expected value `a · w = ∑_b a_b w_b` of the lottery `a` for the value vector `w`. -/
def bundleUtil (w : BundleValues n) (a : Bundle n → ℝ) : ℝ := ∑ b, a b * w b

/-- A feasible stochastic mechanism on the type space `K`: measurable, assigns a lottery
(probability vector) to every type in `K`, IC and IR on `K`, with integrable value and payment
under the type distribution `γ`. -/
def BundleFeasible (K : Set (BundleValues n)) (γ : Measure (BundleValues n)) (m : BundleMech n) :
    Prop :=
  Measurable m.alloc ∧ Measurable m.pay ∧ (∀ w ∈ K, m.alloc w ∈ stdSimplex ℝ (Bundle n)) ∧
    (∀ w ∈ K, ∀ w' ∈ K, bundleUtil w (m.alloc w') - m.pay w' ≤ bundleUtil w (m.alloc w) - m.pay w) ∧
    (∀ w ∈ K, 0 ≤ bundleUtil w (m.alloc w) - m.pay w) ∧
    Integrable (fun w => bundleUtil w (m.alloc w)) γ ∧ Integrable m.pay γ

/-- The objective `E[λ (a(v)·v − p(v)) + p(v)] = E[E[λ | v^b̄](a(v)·v − p(v)) + p(v)]` when the
conditional welfare weight given `v` is the function `Λ` of the grand-bundle value `v^b̄`
(arXiv:2602.20087v2, Corollary 3, p. 31, and its proof, p. 71). -/
noncomputable def bundleObjective (γ : Measure (BundleValues n)) (Λ : ℝ → ℝ) (m : BundleMech n) :
    ℝ :=
  ∫ w, (Λ (w ⊤) * (bundleUtil w (m.alloc w) - m.pay w) + m.pay w) ∂γ

/-- Optimality among all feasible stochastic mechanisms on the type space `K`. -/
def IsOptimalBundleMech (K : Set (BundleValues n)) (γ : Measure (BundleValues n)) (Λ : ℝ → ℝ)
    (m : BundleMech n) : Prop :=
  BundleFeasible K γ m ∧ ∀ m', BundleFeasible K γ m' → bundleObjective γ Λ m' ≤ bundleObjective γ Λ m

/-- Pure bundling at price `p`: the grand bundle `⊤` is sold at price `p`, and types who do not buy
get the empty bundle `⊥` for free. -/
noncomputable def pureBundling (p : ℝ) : BundleMech n where
  alloc w := if p ≤ w ⊤ then Pi.single ⊤ 1 else Pi.single ⊥ 1
  pay w := if p ≤ w ⊤ then p else 0

/-- The usual (multivariate first-order) stochastic order on value vectors:
`E_a[h] ≤ E_b[h]` for every bounded measurable coordinatewise nondecreasing `h`. -/
def VecStochLE (a b : Measure (BundleValues n)) : Prop :=
  ∀ h : BundleValues n → ℝ, Measurable h → (∃ C, ∀ x, |h x| ≤ C) → Monotone h →
    ∫ x, h x ∂a ≤ ∫ x, h x ∂b

/-- Admissible ratio vectors `r = v / v^b̄` (Section 5.1, p. 29: values are monotone in the bundle
and the empty bundle is worth `0`): `r_⊤ = 1`, `r_⊥ = 0`, `r ≥ 0`, and `r` monotone in `b`. -/
def IsRatioVector (r : BundleValues n) : Prop :=
  r ⊤ = 1 ∧ r ⊥ = 0 ∧ (∀ b, 0 ≤ r b) ∧ Monotone r

/-- The joint law of the bundle-value vector `v = t · r` when the grand-bundle value `t = v^b̄` has
law `ρ` and, given `t`, the ratio vector `r = v / v^b̄` has law `κ t`. -/
noncomputable def bundleLaw (ρ : Measure ℝ) (κ : Kernel ℝ (BundleValues n)) :
    Measure (BundleValues n) :=
  (ρ ⊗ₘ κ).map (fun z => z.1 • z.2)

/-- Stochastic ratio-monotonicity (arXiv:2602.20087v2, p. 31): `(1/v^b̄)·v` is stochastically
nondecreasing in `v^b̄`, i.e. the conditional laws `κ t` of the ratio vector increase in the usual
stochastic order as the grand-bundle value `t` increases over `[t̲, t̄]`. -/
def StochRatioMonotone (tl th : ℝ) (κ : Kernel ℝ (BundleValues n)) : Prop :=
  ∀ t ∈ Icc tl th, ∀ t' ∈ Icc tl th, t ≤ t' → VecStochLE (κ t) (κ t')

/-- The set of grand-bundle prices `p ∈ [t̲, t̄]` at which pure bundling is optimal among all
stochastic mechanisms. -/
def optimalBundlePrices (tl th : ℝ) (K : Set (BundleValues n)) (γ : Measure (BundleValues n))
    (Λ : ℝ → ℝ) : Set ℝ :=
  {p ∈ Icc tl th | IsOptimalBundleMech K γ Λ (pureBundling p)}

/-- The strong set order `A ≤ss B`: for `a ∈ A`, `b ∈ B`, `min a b ∈ A` and `max a b ∈ B`. -/
def StrongSetLE (A B : Set ℝ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, min a b ∈ A ∧ max a b ∈ B

end ScreeningFrontiers



-- Prove2me | Definitions.hex_e9.hex_c2.Def_SampQueryLB_LSISampling_HiddenCap
-- name    : SampQueryLB_LSISampling_HiddenCap
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T15:26:47.973169+00:00
-- url     : https://prove2.me/theorems/e9c23fe9-c8ed-58d4-ba6e-28389bb99b7e
-- title:
--   §8.1–§8.3 — the capped hinge $h_t$, the hidden-cap family $V_u$, $\pi_u$, the latitude law $q_d$, $p_d$, $R_t$, the cap test $T_u$
-- statement:
--   **Setting (§8.1).** Fix $\eta=10^{-3}$, a nonnegative even mollifier $\varrho\in C_c^\infty((-1,1))$ with $\int\varrho=1$, and a radial cutoff $\chi\in C_c^\infty(\mathbb R)$ with $0\le\chi\le1$, $\operatorname{supp}\chi\subset(\frac12,\frac65)$ and $\chi=1$ on $[\frac7{10},\frac{19}{20}]$. For $t\ge4$ let $w=\eta/t$, $\varrho_w(v)=\frac1w\varrho(\frac vw)$, and let the **capped hinge** be $h_t=\hat h_t*\varrho_w$, where $\hat h_t(s)=2t\big((|s|-t)_+-(|s|-3t)_+\big)$. Let $B(x)=\frac34\|x\|^2$ and $\gamma_0=N(0,\frac23I_d)$. For a unit vector $u\in S^{d-1}$ the **latitude** is $s_u(x)=\sqrt d\,\frac{u\cdot x}{\|x\|}$ for $x\ne0$, $s_u(0)=0$, and the **hidden-cap potential** is
--   $$V_u(x)=B(x)-\chi\Big(\frac{\|x\|}{\sqrt d}\Big)h_t(s_u(x)),$$
--   with normalizer $Z_u=\int e^{\chi(\|x\|/\sqrt d)\,h_t(s_u(x))}\gamma_0(dx)$ and law $\pi_u(dx)=Z_u^{-1}e^{\chi(\|x\|/\sqrt d)\,h_t(s_u(x))}\gamma_0(dx)$, the target of $V_u$. The tail of the latitude under $\gamma_0$ is $p_d(a)=\gamma_0(|s_u|\ge a)$, and $R_t=\frac1{p_d(t)\,t^2}$. Throughout §8 the source assumes $t\ge4$ and $d\ge Dt^4$ for a sufficiently large universal constant $D$; constants may depend on $\varrho$ and $\chi$, but not on $d$, $t$ or $u$.
--
--   This file defines these objects, with the mollifier $\varrho$ and the cutoff $\chi$ as arguments constrained by the predicates `IsMollifier` and `IsRadialCutoff`, together with:
--
--   1. the standard Gaussian density $\varphi(s)=(2\pi)^{-1/2}e^{-s^2/2}$ and the density of the latitude under $\gamma_0$,
--   $$q_d(s)=\frac{\Gamma(d/2)}{\sqrt{\pi d}\,\Gamma((d-1)/2)}\Big(1-\frac{s^2}{d}\Big)^{(d-3)/2}\quad(|s|<\sqrt d),\qquad q_d(s)=0\ \text{otherwise};$$
--   2. the angular normalizers $Z_\beta=\int_{\mathbb R}e^{\beta h_t(s)}q_d(s)\,ds$ for $\beta\in[0,1]$ (Lemma 8.6);
--   3. the acceptance region of the **cap test** (Definition 8.7), $T_u=\{x\in\mathbb R^d:|s_u(x)|\ge t\}$;
--   4. the total variation distance $\mathrm{TV}(\mu,\nu)=\sup_B|\mu(B)-\nu(B)|$ over measurable $B$ (§2.2);
--   5. $\mathrm{LSI}(\alpha)$ for a probability measure carried by a closed ball, with the Euclidean gradient and test functions smooth up to the boundary (used for $\pi_u(\cdot\mid B_R)$ in Lemma 8.12).
--
--   The family $\{V_u\}$ is the hard instance behind the $\Omega(\kappa)$ lower bound for log-Sobolev sampling (Theorem 9): the oracle of $V_u$ answers like that of the known quadratic $B$ except in two antipodal caps of $\gamma_0$-mass of order $e^{-t^2/2}/t$, while $\pi_u$ puts constant mass there.
--
--   **Formalization Note.** $\gamma_0$ is defined as the Gibbs law of $B$, with density proportional to $e^{-\frac34\|x\|^2}=e^{-\|x\|^2/(2\cdot\frac23)}$, which is $N(0,\frac23I_d)$. The hidden direction is any point $u$ of $\mathbb R^d$; statements add $\|u\|=1$. $p_d(a)$ is `capTail d u a` $=\gamma_0(|s_u|\ge a)$, written with its direction; by Lemma 8.5 it does not depend on the unit vector $u$. "$\varrho\in C_c^\infty((-1,1))$" and "$\operatorname{supp}\chi\subset(\frac12,\frac65)$" are stated with the closed support (`tsupport`) contained in the open interval. Functions smooth up to the boundary of a closed ball are the restrictions of functions in $C^\infty(\mathbb R^d)$, so `SatisfiesLSISmooth` quantifies over all $f\in C^\infty(\mathbb R^d)$. The real exponent in $q_d$ is `Real.rpow`, used only on a positive base.
-- source:
--   Zhou, Suzuki, Towards the Query Complexity of Sampling under Strong Log-Concavity and Log-Sobolev Inequalities, arXiv:2611.05813 (held version dated November 3, 2026, sha256 966f8fc0…184c), p. 67–72 (PDF p. 70–75): Definition 8.1, Definition 8.3 with (83)–(84), the paragraph "The law of the latitude under γ0" and Lemma 8.5 (p. 70), Lemma 8.6 ($Z_\beta$), Definition 8.7; Lemma 8.12 (p. 74) for the inequality on a ball

import Mathlib
import Definitions.hex_83.hex_a6.Def_LogConcaveQuery
import Definitions.hex_1a.hex_c0.Def_SampQueryLB_LSISampling_Inequalities

/-!
# The hidden-cap family (§8.1–§8.3)

Zhou, Suzuki, *Towards the Query Complexity of Sampling under Strong Log-Concavity and
Log-Sobolev Inequalities*, arXiv:2611.05813 (held version dated November 3, 2026),
p. 67–73: Definition 8.1 (capped hinge), Definition 8.3 (hidden-cap family), the latitude law
`q_d`, `p_d` and the resistance `R_t` (p. 70), the normalizers `Z_β` (Lemma 8.6), Definition 8.7
(cap test), and the functional inequalities on a ball used in Lemma 8.12.

Conventions.
* The mollifier `ϱ` and the radial cutoff `χ` are fixed in the source; here they are arguments,
  constrained by `IsMollifier ϱ` and `IsRadialCutoff χ`.
* The hidden direction `u` is a point of `ℝ^d`; the source takes `u ∈ S^{d-1}`, i.e. `‖u‖ = 1`.
* `γ_0 = N(0, (2/3) I_d)` is defined as the Gibbs law of `B(x) = (3/4)‖x‖²`, whose density is
  proportional to `exp(-‖x‖² / (2 · 2/3))`.
* `p_d(a) = γ_0(|s_u| ≥ a)` is written with its direction `u` (`capTail d u a`); by Lemma 8.5 it
  does not depend on the unit vector `u`.
-/

namespace SampQueryLB.LSISampling

open MeasureTheory OAI.LogConcaveSampling
open scoped ENNReal ContDiff RealInnerProductSpace

noncomputable section

/-- `η := 10⁻³` (Definition 8.1). -/
def eta : ℝ := 1 / 1000

/-- The mollifier of Definition 8.1: a nonnegative even function `ϱ ∈ C_c^∞((-1, 1))` with
`∫ ϱ = 1`. -/
structure IsMollifier (ϱ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ϱ
  nonneg : ∀ v, 0 ≤ ϱ v
  even : ∀ v, ϱ (-v) = ϱ v
  support : tsupport ϱ ⊆ Set.Ioo (-1) 1
  integral : ∫ v, ϱ v = 1

/-- The radial cutoff of Definition 8.3: `χ ∈ C_c^∞(ℝ)` with `0 ≤ χ ≤ 1`,
`supp χ ⊂ (1/2, 6/5)` and `χ = 1` on `[7/10, 19/20]`. -/
structure IsRadialCutoff (χ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  range : ∀ r, 0 ≤ χ r ∧ χ r ≤ 1
  support : tsupport χ ⊆ Set.Ioo (1 / 2) (6 / 5)
  one : ∀ r ∈ Set.Icc (7 / 10 : ℝ) (19 / 20), χ r = 1

/-- The smoothing width `w := η / t`. -/
def capWidth (t : ℝ) : ℝ := eta / t

/-- The sharp hinge `ĥ_t(s) = 2t((|s| − t)₊ − (|s| − 3t)₊)`. -/
def sharpHinge (t s : ℝ) : ℝ := 2 * t * (max (|s| - t) 0 - max (|s| - 3 * t) 0)

/-- The capped hinge `h_t = ĥ_t ∗ ϱ_w`, with `ϱ_w(v) = (1/w) ϱ(v/w)` and `w = η/t`. -/
def hinge (ϱ : ℝ → ℝ) (t s : ℝ) : ℝ :=
  ∫ v, sharpHinge t (s - v) * (1 / capWidth t * ϱ (v / capWidth t))

/-- The base potential `B(x) = (3/4)‖x‖²`. -/
def baseB (d : ℕ) (x : Point d) : ℝ := 3 / 4 * ‖x‖ ^ 2

/-- `γ_0 = N(0, (2/3) I_d)`, the target of `B`. -/
def gamma0 (d : ℕ) : Measure (Point d) := gibbs (baseB d)

/-- The latitude `s_u(x) = √d (u · x)/‖x‖` for `x ≠ 0`, and `s_u(0) = 0`. -/
def lat (d : ℕ) (u x : Point d) : ℝ :=
  if x = 0 then 0 else Real.sqrt d * ⟪u, x⟫ / ‖x‖

/-- The perturbation `χ(‖x‖/√d) h_t(s_u(x))`. -/
def capBump (ϱ χ : ℝ → ℝ) (d : ℕ) (t : ℝ) (u x : Point d) : ℝ :=
  χ (‖x‖ / Real.sqrt d) * hinge ϱ t (lat d u x)

/-- The hidden-cap potential (83): `V_u(x) = B(x) − χ(‖x‖/√d) h_t(s_u(x))`. -/
def capV (ϱ χ : ℝ → ℝ) (d : ℕ) (t : ℝ) (u x : Point d) : ℝ :=
  baseB d x - capBump ϱ χ d t u x

/-- The normalizer (84): `Z_u = ∫ exp(χ(‖x‖/√d) h_t(s_u(x))) γ_0(dx)`. -/
def capZ (ϱ χ : ℝ → ℝ) (d : ℕ) (t : ℝ) (u : Point d) : ℝ :=
  ∫ x, Real.exp (capBump ϱ χ d t u x) ∂gamma0 d

/-- The law (84): `π_u(dx) = exp(χ(‖x‖/√d) h_t(s_u(x))) / Z_u · γ_0(dx)`. -/
def capPi (ϱ χ : ℝ → ℝ) (d : ℕ) (t : ℝ) (u : Point d) : Measure (Point d) :=
  (gamma0 d).withDensity
    (fun x => ENNReal.ofReal (Real.exp (capBump ϱ χ d t u x) / capZ ϱ χ d t u))

/-- The standard Gaussian density `φ(s) = (2π)^{-1/2} e^{-s²/2}`. -/
def phi (s : ℝ) : ℝ := Real.exp (-s ^ 2 / 2) / Real.sqrt (2 * Real.pi)

/-- The density of the latitude under `γ_0` (Lemma 8.5):
`q_d(s) = Γ(d/2) / (√(πd) Γ((d−1)/2)) · (1 − s²/d)^{(d−3)/2}` for `|s| < √d`, and `0` otherwise. -/
def latDensity (d : ℕ) (s : ℝ) : ℝ :=
  if |s| < Real.sqrt d then
    Real.Gamma ((d : ℝ) / 2) / (Real.sqrt (Real.pi * d) * Real.Gamma (((d : ℝ) - 1) / 2)) *
      (1 - s ^ 2 / d) ^ (((d : ℝ) - 3) / 2)
  else 0

/-- The tail of the latitude: `p_d(a) = γ_0(|s_u| ≥ a)`. -/
def capTail (d : ℕ) (u : Point d) (a : ℝ) : ℝ :=
  (gamma0 d).real {x | a ≤ |lat d u x|}

/-- The resistance of the caps: `R_t = 1 / (p_d(t) t²)`. -/
def resistance (d : ℕ) (u : Point d) (t : ℝ) : ℝ := 1 / (capTail d u t * t ^ 2)

/-- The angular normalizer of Lemma 8.6: `Z_β = ∫ exp(β h_t(s)) q_d(s) ds`. -/
def angZ (ϱ : ℝ → ℝ) (d : ℕ) (t β : ℝ) : ℝ :=
  ∫ s, Real.exp (β * hinge ϱ t s) * latDensity d s

/-- The acceptance region of the cap test (Definition 8.7): `T_u = {x : |s_u(x)| ≥ t}`. -/
def capSet (d : ℕ) (t : ℝ) (u : Point d) : Set (Point d) := {x | t ≤ |lat d u x|}

/-- The total variation distance `TV(μ, ν) = sup_B |μ(B) − ν(B)|` over measurable `B` (§2.2). -/
def tvDist {E : Type*} [MeasurableSpace E] (μ ν : Measure E) : ℝ :=
  ⨆ s : {s : Set E // MeasurableSet s}, |μ.real s.1 - ν.real s.1|

/-- `LSI(α)` for a probability measure carried by a closed ball, with the Euclidean gradient
energy: the test functions are the functions smooth up to the boundary, i.e. the restrictions of
functions in `C^∞(ℝ^d)` (no support condition). -/
def SatisfiesLSISmooth {d : ℕ} (μ : Measure (Point d)) (α : ℝ) : Prop :=
  ∀ f : Point d → ℝ, ContDiff ℝ ∞ f → ent μ (fun x => f x ^ 2) ≤ 2 / α * energy μ f

end

end SampQueryLB.LSISampling



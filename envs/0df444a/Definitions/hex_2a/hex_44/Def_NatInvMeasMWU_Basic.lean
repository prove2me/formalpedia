-- Prove2me | Definitions.hex_2a.hex_44.Def_NatInvMeasMWU_Basic
-- name    : NatInvMeasMWU_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:08:49.537755+00:00
-- url     : https://prove2.me/theorems/2a441914-9018-524c-a5f2-725c38c14ab5
-- title:
--   ω-limit sets, time averages and attracting periodic orbits
-- statement:
--   For a self-map $f$ of a topological space $X$ and $x\in X$: the $\omega$-limit set $\omega(x,f)=\bigcap_{m}\overline{\{f^k(x):k>m\}}$ (Mathlib `omegaLimit` along `atTop`); the averages $\hat O_m(x)=\frac1m\sum_{k=0}^{m-1}O(f^k(x))$ of equation (7) and the predicate "$\hat O(x)=\lim_m \hat O_m(x)$ exists and equals $L$"; an attracting fixed point $z$ of $g$ ($g(z)=z$ and an open $U\ni z$ with $g(U)\subseteq U$ and $g^m(y)\to z$ for all $y\in U$); a point $z$ on an attracting periodic orbit of period $n>0$ ($z$ an attracting fixed point of $f^n$; $n$ need not be minimal); the orbit $\{z,\dots,f^{n-1}(z)\}$; and "the trajectory of $x$ is attracted to that orbit" ($f^k(x)$ eventually enters every neighbourhood of the orbit).
-- source:
--   arXiv:2607.21805v1, Section 2, p. 2 (PDF 3) and equation (7), p. 6 (PDF 7)

import Mathlib

set_option autoImplicit false

open Filter Topology

namespace NatInvMeasMWU

/-- The ω-limit set `ω(x, f) = ⋂_{m ∈ ℕ} closure {f^k(x) : k > m}` of a point `x` under a
self-map `f` (Bielawski–Chotibut–Falniowski–Misiurewicz–Piliouras, arXiv:2607.21805v1,
Section 2, p. 2 (PDF 3)). This is Mathlib's `omegaLimit` of the singleton `{x}` along `atTop`
for the iterates `n ↦ f^[n]`: the intersection over all tails `{f^k x : k ≥ m}` of their closures,
which is the same set as the paper's intersection over `k > m`. -/
def omegaLim {X : Type*} [TopologicalSpace X] (f : X → X) (x : X) : Set X :=
  omegaLimit atTop (fun n : ℕ => f^[n]) {x}

/-- The average of the first `m` observations, `Ô_m(x) = (1/m) ∑_{k=0}^{m-1} O(f^k(x))`
(equation (7), p. 6 (PDF 7)). The paper uses it for `m > 0`; at `m = 0` the Lean value is `0`,
which no statement below uses except through limits `m → ∞`. -/
noncomputable def timeAvg {X : Type*} (f : X → X) (O : X → ℝ) (m : ℕ) (x : X) : ℝ :=
  (m : ℝ)⁻¹ * ∑ k ∈ Finset.range m, O (f^[k] x)

/-- `HasTimeAvg f O x L`: the time-averaged observation `Ô(x) = lim_{m→∞} Ô_m(x)` exists and
equals `L` (p. 6 (PDF 7), "when the appropriate limit exists"). Existence of the limit is part of
the predicate, so no junk value of a limit operator is ever used. -/
def HasTimeAvg {X : Type*} (f : X → X) (O : X → ℝ) (x : X) (L : ℝ) : Prop :=
  Tendsto (fun m : ℕ => timeAvg f O m x) atTop (𝓝 L)

/-- An attracting fixed point `z` of `g` (Section 2, p. 2 (PDF 3)): `g z = z` and there is an open
neighbourhood `U` of `z` with `g(U) ⊆ U` such that `g^m(y) → z` for every `y ∈ U`. -/
def IsAttractingFixedPt {X : Type*} [TopologicalSpace X] (g : X → X) (z : X) : Prop :=
  g z = z ∧ ∃ U : Set X, IsOpen U ∧ z ∈ U ∧ Set.MapsTo g U U ∧
    ∀ y ∈ U, Tendsto (fun m : ℕ => g^[m] y) atTop (𝓝 z)

/-- `z` lies on an attracting periodic orbit of period `n` (Section 2, p. 2 (PDF 3)): `n > 0` and
`z` is an attracting fixed point of `f^n` (in particular `f^n(z) = z`). As in the paper, `n` need
not be the minimal period. -/
def IsAttractingPeriodicPt {X : Type*} [TopologicalSpace X] (f : X → X) (n : ℕ) (z : X) : Prop :=
  0 < n ∧ IsAttractingFixedPt (f^[n]) z

/-- The periodic orbit `{z, f(z), …, f^{n-1}(z)}` of a point `z` with `f^n(z) = z`. -/
def periodicOrbit {X : Type*} (f : X → X) (n : ℕ) (z : X) : Set X :=
  {y | ∃ j < n, f^[j] z = y}

/-- The trajectory of `x` is attracted to the periodic orbit of `z` (p. 7 (PDF 8)): the iterates
`f^k(x)` eventually enter every neighbourhood of the orbit `{z, …, f^{n-1}(z)}`; for a metric
space this is `dist(f^k(x), orbit) → 0`. -/
def AttractedTo {X : Type*} [TopologicalSpace X] (f : X → X) (n : ℕ) (z x : X) : Prop :=
  Tendsto (fun k : ℕ => f^[k] x) atTop (𝓝ˢ (periodicOrbit f n z))

end NatInvMeasMWU



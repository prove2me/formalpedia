-- Prove2me | Definitions.hex_3e.hex_bb.Def_EthierKurtz_K2grid
-- name    : EthierKurtz_K2grid
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T19:13:01.61393+00:00
-- url     : https://prove2.me/theorems/3ebbfa3b-95e4-4df2-89c4-75653200dc4c
-- title:
--   Grid notation for the localized generator identity
-- statement:
--   Notation for the grid-based Taylor expansion used in the localized generator identity (Ethier–Kurtz, *Markov Processes*, Theorem 7.4.1).
--
--   1. **Grid points.** For times $s\le t$ and $N\ge1$, set $g_k = s + k\,\frac{t-s}{N}$, $k=0,1,\dots$ (`gp s t N k`).
--   2. **Stopped path.** For a path $x:[0,\infty)\to\beta$ and $\theta\in[0,\infty]$, write $x^{\theta}(u) = x(u\wedge\theta)$ (`stp x θ u`).
--   3. **Partial derivatives.** For $f:\mathbb R^d\to\mathbb R$, $\partial_i f(z)=Df(z)e_i$ (`pd f i z`) and $\partial_{ij} f(z)=D\big(y\mapsto Df(y)e_j\big)(z)e_i$ (`pd2 f i j z`).
--   4. **Grid increments** of stopped paths over $[g_k,g_{k+1}]$:
--      - $\Delta Z_k = x^\theta(g_{k+1})-x^\theta(g_k)$ (`dZ`);
--      - $\Delta B_k^i$ and $\Delta A_k^{ij}$, the increments of coordinates of paths $y$ and $\alpha$ (`dB`, `dA`);
--      - $\Delta I^{b,i}_k$ and $\Delta I^{a,ij}_k$, the increments of the stopped integrals $u\mapsto\int_0^u b_i(x(v))\,dv$ and $u\mapsto\int_0^u a_{ij}(x(v))\,dv$ (`dIB`, `dIA`).
--   5. **Martingale part of the Taylor sum.**
--   $$
--   \mathrm{martK}_k=\sum_i \partial_i f(x^\theta(g_k))\,(\Delta Z^i_k-\Delta B^i_k)+\tfrac12\sum_{i,j}\partial_{ij}f(x^\theta(g_k))\big((\Delta Z^i_k-\Delta B^i_k)(\Delta Z^j_k-\Delta B^j_k)-\Delta A^{ij}_k\big),
--   $$
--   together with $\beta_k=\sum_i|\Delta B^i_k|$ (`betaK`).
--   6. **Error functions.** `k2base` and `k2err` are the explicit real error expressions of the single-space estimate. They are polynomial in the moduli $\omega_1,\omega_2$, the oscillation level $\varepsilon$, the discrepancy level $\iota$, the expected jump sizes, and $1/N$. `k2err` adds $\big(TG+2(2C_0+TG)\big)(p_{\rm disc}+p_{\rm osc})$ to `k2base`.
--
--   These definitions serve as shared notation for the child lemmas of the localized generator limit.
-- source:
--   Ethier & Kurtz, Markov Processes: Characterization and Convergence (1986), Ch. 7, Theorem 4.1 (proof), Taylor expansion on a time grid

import Mathlib

set_option autoImplicit true

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.K2aux

section K2grid
variable {d : ℕ}

/-- grid points -/
noncomputable def gp (s t : ℝ≥0) (N k : ℕ) : ℝ≥0 := s + (k : ℝ≥0) * ((t - s) / N)


/-- a path stopped at `θ` -/
noncomputable def stp {β : Type*} (x : ℝ≥0 → β) (θ : WithTop ℝ≥0) (u : ℝ≥0) : β :=
  x (min (u : WithTop ℝ≥0) θ).untopA


noncomputable def pd (f : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d)
    (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ f z (EuclideanSpace.single i 1)


noncomputable def pd2 (f : EuclideanSpace ℝ (Fin d) → ℝ) (i j : Fin d)
    (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single j 1)) z (EuclideanSpace.single i 1)


/-- grid increments of a stopped path -/
noncomputable def dZ (x : ℝ≥0 → EuclideanSpace ℝ (Fin d)) (θ : WithTop ℝ≥0) (s t : ℝ≥0)
    (N k : ℕ) : EuclideanSpace ℝ (Fin d) :=
  stp x θ (gp s t N (k + 1)) - stp x θ (gp s t N k)


noncomputable def dIB (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : ℝ≥0 → EuclideanSpace ℝ (Fin d)) (θ : WithTop ℝ≥0) (s t : ℝ≥0) (N k : ℕ) (i : Fin d) : ℝ :=
  stp (fun u : ℝ≥0 => ∫ v in (0 : ℝ)..(u : ℝ), b (x v.toNNReal) i) θ (gp s t N (k + 1)) -
    stp (fun u : ℝ≥0 => ∫ v in (0 : ℝ)..(u : ℝ), b (x v.toNNReal) i) θ (gp s t N k)


noncomputable def dIA (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : ℝ≥0 → EuclideanSpace ℝ (Fin d)) (θ : WithTop ℝ≥0) (s t : ℝ≥0) (N k : ℕ)
    (i j : Fin d) : ℝ :=
  stp (fun u : ℝ≥0 => ∫ v in (0 : ℝ)..(u : ℝ), a (x v.toNNReal) i j) θ (gp s t N (k + 1)) -
    stp (fun u : ℝ≥0 => ∫ v in (0 : ℝ)..(u : ℝ), a (x v.toNNReal) i j) θ (gp s t N k)


noncomputable def dB (y : ℝ≥0 → EuclideanSpace ℝ (Fin d)) (θ : WithTop ℝ≥0) (s t : ℝ≥0)
    (N k : ℕ) (i : Fin d) : ℝ :=
  stp y θ (gp s t N (k + 1)) i - stp y θ (gp s t N k) i


noncomputable def dA (α : ℝ≥0 → Matrix (Fin d) (Fin d) ℝ) (θ : WithTop ℝ≥0) (s t : ℝ≥0)
    (N k : ℕ) (i j : Fin d) : ℝ :=
  stp α θ (gp s t N (k + 1)) i j - stp α θ (gp s t N k) i j


noncomputable def martK (f : EuclideanSpace ℝ (Fin d) → ℝ) (x y : ℝ≥0 → EuclideanSpace ℝ (Fin d))
    (α : ℝ≥0 → Matrix (Fin d) (Fin d) ℝ) (θ : WithTop ℝ≥0) (s t : ℝ≥0) (N k : ℕ) : ℝ :=
  ∑ i, pd f i (stp x θ (gp s t N k)) * (dZ x θ s t N k i - dB y θ s t N k i) +
    (1 / 2) * ∑ i, ∑ j, pd2 f i j (stp x θ (gp s t N k)) *
      ((dZ x θ s t N k i - dB y θ s t N k i) * (dZ x θ s t N k j - dB y θ s t N k j) -
        dA α θ s t N k i j)


noncomputable def betaK (y : ℝ≥0 → EuclideanSpace ℝ (Fin d)) (θ : WithTop ℝ≥0) (s t : ℝ≥0)
    (N k : ℕ) : ℝ := ∑ i, |dB y θ s t N k i|


noncomputable def k2base (d : ℕ) (C1 C2 Cb Ca G ω1 ω2 ε r ρ T : ℝ) (N : ℕ) (ι jX jB jA : ℝ) : ℝ :=
  T * (d * ω1 * Cb + (d : ℝ) ^ 2 * Ca * ω2) + T * G * (jX / (r - ρ) ^ 2) +
    C1 * d * (2 * N * (2 * ι + jB / ι)) +
    (1 / 2) * C2 * (2 * N * ((d : ℝ) ^ 2 * ι + jA)) +
    (1 / 2) * C2 * (2 * d * ε * (d * Cb * T + 2 * N * d * (2 * ι + jB / ι)) +
      (d + 1) * ((d : ℝ) ^ 2 * (16 * N * (ι ^ 2 + jB) + 2 * Cb ^ 2 * T ^ 2 / N))) +
    ω2 * (2 * (d * Ca * T + 2 * d * ι + 2 * jA) +
      2 * d * (16 * N * (ι ^ 2 + jB) + 2 * Cb ^ 2 * T ^ 2 / N)) +
    N * (8 * C2 + (1 / 2) * C2 * d) * jX


noncomputable def k2err (d : ℕ) (C0 C1 C2 Cb Ca G ω1 ω2 ε r ρ T : ℝ) (N : ℕ)
    (ι jX jB jA pd po : ℝ) : ℝ :=
  k2base d C1 C2 Cb Ca G ω1 ω2 ε r ρ T N ι jX jB jA + (T * G + 2 * (2 * C0 + T * G)) * (pd + po)

end K2grid

end EthierKurtz.K2aux



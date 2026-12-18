-- Prove2me | Definitions.hex_b9.hex_e8.Def_NSWUGHard_MS
-- name    : NSWUGHard_MS
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T04:50:20.53118+00:00
-- url     : https://prove2.me/theorems/b9e8634f-d890-5f3f-81bc-acaa3e5a57e9
-- title:
--   Juntas, the noise operator and coordinate averaging on $\{0,\dots,q\}^R$
-- statement:
--   Auxiliary notions for the analysis of functions $f:\{0,1,\dots,q\}^R\to\mathbb R$ under the uniform measure, used in the proof of Mossel's theorem for the dictator test of the mission.
--
--   1. A function $g$ is an **$S$-junta** if $g(y)=g(z)$ whenever $y_i=z_i$ for all $i\in S$.
--   2. The **noise operator** $T_{1-\gamma}$ keeps each coordinate with probability $1-\gamma$ and re-randomizes it uniformly with probability $\gamma$:
--   $$(T_{1-\gamma}f)(y)=\sum_{z}\prod_{i=1}^{R}\Big((1-\gamma)\mathbf 1\{y_i=z_i\}+\frac{\gamma}{q+1}\Big)f(z).$$
--   3. The **coordinate average** $E_i f(y)=\frac1{q+1}\sum_{t=0}^{q} f(y_1,\dots,y_{i-1},t,y_{i+1},\dots,y_R)$.
--
--   These are the standard objects of O'Donnell, *Analysis of Boolean Functions*, Ch. 8 (general product spaces); the Efron–Stein components of $T_{1-\gamma}f$ are $(1-\gamma)^{|S|}f_S$, and $E_i f=\sum_{S\not\ni i}f_S$.
-- source:
--   O'Donnell, Analysis of Boolean Functions (2014), Ch. 8.1-8.3 (general product spaces, Efron-Stein decomposition, noise operator); used for arXiv:2605.27098v2, Theorem 2.6 (Mossel) as applied in Theorem 3.4, p. 12

import Mathlib
import Definitions.hex_a5.hex_9d.Def_NSWUGHard_EfronStein

noncomputable section
open Classical

namespace NSWUGHard.MS

/-- A function on the cube `[q]_0^R` is an `S`-junta if it depends only on the coordinates in
`S`. -/
def IsJunta {q R : ℕ} (S : Finset (Fin R)) (g : Cube q R → ℝ) : Prop :=
  ∀ y z : Cube q R, (∀ i ∈ S, y i = z i) → g y = g z

/-- The noise operator `T_{1-γ}` on `[q]_0^R` (uniform measure): every coordinate is kept with
probability `1 - γ` and re-randomized uniformly with probability `γ`,
`(T f)(y) = Σ_z Π_i ((1 - γ)·1{y_i = z_i} + γ/(q+1)) f(z)`. -/
def noiseSmooth {q R : ℕ} (γ : ℝ) (f : Cube q R → ℝ) : Cube q R → ℝ :=
  fun y => ∑ z : Cube q R,
    (∏ i : Fin R, ((1 - γ) * (if y i = z i then 1 else 0) + γ / ((q : ℝ) + 1))) * f z

/-- Averaging over the coordinate `i`: `(E_i f)(y) = E_t f(y with y_i := t)`. -/
def avgAt {q R : ℕ} (i : Fin R) (f : Cube q R → ℝ) : Cube q R → ℝ :=
  fun y => (∑ t : Fin (q + 1), f (Function.update y i t)) / ((q : ℝ) + 1)

end NSWUGHard.MS



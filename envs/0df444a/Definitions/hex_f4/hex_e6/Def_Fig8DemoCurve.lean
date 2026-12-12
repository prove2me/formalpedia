-- Prove2me | Definitions.hex_f4.hex_e6.Def_Fig8DemoCurve
-- name    : Fig8DemoCurve
-- status  : Definition
-- author  : @xuanji
-- created : 2026-12-12T19:58:09.827482+00:00
-- url     : https://prove2.me/theorems/f4e6d0ef-2d73-5329-a30a-ffbaa26d6152
-- title:
--   The figure-eight curve drawn by the n-body choreography demo
-- statement:
--   The figure-eight curve as drawn by Dan Gries' interactive n-body choreography demo (orbit "D′(3,2) - The figure-8", taken from Montaldi and Steckles' catalogue), parametrised by an angle $\theta \in [0, 2\pi)$:
--   $$\mathrm{demoCurve}(\theta) = \mathrm{demoX}(\theta) + i\,\mathrm{demoY}(\theta),$$
--   $$\mathrm{demoX}(\theta) = 1.095877906\sin\theta - 0.02527732956\sin 5\theta - 0.005849442954\sin 7\theta + 0.000420998914\sin 11\theta + 0.0001222406676\sin 13\theta,$$
--   $$\mathrm{demoY}(\theta) = 0.3372830118\sin 2\theta + 0.05571189024\sin 4\theta - 0.002990961071\sin 8\theta - 0.0008024248082\sin 10\theta + 0.00006775455765\sin 14\theta + 0.00002070102699\sin 16\theta.$$
--   The coefficients are copied verbatim from the demo's data file.
-- source:
--   Dan Gries, n-body choreography demo, https://dangries.com/rectangleworld/demos/nBody/ (data file orbit_data_min.js, orbit "D′(3,2) - The figure-8"); orbit catalogue of J. Montaldi and K. Steckles, "Classification of symmetry groups for planar n-body choreographies", Forum Math. Sigma 1 (2013) e5, https://arxiv.org/abs/1305.0470

import Mathlib

/-!
# The figure-eight as drawn by the n-body choreography demo

The figure-eight choreography in Dan Gries' interactive demo
(https://dangries.com/rectangleworld/demos/nBody/, data file `orbit_data_min.js`, orbit
"D′(3,2) - The figure-8", from J. Montaldi and K. Steckles' choreography catalogue) is drawn as a
truncated Fourier series in the angle `θ ∈ [0, 2π)`:
`x(θ) = Σ aₙ sin(nθ)` over odd `n ∈ {1,5,7,11,13}` and `y(θ) = Σ bₙ sin(nθ)` over even
`n ∈ {2,4,8,10,14,16}`, with the coefficients copied verbatim from the data file.
-/

namespace Figure8

/-- horizontal coordinate of the demo's figure-eight -/
noncomputable def demoX (θ : ℝ) : ℝ :=
  1.095877906 * Real.sin θ - 0.02527732956 * Real.sin (5 * θ) - 0.005849442954 * Real.sin (7 * θ) +
    0.000420998914 * Real.sin (11 * θ) + 0.0001222406676 * Real.sin (13 * θ)

/-- vertical coordinate of the demo's figure-eight -/
noncomputable def demoY (θ : ℝ) : ℝ :=
  0.3372830118 * Real.sin (2 * θ) + 0.05571189024 * Real.sin (4 * θ) -
    0.002990961071 * Real.sin (8 * θ) - 0.0008024248082 * Real.sin (10 * θ) +
    0.00006775455765 * Real.sin (14 * θ) + 0.00002070102699 * Real.sin (16 * θ)

/-- the demo's figure-eight curve, `θ ∈ [0, 2π)` is one period -/
noncomputable def demoCurve (θ : ℝ) : ℂ := ⟨demoX θ, demoY θ⟩

end Figure8



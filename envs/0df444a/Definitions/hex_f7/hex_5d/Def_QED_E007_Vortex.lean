-- Prove2me | Definitions.hex_f7.hex_5d.Def_QED_E007_Vortex
-- name    : QED_E007_Vortex
-- status  : Definition
-- author  : @nirsi_math
-- created : 2026-11-28T22:37:15.174304+00:00
-- url     : https://prove2.me/theorems/f75db389-6abb-50b1-8ded-3b5af6301056
-- title:
--   QED-E007: central-plaquette edges and positive non-central weights
-- statement:
--   Auxiliary predicates for the frozen-vortex reduction of QED-E007. `IsCentralPlaquetteEdge n i j` says that `{i,j}` is one of the four edges of the central plaquette of the top face or of the bottom face of the cube grid. `HasPositiveNoncentralWeights θ` says that every edge outside those two plaquettes has strictly positive Kuramoto weight $\cos(\theta_j-\theta_i)$.
-- source:
--   QED-E007, https://floration.github.io/QED/#QED-E007; auxiliary definitions for the reduction.

import Mathlib
import Definitions.hex_4d.hex_d1.Def_QED_E007
/-! QED-E007: auxiliary predicates for the frozen-vortex reduction.

These predicates isolate the two hypotheses used to turn a symmetric vortex
equilibrium into a linearly stable one:

* `IsCentralPlaquetteEdge` is the (unordered) edge of the central plaquette of
  the top or bottom face.  By symmetry, the four edges of each such plaquette
  carry phase difference `±π/2`, hence Kuramoto weight `0`.
* `HasPositiveNoncentralWeights` says that every other edge has strictly
  positive Kuramoto weight `cos (θ j - θ i)`.
-/
namespace OpenProblems.QEDE007
noncomputable section

/-- The unordered edge of the central plaquette of the face `z = h`, for `h` one of
the two horizontal faces.  The edge is listed in either orientation. -/
def IsCentralPlaquetteEdge (n : ℕ) (i j : Pt n) : Prop :=
  ∃ h : Fin (n + 1), (h = 0 ∨ h = Fin.last n) ∧
    ∃ k : Fin 4,
      (i = plaquette n h k ∧ j = plaquette n h (k + 1)) ∨
      (j = plaquette n h k ∧ i = plaquette n h (k + 1))

/-- Every edge outside the two central plaquettes has strictly positive
Kuramoto weight `cos (θ j - θ i)`. -/
def HasPositiveNoncentralWeights {n : ℕ} (θ : Pt n → ℝ) : Prop :=
  ∀ i j : Pt n, Adj i j → ¬ IsCentralPlaquetteEdge n i j → 0 < Real.cos (θ j - θ i)

end
end OpenProblems.QEDE007



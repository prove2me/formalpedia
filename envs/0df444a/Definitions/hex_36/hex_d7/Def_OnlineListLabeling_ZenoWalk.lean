-- Prove2me | Definitions.hex_36.hex_d7.Def_OnlineListLabeling_ZenoWalk
-- name    : OnlineListLabeling_ZenoWalk
-- status  : Definition
-- author  : @ajhconway
-- created : 2026-12-03T19:32:16.968788+00:00
-- url     : https://prove2.me/theorems/36d7446e-2f3c-53c0-a9f7-d7d298df9815
-- title:
--   The Zeno walk and its boundary distance
-- statement:
--   The walk starts at the center of an interval of radius $\rho>0$. A step choice may depend on all preceding fair signs. It is constrained to $[0,\delta]$. A fresh fair sign multiplies the chosen step parameter and the current distance to the nearer endpoint. The definitions include the logarithmic distance transform for the unit interval and the uniform mean of the reciprocal boundary distance over length-$i$ sign paths.
-- source:
--   Bender et al., arXiv:2203.02763v3, p. 6, §4, Zeno walk definition and interval scaling. https://arxiv.org/pdf/2203.02763v3#page=7

import Definitions.hex_ad.hex_0d.Def_OnlineListLabeling_Layouts

namespace OnlineListLabeling

abbrev Choices := (i : ℕ) → (Fin i → Bool) → ℝ

def BoundedChoices (δ : ℝ) (choose : Choices) : Prop :=
  ∀ i path, 0 ≤ choose i path ∧ choose i path ≤ δ

noncomputable def margin (center radius z : ℝ) : ℝ :=
  radius - |z - center|

def extendPath {i : ℕ} (path : Fin i → Bool) (step : Bool) : Fin (i + 1) → Bool :=
  Fin.snoc path step

noncomputable def zenoWalk (center radius : ℝ) (choose : Choices) :
    (i : ℕ) → (Fin i → Bool) → ℝ
  | 0, _ => center
  | i + 1, path =>
      let previous := fun j : Fin i => path j.castSucc
      let z := zenoWalk center radius choose i previous
      let jump := margin center radius z * choose i previous
      if path (Fin.last i) then z + jump else z - jump

noncomputable def logDistance (z : ℝ) : ℝ :=
  Real.log (1 / (1 - z))

noncomputable def inverseMarginMean (center radius : ℝ) (choose : Choices) (i : ℕ) : ℝ :=
  mean fun path : Fin i → Bool => (margin center radius (zenoWalk center radius choose i path))⁻¹

end OnlineListLabeling



-- Prove2me | solution 1 for Avram2004.Canadized.lemma2_i_decreasing
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:53:44.774483+00:00
-- url     : https://prove2.me/submissions/bcfd0288-f863-43af-9ff9-11b2a2d95091

import Theorems.hex_c6.hex_c1.Thm_Avram2004_Russian_lemma2_i_decreasing
import Mathlib
import Definitions.hex_c2.hex_e3.Def_Avram2004_Shared_IsSNLevy
import Definitions.hex_ac.hex_2e.Def_Avram2004_Shared_Standing
import Definitions.hex_73.hex_33.Def_Avram2004_Shared_scaleFun
import Definitions.hex_d7.hex_32.Def_Avram2004_Shared_tiltedScale

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
namespace Avram2004.Canadized

/-- Lemma 2 (i), p. 229: if `ψ(1) = r ≥ 0` and `q > r`, the function `f(x) = Z^{(q)}(x) - qW^{(q)}(x)` on
`[0, ∞)` decreases (strictly) and tends to `-∞`. (Used in §7 at `q = p = α + λ + r`.) -/
theorem _root_.solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevy P X) (hS : Shared.Standing P X)
    (r q : ℝ) (hr : 0 ≤ r) (hψ : Shared.psi P X 1 = r) (hq : r < q) :
    StrictAntiOn (fun x => Shared.Z P X 0 q x - q * Shared.W P X 0 q x) (Set.Ici 0) ∧
      Tendsto (fun x => Shared.Z P X 0 q x - q * Shared.W P X 0 q x) atTop atBot := by
  exact (_root_.Avram2004.Russian.lemma2_i_decreasing P X hX hS r q hr hψ hq)

end Avram2004.Canadized


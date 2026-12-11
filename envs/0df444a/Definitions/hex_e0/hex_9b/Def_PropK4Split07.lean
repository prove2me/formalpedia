-- Prove2me | Definitions.hex_e0.hex_9b.Def_PropK4Split07
-- name    : PropK4Split07
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T03:49:36.691875+00:00
-- url     : https://prove2.me/theorems/e09b4acf-4060-5427-aa81-55fbc4248304
-- title:
--   PropK4Split07
-- statement:
--   PropK4Split07 is the final chunk in the PropK4 split development, following the published chunk PropK4Split06. It completes the case_k4_strict development, importing the published Split06 predecessor plus Mathlib and the Gaussian propeller definitions.

import Mathlib
import Definitions.hex_46.hex_44.Def_GaussianPropeller
import Definitions.hex_0a.hex_25.Def_OAI_Probability_GaussianPropeller_Dual
import Definitions.hex_43.hex_d1.Def_PropK4Split06

open MeasureTheory ProbabilityTheory OAI.GaussianPropeller
open OAI.GaussianPropeller.Reduction
open scoped RealInnerProductSpace ENNReal

namespace HeilmanPropeller

theorem case_k4_strict (A : Fin 4 → Set (Space 3)) (hA : IsPartition A)
    (hpos : ∀ i, 0 < gaussian 3 (A i))
    (hcrit : ∀ i, A i =ᵐ[gaussian 3] OAI.GaussianPropeller.Reduction.closedCell (fun j => centroid (A j)) i)
    (hspan : Module.finrank ℝ (Submodule.span ℝ (Set.range fun j => centroid (A j))) = 3) :
    value A < 9 / (8 * Real.pi) := by
  by_contra hcon
  push Not at hcon
  exact PropK4Aux.aux_not_ge_le hA hpos hcrit hspan hcon

end HeilmanPropeller



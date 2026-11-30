-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.sigMat_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T08:16:00.744181+00:00
-- url     : https://prove2.me/submissions/08dbef5c-6874-443a-8372-9fb852ff0a32

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_cb.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftSubstitutionCoeffDivisible
import Theorems.hex_bf.hex_83.Thm_Formalism_MainNotions_LemmaBAlt_sigMat_eq_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable (p f : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [IsDomain O] [Algebra (WF p f) O] {k : ℕ}
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution (g : Matrix (Fin k) (Fin k) (WF p f)) (hg : IsGLW g) (s : ℤ) :
    (sigMat p f O g s)⁻¹ = sigMat p f O g⁻¹ s := by
  rw [sigMat_eq_map, sigMat_eq_map]
  apply Matrix.inv_eq_left_inv
  rw [← Matrix.map_mul, Matrix.nonsing_inv_mul g hg]
  exact Matrix.map_one _ (map_zero _) (map_one _)
end Formalism.MainNotions.LemmaBAlt

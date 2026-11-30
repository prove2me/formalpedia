-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.components_in_filtration_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:55:06.640298+00:00
-- url     : https://prove2.me/submissions/0ce4beb1-13e3-4e75-87c9-895ecc907adb

import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Definitions.hex_b9.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ComponentsInFiltrationContractionSingle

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
open Formalism.MainNotions.G.GLWeightTheory
variable {n : ℕ} {Q : Type*} [CommRing Q] (Fl : flt_Fil Q)
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution {K : Finset (Fin n) → Q} {θ : Q} {a : ℤ} (hθ : θ ∈ Fl.F a) (h : ComponentsInFiltration Fl 0 K) :
    ComponentsInFiltration Fl a (θ • K) := by
  intro J
  have := Fl.mul_mem hθ (h J)
  rw [add_zero] at this
  exact this
end Formalism.MainNotions.LemmaBAlt

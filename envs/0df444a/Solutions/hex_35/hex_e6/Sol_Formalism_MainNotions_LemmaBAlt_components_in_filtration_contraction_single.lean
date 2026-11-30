-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.components_in_filtration_contraction_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:14:32.646282+00:00
-- url     : https://prove2.me/submissions/17fdb2cf-6839-4367-9401-459708c6a930

import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Definitions.hex_b9.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ComponentsInFiltrationContractionSingle
import Theorems.hex_dc.hex_b8.Thm_Formalism_MainNotions_LemmaBAlt_exterior_sign_mem_filtration
import Theorems.hex_a2.hex_29.Thm_Formalism_MainNotions_LemmaBAlt_exterior_contraction_apply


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
theorem _root_.solution {s : ℤ} {K : Finset (Fin n) → Q} (h : ComponentsInFiltration Fl s K) (m : Fin n) : ComponentsInFiltration Fl s (exteriorContraction Q m K) := by
  intro J
  rw [exterior_contraction_apply]
  split_ifs
  · exact (Fl.F s).zero_mem
  · exact exterior_sign_mem_filtration Fl (h _) J m
end Formalism.MainNotions.LemmaBAlt

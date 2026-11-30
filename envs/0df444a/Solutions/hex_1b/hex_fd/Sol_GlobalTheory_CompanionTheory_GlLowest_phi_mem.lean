-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GlLowest.phi_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T16:02:59.72496+00:00
-- url     : https://prove2.me/submissions/08ab4aa0-4e0a-489f-b953-fc93b2bdba7b

import Definitions.hex_b8.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_EquivariantSections_EquivSection
import Definitions.hex_85.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LowDegreeAlgebraFacts
import Theorems.hex_17.hex_08.Thm_GlobalTheory_CompanionTheory_GlLowest_isRaising_nil
import Theorems.hex_1f.hex_55.Thm_GlobalTheory_CompanionTheory_GlLowest_word_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GlLowest
open PositivityTheory.RgDs PositivityTheory.RgDs.K ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M]
  {L : Fin n → Fin n → Module.End ℂ M} {Φ : M}
namespace GlobalTheory.CompanionTheory.GlLowest
theorem _root_.solution : Φ ∈ raiseSpan L Φ := word_mem (L := L) (Φ := Φ) isRaising_nil
end GlobalTheory.CompanionTheory.GlLowest

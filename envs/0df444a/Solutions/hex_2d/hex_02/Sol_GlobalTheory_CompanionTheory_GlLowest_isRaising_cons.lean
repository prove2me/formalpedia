-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GlLowest.isRaising_cons
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T16:01:32.292282+00:00
-- url     : https://prove2.me/submissions/7369b153-4a89-4f61-99b2-488d7677f5d6

import Definitions.hex_b8.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_EquivariantSections_EquivSection
import Definitions.hex_85.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LowDegreeAlgebraFacts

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
theorem _root_.solution {p : Fin n × Fin n} {r : List (Fin n × Fin n)} (hp : p.1 < p.2)
    (hr : IsRaising r) : IsRaising (p :: r) := by
  intro q hq
  rcases List.mem_cons.mp hq with h | h
  · subst h; exact hp
  · exact hr q h
end GlobalTheory.CompanionTheory.GlLowest

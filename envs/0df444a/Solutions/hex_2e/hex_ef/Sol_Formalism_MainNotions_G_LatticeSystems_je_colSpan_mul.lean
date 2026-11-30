-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.je_colSpan_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:38:07.648053+00:00
-- url     : https://prove2.me/submissions/b2a60411-efd2-45bc-9e5b-1e8cfd377dd5

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial Formalism.G0
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution {O Kf : Type} [CommRing O] [Field Kf] [Algebra O Kf] {k : ℕ}
    (g h : Matrix (Fin k) (Fin k) Kf) :
    (colSpan O h).map ((Matrix.mulVecLin g).restrictScalars O) = colSpan O (g * h) := by
  unfold colSpan
  rw [Submodule.map_span, ← Set.range_comp]
  congr 2
end Formalism.MainNotions.G.LatticeSystems

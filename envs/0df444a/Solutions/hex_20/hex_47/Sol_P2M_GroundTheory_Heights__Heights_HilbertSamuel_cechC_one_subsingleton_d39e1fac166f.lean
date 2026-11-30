-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_cechC_one_subsingleton_d39e1fac166f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:44:18.574258+00:00
-- url     : https://prove2.me/submissions/1a210e27-eb0d-4f75-ab2f-7abd74420ae6

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_46.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Reading
import Definitions.hex_ed.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftModel
import Theorems.hex_3a.hex_80.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_cell_one_isEmpty_11bed208111a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
theorem _root_.solution (S : Type) [CommRing S] (M : Type) [AddCommGroup M]
    [Module (MRingOver S PtIdx) M] : Subsingleton (KH.CechC S PtIdx M (0 + 1)) :=
  ⟨fun _ _ => funext fun I => (cell_one_isEmpty.false I).elim⟩
end GroundTheory.Heights₂.Heights.HilbertSamuel

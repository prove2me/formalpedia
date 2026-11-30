-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_cell_one_eq_753acff69812
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:26:26.15844+00:00
-- url     : https://prove2.me/submissions/aa4ec8b3-789a-4654-8030-3aeffccf6ff9

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_ed.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftModel
import Definitions.hex_3a.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_LiftModelLineInhabitant
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext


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
open GroundTheory.Heights₂.Heights.HilbertSamuel.LineCech
noncomputable section
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.LineCech
theorem _root_.solution (I : KH.Cell Unit L 1) : I = c01 := by
  refine Subtype.ext (funext fun k => ?_)
  cases k
  have h := I.2.2
  have hs : ∑ k : Unit, ((I.1 k).card - 1) = (I.1 ()).card - 1 := Fintype.sum_unique (fun k : Unit => (I.1 k).card - 1)
  have hc : (I.1 ()).card ≤ 2 := (Finset.card_le_univ _).trans (le_of_eq (Fintype.card_fin 2))
  have hn := (I.2.1 ()).card_pos
  exact Finset.eq_univ_of_card _ ((show (I.1 ()).card = 2 by omega).trans (Fintype.card_fin 2).symm)
end GroundTheory.Heights₂.Heights.HilbertSamuel.LineCech

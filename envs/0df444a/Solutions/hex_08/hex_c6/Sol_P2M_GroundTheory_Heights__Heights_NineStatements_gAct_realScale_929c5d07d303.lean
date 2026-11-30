-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_gAct_realScale_929c5d07d303
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:34:33.226054+00:00
-- url     : https://prove2.me/submissions/90f5ee4e-28a8-40fb-b6ce-cc5a7c77ebd5

import Mathlib
import Definitions.hex_f0.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_WeightedUnfoldingIntegral
import Definitions.hex_da.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_DivisionPairOfAdelicFormsFaceColumnsData
import Definitions.hex_b8.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PWeightedUnfolding
import Theorems.hex_05.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_coe_realScale_830deb73bae0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open NumberField MeasureTheory GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.FiniteCovolume
open scoped ENNReal Matrix ComplexOrder
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}
variable (V : HermSpace E N) (n : ℕ) (hn : 0 < n)
namespace GroundTheory.Heights₂.Heights.NineStatements
theorem _root_.solution (g : RealPts V) (x : InfinitePlace E → Fin N → ℂ) :
    gAct (realScale V n hn g) x = gAct g x := by
  unfold gAct
  rw [coe_realScale]
end GroundTheory.Heights₂.Heights.NineStatements

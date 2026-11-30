-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_realScale_eq_mk_34f494e3bbb7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:15:00.704355+00:00
-- url     : https://prove2.me/submissions/6fe54e22-87c3-4aed-87d4-78688e3ccb82

import Mathlib
import Definitions.hex_f0.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_WeightedUnfoldingIntegral
import Definitions.hex_da.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_DivisionPairOfAdelicFormsFaceColumnsData
import Definitions.hex_b8.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PWeightedUnfolding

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
theorem _root_.solution (g : RealPts V) :
    realScale V n hn g = ⟨g.1, by rw [realPoints_scale]; exact g.2⟩ := rfl
end GroundTheory.Heights₂.Heights.NineStatements

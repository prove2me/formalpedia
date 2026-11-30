-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SpecialCurvesDim_map_toENat_add_sub_b5f07e981315
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:47:13.417132+00:00
-- url     : https://prove2.me/submissions/58719cb4-ae0f-4b29-9b70-146d5676e814

import Mathlib
import Definitions.hex_00.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailLast
import Definitions.hex_7f.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TrdegEqOfLeOfIsAlgebraic
import Definitions.hex_a5.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PModelGenericPoint
import Definitions.hex_08.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSpecialCurvesDim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver mConeMapOver chartRingOver)
open GroundTheory.Heights₂.Heights.FieldNumbers (relDim)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SpecialCurvesDim
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SpecialCurvesDim
theorem _root_.solution (n : Cardinal) (m : ℕ) :
    WithBot.map (fun d : ℕ∞ => WithTop.map (fun e : ℕ => (e : ℤ) - m) d) (((n + m).toENat : ℕ∞) : WithBot ℕ∞) =
      WithBot.map (fun d : ℕ∞ => WithTop.map (fun e : ℕ => (e : ℤ)) d) ((n.toENat : ℕ∞) : WithBot ℕ∞) := by
  rcases lt_or_ge n Cardinal.aleph0 with h | h
  · obtain ⟨k, rfl⟩ := Cardinal.lt_aleph0.1 h
    rw [← Nat.cast_add, Cardinal.toENat_nat, Cardinal.toENat_nat]
    show WithBot.some (WithTop.some (((k + m : ℕ) : ℤ) - m)) = WithBot.some (WithTop.some ((k : ℕ) : ℤ))
    rw [show (((k + m : ℕ) : ℤ) - m) = ((k : ℕ) : ℤ) by push_cast; ring]
  · rw [Cardinal.toENat_eq_top.2 h, Cardinal.toENat_eq_top.2 (h.trans le_self_add)]
    rfl
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SpecialCurvesDim

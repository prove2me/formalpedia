-- Prove2me | solution 1 for GlobalTheory.T.flagRelativeTangentTopChern_isHomogeneous_cmType
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T03:11:48.105488+00:00
-- url     : https://prove2.me/submissions/700197cf-8343-43ab-bc52-77efd7994fe9

import Mathlib
import Definitions.hex_9c.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagRelativeTangentTopChernIsHomogeneousCmType
import Mathlib
import Definitions.hex_e7.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootToFlag
import Definitions.hex_e4.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagRelativeTangentTopChernIsHomogeneousCmTypeStatement
import Theorems.hex_09.hex_df.Thm_GlobalTheory_GrassTop_rootDiscr_isHomogeneous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.GoodMetric GlobalTheory.LieBase GlobalTheory.GrassTop
open Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H), (rootDiscr Dw.mult).IsHomogeneous (Fintype.card (GlobalTheory.AllWt.Psi H) * (Dw.p * (Dw.p - 1) / 2 + Dw.q * (Dw.q - 1) / 2)) := by
  first | exact @GlobalTheory.GrassTop.rootDiscr_isHomogeneous | exact GlobalTheory.GrassTop.rootDiscr_isHomogeneous | (intros; apply GlobalTheory.GrassTop.rootDiscr_isHomogeneous <;> assumption)
end _root_.GlobalTheory.T

-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.bf_LL_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T09:44:35.451402+00:00
-- url     : https://prove2.me/submissions/517c00ba-609d-41ff-a494-8a304a6973a4

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_1f.hex_fe.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_F_fr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
variable {n' : ℕ} [NeZero n'] (TT : Finset (Fin n')) (r u : ℕ)
variable {TT r u} {J : ℕ} {B : ℤ → ℤ} (hr : 2 ≤ r) (hu : 1 ≤ u) (hMT : ∀ j, bf_MT TT r u (B j))
  (hstep : ∀ j, B j + ((6 * r + 1 : ℕ) : ℤ) * u ≤ B (j + 1))
include hr
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution (j x : ℤ) : x ∈ (bf_F TT r u J B).LLset j ↔
    (bf_tp TT u (B (j - 1)) (4 * r) < x ∧ x < bf_tp TT u (B j) (2 * r + 2)) ∧ posOf n' x ∈ TT := by
  unfold Frames.LLset
  rw [mem_filter, mem_Ioo, bf_F_fr TT r u J B (j - 1) (show r - 1 < r by omega),
    bf_F_fr TT r u J B j (show 0 < r by omega), show 2 * r + 2 + 2 * (r - 1) = 4 * r by omega,
    show 2 * r + 2 + 2 * 0 = 2 * r + 2 by omega]
  exact Iff.rfl
end Formalism.MainNotions.G.WittFrameLocaliserOrders

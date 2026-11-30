-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.bc_Phi_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:51:09.439234+00:00
-- url     : https://prove2.me/submissions/3be320fa-1d9d-42c7-8a90-c765ac4f4ff0

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_cb.hex_6a.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inWj_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical Pointwise
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
variable {p n' r k : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p n') O]
  (w : O) (Fr : Frames n' r) (Q : ℕ) (g : Matrix (Fin k) (Fin k) (WF p n'))
local notation "PP" => MvPolynomial (TV n' k) (KK O)
variable (hrk : r ≤ k) (c' o mu la L : ℕ)
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution {X Y : PP} (hX : bc_Phi w Fr Q g hrk c' o mu la L X) (hY : bc_Phi w Fr Q g hrk c' o mu la L Y) :
    bc_Phi w Fr Q g hrk c' o mu la L (X + Y) := by
  obtain ⟨l1, ρ1, h1, rfl, h3⟩ := hX
  obtain ⟨l2, ρ2, k1, rfl, k3⟩ := hY
  refine ⟨l1 ++ l2, ρ1 + ρ2, inWj_add h1 k1, by rw [List.map_append, List.sum_append]; ring, ?_⟩
  intro y hy
  rcases List.mem_append.1 hy with h | h
  · exact h3 y h
  · exact k3 y h
end Formalism.MainNotions.G.WittFrameLocaliserOrders

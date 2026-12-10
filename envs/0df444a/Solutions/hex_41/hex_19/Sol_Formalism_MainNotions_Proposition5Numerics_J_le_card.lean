-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.J_le_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T09:48:36.310692+00:00
-- url     : https://prove2.me/submissions/343a8c68-0fbc-4991-b548-49edd0507200

import Definitions.hex_df.hex_92.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_LeOfOneLeMul
import Definitions.hex_18.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PickDefs
import Definitions.hex_e8.hex_a2.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_TriangularCountLeSq
import Theorems.hex_1a.hex_1a.Thm_Formalism_MainNotions_Proposition5Numerics_card_TL_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData
variable {r K J : ℕ} [NeZero J]
namespace Formalism.MainNotions.Proposition5Numerics
theorem _root_.solution (nL : ZMod J → ℕ) (hr : 1 ≤ r) : J ≤ Fintype.card (TL J nL r) := by
  rw [card_TL_eq]
  calc J = ∑ _j : ZMod J, 1 := by rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, mul_one]
    _ ≤ ∑ j : ZMod J, (nL j + r) := Finset.sum_le_sum fun j _ => by omega
end Formalism.MainNotions.Proposition5Numerics

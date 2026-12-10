-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.triangular_count_le_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T09:48:22.894593+00:00
-- url     : https://prove2.me/submissions/d62a8fa6-c976-4732-915b-5fc7701b7f92

import Definitions.hex_df.hex_92.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_LeOfOneLeMul
import Definitions.hex_18.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PickDefs
import Definitions.hex_e8.hex_a2.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_TriangularCountLeSq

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
theorem _root_.solution (K k : ℕ) (hK : K ≤ k) : N0 K ≤ k ^ 2 := by
  unfold N0
  calc K * (K - 1) / 2 ≤ K * (K - 1) := Nat.div_le_self _ _
    _ ≤ K * K := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ ≤ k * k := Nat.mul_le_mul hK hK
    _ = k ^ 2 := by ring
end Formalism.MainNotions.Proposition5Numerics

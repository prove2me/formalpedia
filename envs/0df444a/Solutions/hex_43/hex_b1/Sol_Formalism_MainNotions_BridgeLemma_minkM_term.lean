-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.minkM_term
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:41:29.441543+00:00
-- url     : https://prove2.me/submissions/dd2d1d96-06de-4edd-a0c4-42c9e112ac07

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_c5.hex_d3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ProductLValuesPolynomialBound
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_16.hex_cc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AdmissibleBoundsFromSource
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Definitions.hex_78.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (N p j : ℕ) (hp : 2 ≤ p) : N / (p ^ j * (p - 1)) ≤ 2 * N / p ^ (j + 1) := by
  have h1 : N / (p ^ j * (p - 1)) = 2 * N / (2 * (p ^ j * (p - 1))) := by
    rw [Nat.mul_div_mul_left _ _ (by norm_num : 0 < 2)]
  rw [h1]
  apply Nat.div_le_div_left
  · have : p ≤ 2 * (p - 1) := by omega
    calc p ^ (j + 1) = p ^ j * p := pow_succ _ _
      _ ≤ p ^ j * (2 * (p - 1)) := Nat.mul_le_mul_left _ this
      _ = 2 * (p ^ j * (p - 1)) := by ring
  · positivity
end Formalism.MainNotions.BridgeLemma

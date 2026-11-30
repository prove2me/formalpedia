-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.sq_le_weighted_sum_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:41:22.86316+00:00
-- url     : https://prove2.me/submissions/fdb0c1bd-e7b5-4e08-a010-3ca6c09dcd02

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_1a.hex_61.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_PrimeIdealNormRpowSumLe
import Definitions.hex_f9.hex_1d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ShiftedParametersOfDifferingLetters
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.UnitaryVolumeMass NumberField IsDedekindDomain
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {Wp Wq : Type*} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (a b c t : ℝ) (hc : 0 ≤ c) (h : c ≤ a + b) (ht : 0 < t) :
    c ^ 2 ≤ (1 + t) * b ^ 2 + (1 + 1 / t) * a ^ 2 := by
  have h1 : c ^ 2 ≤ (a + b) ^ 2 := pow_le_pow_left₀ hc h 2
  have key : t * b ^ 2 + 1 / t * a ^ 2 - 2 * a * b = (t * b - a) ^ 2 / t := by
    field_simp
    ring
  have h2 : 0 ≤ (t * b - a) ^ 2 / t := div_nonneg (sq_nonneg _) ht.le
  nlinarith
end Formalism.MainNotions.BridgeLemma

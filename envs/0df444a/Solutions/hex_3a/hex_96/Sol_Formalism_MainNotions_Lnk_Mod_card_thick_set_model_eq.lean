-- Prove2me | solution 1 for Formalism.MainNotions.Lnk.Mod.card_thick_set_model_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:27:27.950901+00:00
-- url     : https://prove2.me/submissions/52e8eccb-9f64-429a-8b3a-472bc1dbca3d

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_7d.hex_4e.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_JointDModelAppliesUnitLattice
import Definitions.hex_e4.hex_41.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SubThreeMulLogTwoLe
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Theorems.hex_73.hex_a8.Thm_Formalism_HC_Frame_dig_inj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.D5 Formalism.FrobeniusOrbits Formalism.LFunctionChainParameters.LHost Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds
  Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LChain
variable {eps : ℝ} {Fm : FamP eps} {x : ℝ}
open Formalism.MainNotions.Lnk.Mod
variable (M : Mod Fm x)
namespace Formalism.MainNotions.Lnk.Mod
theorem _root_.solution : M.T2.card = (Fm.D x M.i0).host.T2.card := by
  have hlt : ∀ s ∈ (Fm.D x M.i0).host.T2, s < M.e.n0 := by
    intro s hs
    have h1 := (Fm.D x M.i0).host.second_set_range s hs
    have h2 := (Fm.D x M.i0).host.two_le_Lw
    have h3 : s ≤ 4 * (Fm.D x M.i0).host.Lw * s := Nat.le_mul_of_pos_left s (by omega)
    exact lt_of_le_of_lt h3 h1
  exact Finset.card_image_of_injOn (fun a ha b hb hab => M.e.dig_inj (hlt a ha) (hlt b hb) hab)
end Formalism.MainNotions.Lnk.Mod

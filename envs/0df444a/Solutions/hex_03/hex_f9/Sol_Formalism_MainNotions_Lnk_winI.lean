-- Prove2me | solution 1 for Formalism.MainNotions.Lnk.winI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:21:36.315809+00:00
-- url     : https://prove2.me/submissions/f79b5cd5-954b-4c2a-acc8-7633ac6f4fbf

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_7d.hex_4e.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_JointDModelAppliesUnitLattice
import Definitions.hex_e4.hex_41.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SubThreeMulLogTwoLe
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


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
open Formalism.BasicNotions Formalism.D5 Formalism.FrobeniusOrbits Formalism.LFunctionChainParameters.LHost Formalism.RankGapBounds.WeightedMeanData
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.Lnk
theorem _root_.solution (P : ParameterChoice' D L) :
    Real.log (Fintype.card D.what₂.Word : ℝ) ≤ ((D.R.k : ℝ) - 3) * Real.log 2 := by
  have hc : 0 < Fintype.card D.what₂.Word := Fintype.card_pos
  have h := P.words_le
  have hk : 3 ≤ D.R.k := by have := D.R.m_add_three_le_k; omega
  have h1 : (Fintype.card D.what₂.Word : ℝ) ≤ (2 : ℝ) ^ (D.R.k - 3) := by exact_mod_cast h
  have h2 := Real.log_le_log (by exact_mod_cast hc) h1
  rw [Real.log_pow, Nat.cast_sub hk] at h2
  exact_mod_cast h2
end Formalism.MainNotions.Lnk

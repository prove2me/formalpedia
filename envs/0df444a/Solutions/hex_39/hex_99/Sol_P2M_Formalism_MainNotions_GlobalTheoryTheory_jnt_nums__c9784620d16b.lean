-- Prove2me | solution 1 for P2M_Formalism_MainNotions_GlobalTheoryTheory_jnt_nums__c9784620d16b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:12:44.552758+00:00
-- url     : https://prove2.me/submissions/260972b2-4fbb-44fb-9c6f-b385f4b8ed1f

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_8a.hex_2d.Def_Formalism_SharpRestriction_GlobalSchurBounds_LocalCountingBounds
import Definitions.hex_13.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_ZetaZeroFreeRegion
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_5b.hex_8a.Def_Formalism_LocalRingCardinality_DataLevelD
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_99.hex_61.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_RamDiscr
import Definitions.hex_83.hex_4f.Def_Development_AutomorphicArithmetic_ConductorsKronecker_dataField
import Definitions.hex_d8.hex_ae.Def_Development_AutomorphicArithmetic_ConductorsKronecker_Imports
import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_07.hex_42.Thm_UpperTheory_GL_dataField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions
open scoped Pointwise
namespace Formalism.MainNotions.GlobalTheoryTheory
theorem _root_.solution (D : D7) (T g1 g2 : ℕ) (Cn x b Lr b' Sc eta : ℝ)
    (h : Formalism.MainNotions.flipTwoThree.Nums D T g1 g2 Cn x b Lr b' Sc eta) :
    Real.log 2 ≤ Lr ∧ Real.log x ≤ Lr ∧ Real.log D.host.v ≤ Lr ∧
      |Formalism.MainNotions.TaylorLogMetric.logDerivativeAtOne D| ≤ Cn * Lr ∧ 1 ≤ D.host.v := by
  obtain ⟨hb, hL, _, _, _, hb', hSc, heta, hsum, _, _, _, hdl, hx2, hv1, _⟩ := h
  have hx0 : (0:ℝ) < x := by linarith
  have hmt : (0:ℝ) ≤ D.R.m * D.R.t := by positivity
  have h2 : 2 ≤ b' / x := by linarith
  have hb'2 : 2 * x ≤ b' := (le_div_iff₀ hx0).mp h2
  rw [mul_div_cancel_left₀ b hx0.ne'] at hb'
  have hb1 : 1 ≤ b := by linarith
  have hv0 : (0:ℝ) < D.host.v := by linarith
  have hlog : Real.log (x * b * D.host.v) = Real.log x + Real.log b + Real.log D.host.v := by
    rw [Real.log_mul (mul_pos hx0 hb).ne' hv0.ne', Real.log_mul hx0.ne' hb.ne']
  have hlb : 0 ≤ Real.log b := Real.log_nonneg hb1
  have hlv : 0 ≤ Real.log D.host.v := Real.log_nonneg hv1
  have hlx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hl2 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
  exact ⟨by linarith, by linarith, by linarith, hdl, hv1⟩
end Formalism.MainNotions.GlobalTheoryTheory

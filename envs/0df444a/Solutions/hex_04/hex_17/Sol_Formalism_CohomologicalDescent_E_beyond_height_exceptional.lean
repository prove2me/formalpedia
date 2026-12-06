-- Prove2me | solution 1 for Formalism.CohomologicalDescent.E.beyond_height_exceptional
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:36:08.012796+00:00
-- url     : https://prove2.me/submissions/2bf6170c-3205-4be7-a7ac-8fc23d4dbd90

import Definitions.hex_77.hex_87.Def_Formalism_PieriBlockIdeals_StatementE
import Definitions.hex_42.hex_86.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_WeightBounds
import Definitions.hex_0f.hex_ad.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LargeParameterEstimates
import Definitions.hex_11.hex_cf.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_CorollaryOfParamsSevenLinkageAlt
import Definitions.hex_1d.hex_01.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_AuxStatement14
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_ca.hex_06.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_ProdInitialMinorsMemDetSpan
import Definitions.hex_14.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_RecursionInclusionExceptional
import Theorems.hex_4a.hex_ea.Thm_Formalism_CohomologicalDescent_E_thick_exceptional
import Theorems.hex_16.hex_3f.Thm_Formalism_CohomologicalDescent_E_thin_exceptional
import Theorems.hex_49.hex_ad.Thm_Formalism_CohomologicalDescent_LogSmallConstantBounds_paramsThin_holds
import Theorems.hex_92.hex_e9.Thm_Formalism_CohomologicalDescent_LogSmallConstantBounds_paramsTop_holds
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct MvPolynomial
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.E
open Formalism.UG Formalism.RankGapBounds.FormsTensorLocalization Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.LD Formalism.CohomologicalDescent.UnitNormBounds Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.LogSmallConstantBounds Formalism.CohomologicalDescent.ShortWeightBounds
theorem solution : BeyondHE := by
  intro hI hC P hH hL ι _ _ W hW l hl hlJ hlh
  have hex : ∀ τ, W.ex P τ l = 0 := by
    intro τ
    by_cases hτ : τ ∈ W.T2
    · exact (thick_exceptional hI hC P hH hL ι W hW (fun _ => 0) τ hτ l hl).1 hlh
    · apply (thin_exceptional hI hC P hH hL ι W hW (fun _ => 0) τ hτ l hl).1
      show (W.width P τ : ℝ) < (l : ℝ)
      have he := paramsTop_holds P hH hL
      have hf := (paramsThin_holds P hH hL).2
      have ht := hL.top_le
      have hb := hH.b'_pos
      have hx : 0 < P.x := by linarith [hH.x_ge]
      have hpos : 0 ≤ P.b' * (1 / P.x + 1 / P.x ^ 2) := by positivity
      rcases hW.other τ hτ with h | h
      · linarith [h.2]
      · nlinarith [h.2]
  refine ⟨hex, ?_, ?_⟩
  · unfold Wts.JA
    exact Finset.sum_eq_zero fun τ _ => hex τ
  · unfold Wts.JW
    apply Finset.sum_eq_zero
    intro τ _
    unfold cTau
    split_ifs
    · simp [hex τ]
    · exact hex τ

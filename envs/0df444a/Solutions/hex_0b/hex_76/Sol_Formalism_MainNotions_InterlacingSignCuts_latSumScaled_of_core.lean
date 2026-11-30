-- Prove2me | solution 1 for Formalism.MainNotions.InterlacingSignCuts.latSumScaled_of_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:00:40.038736+00:00
-- url     : https://prove2.me/submissions/09628587-a796-4466-86c3-89dd2f2e92fe

import Definitions.hex_46.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialChainStatements
import Definitions.hex_26.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEstimateTheorem
import Definitions.hex_e1.hex_38.Def_Formalism_SharpRestriction_CuspSpanNormBounds_HereditaryPositivity
import Definitions.hex_93.hex_38.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialLemmaE
import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_60.hex_b2.Def_Formalism_YangianSpanCharacter_YangianRelationFirst
import Definitions.hex_6e.hex_32.Def_Formalism_FormalDegreeBessel_FinalWR
import Definitions.hex_18.hex_fd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BoxOne
import Definitions.hex_5b.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualVolumePowerIdentity
import Definitions.hex_a7.hex_e2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChebyshevExtremalPolynomials
import Definitions.hex_f3.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FacSuccOfNotMem
import Definitions.hex_cf.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdditiveCharacterPsi
import Definitions.hex_6e.hex_a0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AffineChangeOfVariables
import Definitions.hex_4a.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerBlockPoint
import Definitions.hex_d3.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousInvUpper
import Definitions.hex_a5.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralConvergesAbs
import Definitions.hex_dc.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Markov
import Definitions.hex_50.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OneLevelInequality
import Definitions.hex_4d.hex_e4.Def_Formalism_LatticeTheta_ThetaShiftInversion
import Mathlib
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_79.hex_ca.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalDataRealPlace
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_c7.hex_4e.Def_Formalism_LatticeRigidity_RecursionUnrestrictedFalse
import Definitions.hex_bd.hex_7a.Def_Formalism_HermitianCurvature_StatementTA
import Definitions.hex_f5.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OscillatoryIntegralBounds
import Theorems.hex_e4.hex_d9.Thm_Formalism_MainNotions_InterlacingSignCuts_latSum_of_core
import Theorems.hex_b1.hex_4b.Thm_Formalism_MainNotions_InterlacingSignCuts_minFac_scale
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped nonZeroDivisors
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.InterlacingSignCuts
open Formalism.BasicNotions Formalism.MainNotions.S
namespace Formalism.MainNotions.InterlacingSignCuts
theorem _root_.solution : ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : D7) (aa : FractionalIdeal (𝓞 D.host.E)⁰ D.host.E), aa ≠ 0 →
    ∀ (a : D.what₂.Tau → ℂ) (x : D.what₂.Tau → ℝ) (Θ : ℝ) (K : ℕ), (∀ v, a v ≠ 0) → (∀ v, 0 < x v) → 2 < Θ → 3 ≤ K →
      Θ ^ D.R.f ≤ nrmHalf D aa * (∏ v, ‖a v‖) / ∏ v, x v →
      ∀ S : Finset D.host.E, (∀ l ∈ S, l ∈ aa ∧ l ≠ 0) →
        ∑ l ∈ S, ∏ v, minFac (x v) ‖a v * plEmb D v l‖ K ≤ (C * Θ ^ (-((K : ℝ) - 5 / 2))) ^ D.R.f := by
  obtain ⟨C, hC0, hC⟩ := latSum_of_core
  refine ⟨C, hC0, fun D aa haa a x Θ K ha hx hΘ hK hle S hS => ?_⟩
  have hna : ∀ v, 0 < ‖a v‖ := fun v => norm_pos_iff.2 (ha v)
  have h1 := hC D aa haa (fun v => x v / ‖a v‖) Θ K (fun v => div_pos (hx v) (hna v)) hΘ hK (by
    rw [Finset.prod_div_distrib]
    have e : nrmHalf D aa / ((∏ v, x v) / ∏ v, ‖a v‖) = nrmHalf D aa * (∏ v, ‖a v‖) / ∏ v, x v := by
      rw [div_div_eq_mul_div]
    rw [e]; exact hle) S hS
  refine le_trans (le_of_eq ?_) h1
  refine Finset.sum_congr rfl fun l _ => Finset.prod_congr rfl fun v _ => ?_
  exact minFac_scale _ _ _ (ha v) K
end Formalism.MainNotions.InterlacingSignCuts

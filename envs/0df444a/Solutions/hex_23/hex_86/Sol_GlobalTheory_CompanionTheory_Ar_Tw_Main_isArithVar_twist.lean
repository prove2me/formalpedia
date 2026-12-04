-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Tw.Main.isArithVar_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:06:53.036715+00:00
-- url     : https://prove2.me/submissions/c6a01a6b-3e3a-45d3-9461-95ef9ab3ef9d

import Mathlib
import Definitions.hex_f2.hex_46.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Metrics__PoincareLelongInv_3a954af13e624f25
import Definitions.hex_17.hex_d9.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Metrics__PoincareLelong_e61d89ea90cf58ae
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_04.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRed
import Definitions.hex_b2.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridge
import Definitions.hex_71.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGood
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_4d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFib
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_f8.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PointsIntegrableOfResolutionStatement
import Definitions.hex_0c.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ResolutionExistsOfResolutionStatementStatement
import Definitions.hex_32.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsHorizontalTwist
import Definitions.hex_d0.hex_01.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FinitePrimesSumSquaresZeroStatement
import Definitions.hex_16.hex_59.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwistIsPrimeStatement
import Definitions.hex_44.hex_32.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RingKrullDimTwistSuccStatement
import Definitions.hex_47.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwistIsMultiHomogIdealStatement
import Definitions.hex_22.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MultAtTwistQuadEqStatement
import Definitions.hex_5a.hex_28.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HorizontalDivSuppTwistStatement
import Definitions.hex_b2.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwLineSmoothConjInvariantGlueStatement
import Definitions.hex_7d.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PtsIntegralConjLineEqStatement
import Definitions.hex_d1.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FibreTwistEqUnionEmbeddingsStatement
import Definitions.hex_b6.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwistHeightIntegralDecompositionStatement
import Definitions.hex_c0.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PoincareLelongOfInv
import Theorems.hex_0f.hex_d5.Thm_GlobalTheory_CompanionTheory_Ar_Tw_isHorizontal_twist
import Theorems.hex_a1.hex_37.Thm_GlobalTheory_CompanionTheory_Ar_Tw_isRelevant_twist
import Theorems.hex_2b.hex_d2.Thm_GlobalTheory_T_ringKrullDim_twist_succ
import Theorems.hex_e9.hex_d0.Thm_GlobalTheory_T_twist_isMultiHomogIdeal
import Theorems.hex_05.hex_e8.Thm_GlobalTheory_T_twist_isPrime_of_isPrime_of_noRoot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Tw GlobalTheory.CompanionTheory.Ar.Tw.Main
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo MeasureTheory
namespace GlobalTheory.CompanionTheory.Ar.Tw.Main
theorem _root_.solution {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {p : ℕ}
    {Q : Ideal (MRing ι)} {d : ℕ} (hQ : IsArithVar Q d) (hR : NoRoot p Q) :
    IsArithVar (twist p Q) d := by
  obtain ⟨hK, hM, hH, hd⟩ := hQ
  refine ⟨⟨none⟩, ⟨GlobalTheory.T.twist_isPrime_of_isPrime_of_noRoot K ι p Q hM.1 hR, GlobalTheory.T.twist_isMultiHomogIdeal K ι p Q hM.2.1,
    isRelevant_twist p hM.1.ne_top hM.2.2⟩, isHorizontal_twist p hH, ?_⟩
  haveI := hM.1
  rw [GlobalTheory.T.ringKrullDim_twist_succ K ι p Q hM.1, hd, Fintype.card_option, ← add_assoc]
  push_cast
  rfl
end GlobalTheory.CompanionTheory.Ar.Tw.Main

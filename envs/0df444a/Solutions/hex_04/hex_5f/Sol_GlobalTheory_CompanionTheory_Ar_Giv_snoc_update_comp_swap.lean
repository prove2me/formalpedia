-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.snoc_update_comp_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:16:59.485676+00:00
-- url     : https://prove2.me/submissions/7ab40f7a-6556-4495-97cd-ea1f33ac99c0

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_be.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRes
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_4a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_MoriwakiSt
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_1c.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPieceDegree
import Definitions.hex_a9.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEmbeddingPieces
import Definitions.hex_b9.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_Statements
import Definitions.hex_b0.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsPushDown
import Definitions.hex_b2.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_MetricLocal
import Definitions.hex_bb.hex_16.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntersectionNumberMetricChange
import Definitions.hex_ca.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsSmoothWeightConstNearEmbeddings
import Definitions.hex_fc.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntersectionLocConstTrivial
import Definitions.hex_be.hex_12.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PointsIntegralZeroOfLocallyConstantStatement
import Definitions.hex_bb.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PointsIntegralIndependentOfMetric

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Topology NumberField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution {D : ℕ} (W : Fin D → HermLine ι) (m : Fin D) (X B : HermLine ι) :
    (Fin.snoc (Function.update W m X) B : Fin (D + 1) → HermLine ι) ∘
        Equiv.swap m.castSucc (Fin.last D) =
      Fin.snoc (Function.update W m B) X := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [Function.comp_apply, Equiv.swap_apply_right, Fin.snoc_castSucc, Function.update_self, Fin.snoc_last]
  · by_cases hi : i = m
    · subst hi
      rw [Function.comp_apply, Equiv.swap_apply_left, Fin.snoc_last, Fin.snoc_castSucc, Function.update_self]
    · have h1 : i.castSucc ≠ m.castSucc := fun h => hi (Fin.castSucc_injective _ h)
      have h2 : i.castSucc ≠ Fin.last D := (Fin.castSucc_lt_last i).ne
      rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h1 h2, Fin.snoc_castSucc, Fin.snoc_castSucc,
        Function.update_of_ne hi, Function.update_of_ne hi]
end GlobalTheory.CompanionTheory.Ar.Giv

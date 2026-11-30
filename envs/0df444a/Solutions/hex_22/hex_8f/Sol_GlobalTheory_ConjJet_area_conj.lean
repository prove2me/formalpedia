-- Prove2me | solution 1 for GlobalTheory.ConjJet.area_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T21:30:47.66348+00:00
-- url     : https://prove2.me/submissions/3d7954f9-f84b-4158-b0ab-977dd6fb5633

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_64.hex_02.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIsFundamentalDomainAndQuotMeasureEq
import Definitions.hex_d0.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumCoeffMonomial
import Definitions.hex_23.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TaylorCoeffConjugateSeries
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_e5.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegerMapEqHalfOneAddSqrt
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_a0.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SupLeEuclidean
import Definitions.hex_ac.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralJAndAlgebraicData
import Definitions.hex_c8.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaNormUnimodularLattice
import Definitions.hex_df.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLine
import Definitions.hex_b1.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntertwinerSelfDualVacuumIsVacuum
import Definitions.hex_16.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VacuumTranslateConjugateJetBound
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.ConjJet
namespace GlobalTheory.ConjJet
theorem _root_.solution (Λ : AddSubgroup ℂ) :
    area (Λ.map (starRingEnd ℂ).toAddMonoidHom) = area Λ := by
  unfold area
  congr 1
  ext a
  have key : ∀ u v : ℂ, |((starRingEnd ℂ) ((starRingEnd ℂ) u) * (starRingEnd ℂ) v).im| =
      |((starRingEnd ℂ) u * v).im| := by
    intro u v
    rw [← map_mul, Complex.conj_im, abs_neg]
  constructor
  · rintro ⟨h0, _, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, h⟩
    exact ⟨h0, u, hu, v, hv, h.trans (key u v)⟩
  · rintro ⟨h0, u, hu, v, hv, h⟩
    exact ⟨h0, _, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, h.trans (key u v).symm⟩
end GlobalTheory.ConjJet

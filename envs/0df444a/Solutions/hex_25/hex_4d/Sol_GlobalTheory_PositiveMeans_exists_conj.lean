-- Prove2me | solution 1 for GlobalTheory.PositiveMeans.exists_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:26:51.533631+00:00
-- url     : https://prove2.me/submissions/3bfac175-84e4-453f-bd24-003a4081307f

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_47.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AreaBoundedOfDiscrEqOne
import Definitions.hex_dc.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeanLogPeriodConjugatesEqChowlaSelbergStatement
import Definitions.hex_97.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaNormUnimodularLatticeStatement
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaHalfPeriodValueIsIntegralStatement
import Definitions.hex_d2.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SigmaStarValueLeMeanSquareGenusOneStatement
import Definitions.hex_eb.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralJAndAlgebraicDataStatement
import Definitions.hex_a6.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DerivationDenominatorsAndHostFieldSizesStatement
import Definitions.hex_1b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatumStatement
import Definitions.hex_ca.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionary
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_af.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConjugateCurveDatumLatticeIsCurveLattice
import Definitions.hex_a7.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTwoTorsionCMPointAllConjugates
import Definitions.hex_5e.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBoundMeansPosLogAreaNormalisedTheta
import Theorems.hex_fe.hex_e9.Thm_Formalism_BasicNotions_Host_conj_sqrtMinusD
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_d5.hex_4e.Thm_Formalism_FrobeniusOrbits_conjE_apply
import Theorems.hex_d1.hex_09.Thm_Formalism_HC_HostAx_conjE_apply
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map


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
open GlobalTheory GlobalTheory.PositiveMeans
namespace GlobalTheory.PositiveMeans
theorem _root_.solution (D : D7) (r : 𝓞 D.host.K) :
    ∃ r', GlobalTheory.ConjCurve.embK D r' = (starRingEnd ℂ) (GlobalTheory.ConjCurve.embK D r) := by
  have hK : ∀ x ∈ D.host.K, D.host.conj x ∈ D.host.K := by
    intro x hx
    have hm : D.host.sqrtMinusD ∈ D.host.K := IntermediateField.mem_adjoin_simple_self ℚ _
    have : D.host.K ≤ D.host.K.comap D.host.conj.toAlgHom := by
      refine IntermediateField.adjoin_simple_le_iff.2 ?_
      change D.host.conj D.host.sqrtMinusD ∈ D.host.K
      rw [D.host.conj_sqrtMinusD]
      exact neg_mem hm
    exact this hx
  have h0 : IsIntegral ℤ (((r : D.host.K) : D.host.E)) :=
    (r.2 : IsIntegral ℤ (r : D.host.K)).map D.host.K.val.toRingHom.toIntAlgHom
  have h1 : IsIntegral ℤ (D.host.conj ((r : D.host.K) : D.host.E)) :=
    h0.map D.host.conj.toAlgHom.toRingHom.toIntAlgHom
  have h2 : IsIntegral ℤ (⟨_, hK _ (r : D.host.K).2⟩ : D.host.K) :=
    (isIntegral_algHom_iff D.host.K.val.toRingHom.toIntAlgHom Subtype.val_injective).1 h1
  exact ⟨⟨_, h2⟩, D.host.conjE_apply D.host.φ₀ _⟩
end GlobalTheory.PositiveMeans

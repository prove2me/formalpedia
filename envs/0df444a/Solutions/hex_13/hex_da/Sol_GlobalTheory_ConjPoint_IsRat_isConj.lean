-- Prove2me | solution 1 for GlobalTheory.ConjPoint.IsRat.isConj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:40:58.679409+00:00
-- url     : https://prove2.me/submissions/92a9a3dd-70d3-41fc-bc93-89a3cb33e5df

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_38.hex_be.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsRingEquivOfIsTranscendenceBasis
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_ca.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionary
import Definitions.hex_29.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalStarComplexMultiplicationPoints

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
noncomputable section
open GlobalTheory GlobalTheory.ConjPoint
open PeriodPair Polynomial WeierstrassCurve
variable {L L' : PeriodPair} {σ : ℂ ≃+* ℂ}
variable {M : IntermediateField ℚ ℂ} {ρ : M →ₐ[ℚ] ℂ}
namespace GlobalTheory.ConjPoint
namespace IsRat
theorem _root_.solution {t : ℂ} (h : IsRat L M t) (hσ : ∀ x ∈ M, σ x = x) : IsConj L L σ t t := by
  by_cases ht : t ∈ L.lattice
  · exact .inl ⟨ht, ht⟩
  · obtain ⟨a, b⟩ := h.resolve_left ht
    exact .inr ⟨ht, ht, (hσ _ a).symm, (hσ _ b).symm⟩
end IsRat
end GlobalTheory.ConjPoint

-- Prove2me | solution 1 for GlobalTheory.ConjPoint.isRat_of_forall_isConj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:08:36.555081+00:00
-- url     : https://prove2.me/submissions/7e753bd0-9310-4f11-820f-b0522c5b0ac3

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_38.hex_be.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsRingEquivOfIsTranscendenceBasis
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_ca.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionary
import Definitions.hex_29.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalStarComplexMultiplicationPoints
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_07.hex_50.Thm_GlobalTheory_GaloisDescent_complex_mem_range_of_forall_algEquiv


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
theorem _root_.solution {t : ℂ}
    (h : ∀ σ : ℂ ≃+* ℂ, (∀ x ∈ M, σ x = x) → IsConj L L σ t t) : IsRat L M t := by
  by_cases ht : t ∈ L.lattice
  · exact .inl ht
  have key : ∀ x : ℂ, (∀ σ : ℂ ≃+* ℂ, (∀ x ∈ M, σ x = x) → σ x = x) → x ∈ M := fun x hx ↦ by
    obtain ⟨y, rfl⟩ := GlobalTheory.GaloisDescent.complex_mem_range_of_forall_algEquiv (K := M) x
      fun σ ↦ hx σ.toRingEquiv fun y hy ↦ σ.commutes ⟨y, hy⟩
    exact y.2
  refine .inr ⟨key _ fun σ hσ ↦ ?_, key _ fun σ hσ ↦ ?_⟩
  · exact ((h σ hσ).resolve_left fun h ↦ ht h.1).2.2.1.symm
  · exact ((h σ hσ).resolve_left fun h ↦ ht h.1).2.2.2.symm
end GlobalTheory.ConjPoint

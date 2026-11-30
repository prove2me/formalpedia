-- Prove2me | solution 1 for GlobalTheory.T.local_comparison_of_orbits_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:27:40.254007+00:00
-- url     : https://prove2.me/submissions/2ca56d7d-f9af-40a5-939d-6d19765eecf4

import Mathlib
import Definitions.hex_3e.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocalComparisonOfOrbitsHolds
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_ab.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocalComparisonOfOrbitsHoldsStatement
import Theorems.hex_e9.hex_e7.Thm_GlobalTheory_CompanionTheory_Ar_Num_local_comparison_of_orbits


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num NumberField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)] (Sg : Type) [Fintype Sg] [DecidableEq Sg] (P : Ideal (MRing ι O)) (d p : ℕ), 2 ≤ p → ∀ (φ : Equiv.Perm Sg) (r s : Sg → ℕ) (lie : ∀ τ, LocPair ι O (Fin (r τ))) (om : ∀ τ, LocPair ι O (Fin (s τ))), (∀ τ, ∃ (Sg' : Type) (_ : Finite Sg') (e : Sg' → Sg) (φ' : Equiv.Perm Sg'), τ ∈ Set.range e ∧ (∀ t, e (φ' t) = φ (e t)) ∧ Relations (r := fun t => r (e t)) (s := fun t => s (e t)) P d p φ' (fun t => lie (e t)) (fun t => om (e t))) → LabelChernComparison P d p φ lie om := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Num.local_comparison_of_orbits | exact GlobalTheory.CompanionTheory.Ar.Num.local_comparison_of_orbits | (intros; apply GlobalTheory.CompanionTheory.Ar.Num.local_comparison_of_orbits <;> assumption)
end _root_.GlobalTheory.T

-- Prove2me | solution 1 for GlobalTheory.T.lattice_family_ckRelations
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T05:33:50.42105+00:00
-- url     : https://prove2.me/submissions/677af57d-0bd9-4931-a26e-961a31a64614

import Mathlib
import Definitions.hex_0c.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DescentRelationsFromModels
import Definitions.hex_88.hex_8c.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatticeFamily
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_65.hex_db.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DescentRelationsFromModelsStatement
import Theorems.hex_67.hex_70.Thm_GlobalTheory_CompanionTheory_Ar_Num_CkTop_ckRelations_of_model


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg restrictChart fnField ck rootNum SameGeneric LatLE IsPull IsPullBC)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (Ω : Type) [Field Ω] [Algebra O Ω] (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)] (x : (Σ k, ι k) → Ω) [CharZero O] (d : ℕ), GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.IsModelOver O (mcIdeal O x) d → fnField O x = ⊤ → ∀ {F : Type} [Zero F] [One F] [Fintype F] {n : ℕ} {Sg : Type} [Fintype Sg] {r s : Sg → ℕ} (p : ℕ), p.Prime → ∀ (w : O) (χ : Sg → F → O) (φ : Equiv.Perm Sg) (D : (∀ k, ι k) → LieLatticeData Ω F n Sg r s), IsLatticeFamily O x p w χ φ D → ∀ (Lie W : ∀ τ, ChartBundle O (mseg x) (r τ) (Fin (r τ) → Ω)) (Om OmHT : ∀ τ, ChartBundle O (mseg x) (s τ) (Fin (s τ) → Ω)), HasBundles O x D Lie W Om OmHT → CkRelations O x d p φ Lie W Om OmHT := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Num.CkTop.ckRelations_of_model | exact GlobalTheory.CompanionTheory.Ar.Num.CkTop.ckRelations_of_model | (intros; apply GlobalTheory.CompanionTheory.Ar.Num.CkTop.ckRelations_of_model <;> assumption)
end _root_.GlobalTheory.T

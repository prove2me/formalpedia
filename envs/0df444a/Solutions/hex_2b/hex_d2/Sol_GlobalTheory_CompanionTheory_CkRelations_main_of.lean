-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CkRelations.main_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T04:26:49.23522+00:00
-- url     : https://prove2.me/submissions/2d0c66d7-2a63-42ed-a95b-18c3ee4960cc

import Mathlib
import Definitions.hex_88.hex_8c.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatticeFamily
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_2f.hex_84.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChernClassOnFlagPairStatement
import Definitions.hex_0c.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ClassListMapDomainPerm
import Definitions.hex_b5.hex_58.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_UniformizerModelPermModuleLattice
import Theorems.hex_e8.hex_e3.Thm_GlobalTheory_CompanionTheory_CkRelations_isHomogeneous_allOne
import Theorems.hex_59.hex_60.Thm_GlobalTheory_CompanionTheory_CkRelations_key
import Theorems.hex_9f.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_key_d10b44fcabab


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CkRelations
namespace GlobalTheory.CompanionTheory.CkRelations
theorem _root_.solution (hC : GroundTheory.Heights₂.Heights.NumbersDVR.ChernClassOnFlagPair.Statement) : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (Ω : Type) [Field Ω] [Algebra O Ω] (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)] (x : (Σ k, ι k) → Ω) (ϖ : O), Irreducible ϖ → ∀ (d : ℕ), GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.IsModelOver O (mcIdeal O x) d → ∀ {Sg : Type} {r s : Sg → ℕ} (p : ℕ), (p : O) ≠ 0 → ∀ (φ : Equiv.Perm Sg) {VL VO : Sg → Type} [∀ τ, AddCommGroup (VL τ)] [∀ τ, Module Ω (VL τ)] [∀ τ, AddCommGroup (VO τ)] [∀ τ, Module Ω (VO τ)] (Lie W : ∀ τ, ChartBundle O (mseg x) (r τ) (VL τ)) (Om OmHT : ∀ τ, ChartBundle O (mseg x) (s τ) (VO τ)), (∀ τ, SameGeneric O x (Lie τ) (W τ) ∧ SameGeneric O x (Om τ) (OmHT τ)) → CkRelations O x d p φ Lie W Om OmHT → ∀ (lie : ∀ τ, LocPair ι O (Fin (r τ))) (om : ∀ τ, LocPair ι O (Fin (s τ))), (∀ τ, (∃ b b' : Module.Basis (Fin (r τ)) Ω (VL τ), IsFlagPair ϖ x (Lie τ) (W τ) b b' (lie τ).x (lie τ).x' (lie τ).f (lie τ).g) ∧ ∃ b b' : Module.Basis (Fin (s τ)) Ω (VO τ), IsFlagPair ϖ x (Om τ) (OmHT τ) b b' (om τ).x (om τ).x' (om τ).f (om τ).g) → Relations (pointIdeal O x) d p φ lie om := by
  intro O _ _ _ Ω _ _ K _ _ ι _ x ϖ hϖ d hM Sg r s p hp φ VL VO _ _ _ _ Lie W Om OmHT hS hR lie om hF
    k hk Q hQ
  obtain ⟨h, h1, h2⟩ := hR k hk (by omega) Q.length Q.get _
    (isHomogeneous_allOne _ _ (by omega))
  have hL := fun τ => (hF τ).1.elim fun b hb => hb.elim fun b' hb' =>
    key hC O Ω K ι x ϖ hϖ d hM _ _ _ _ (hS τ).1 (lie τ) b b' hb' k hk Q hQ
  have hO := fun τ => (hF τ).2.elim fun b hb => hb.elim fun b' hb' =>
    key hC O Ω K ι x ϖ hϖ d hM _ _ _ _ (hS τ).2 (om τ) b b' hb' k hk Q hQ
  refine ⟨h, fun τ => ?_, fun τ => ?_⟩
  · rw [← (hL τ).1, ← (hO τ).1, ← (hL τ).2 _ hp, h1 τ]
    push_cast
    ring
  · rw [← (hL (φ τ)).2 _ hp, h2 τ]
    push_cast
    ring
end GlobalTheory.CompanionTheory.CkRelations

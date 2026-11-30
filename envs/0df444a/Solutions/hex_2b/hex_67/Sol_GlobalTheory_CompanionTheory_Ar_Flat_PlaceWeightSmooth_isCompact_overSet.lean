-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.PlaceWeightSmooth.isCompact_overSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:34:24.658832+00:00
-- url     : https://prove2.me/submissions/2fb65992-dd98-4b01-9d8f-2d77cb532ebe

import Mathlib
import Definitions.hex_bf.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_06.hex_15.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointConjugateStatement
import Definitions.hex_2b.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointExistsUniqueEmbeddingStatement
import Definitions.hex_b8.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsPlaceWeightConjInvariant
import Theorems.hex_35.hex_d7.Thm_GlobalTheory_CompanionTheory_Ar_Flat_PlaceWeightSmooth_isCompact_unitBlocks
import Theorems.hex_8b.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_Flat_PlaceWeightSmooth_unitBlocks_subset
import Theorems.hex_a0.hex_38.Thm_GlobalTheory_CompanionTheory_Ar_Flat_PlaceWeightSmooth_evC_continuous

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo Topology Filter Set
open scoped Manifold
open GlobalTheory.CompanionTheory.Ar.Flat.PlaceWeightSmooth
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω] {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.Ar.Flat.PlaceWeightSmooth
theorem _root_.solution (y : (Σ k, ι k) → Ω) (φ : F →+* Ω) (σ : F →+* ℂ) :
    IsCompact (overSet y φ σ) := by
  have hset : overSet y φ σ = unitBlocks K ι ∩
      ((⋂ f ∈ mCoordIdeal y, {z : (Σ k, ι k) → ℂ | evC z f = 0}) ∩
        ⋂ a : F, ⋂ d : K → ℕ, ⋂ g : MRing ι, ⋂ h : MRing ι,
          {z : (Σ k, ι k) → ℂ | IsMultiHomog g d → IsMultiHomog h d → aeval y g = φ a * aeval y h →
            evC z g = σ a * evC z h}) := by
    ext z
    simp only [overSet, PtOver, mcPts, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨hu, ⟨_, h1⟩, h2⟩
      exact ⟨hu, h1, h2⟩
    · rintro ⟨hu, h1, h2⟩
      exact ⟨hu, ⟨unitBlocks_subset hu, h1⟩, h2⟩
  rw [hset]
  refine isCompact_unitBlocks.inter_right
    (IsClosed.inter (isClosed_biInter fun f _ => isClosed_eq (evC_continuous f) continuous_const) ?_)
  refine isClosed_iInter fun a => isClosed_iInter fun d => isClosed_iInter fun g =>
    isClosed_iInter fun h => ?_
  by_cases hp : IsMultiHomog g d ∧ IsMultiHomog h d ∧ aeval y g = φ a * aeval y h
  · have hs : {z : (Σ k, ι k) → ℂ | IsMultiHomog g d → IsMultiHomog h d →
        aeval y g = φ a * aeval y h → evC z g = σ a * evC z h} = {z | evC z g = σ a * evC z h} := by
      ext z
      simp only [Set.mem_setOf_eq]
      exact ⟨fun H => H hp.1 hp.2.1 hp.2.2, fun H _ _ _ => H⟩
    rw [hs]
    exact isClosed_eq (evC_continuous g) (continuous_const.mul (evC_continuous h))
  · have hs : {z : (Σ k, ι k) → ℂ | IsMultiHomog g d → IsMultiHomog h d →
        aeval y g = φ a * aeval y h → evC z g = σ a * evC z h} = Set.univ := by
      ext z
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      intro h1 h2 h3
      exact absurd ⟨h1, h2, h3⟩ hp
    rw [hs]
    exact isClosed_univ
end GlobalTheory.CompanionTheory.Ar.Flat.PlaceWeightSmooth

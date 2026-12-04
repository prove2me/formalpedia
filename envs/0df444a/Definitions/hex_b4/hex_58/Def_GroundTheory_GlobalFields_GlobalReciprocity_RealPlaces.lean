-- Prove2me | Definitions.hex_b4.hex_58.Def_GroundTheory_GlobalFields_GlobalReciprocity_RealPlaces
-- name    : GroundTheory_GlobalFields_GlobalReciprocity_RealPlaces
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T09:33:38.281734+00:00
-- url     : https://prove2.me/theorems/b458464f-d3bc-5b11-8ab2-1460cc3dc223
-- title:
--   Real Places
-- statement:
--   Definitions and structural lemmas for Real Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/GlobalReciprocity/RealPlaces.lean

import Mathlib
import Definitions.hex_82.hex_7c.Def_GroundTheory_GlobalFields_GlobalReciprocity_NormSquare
import Definitions.hex_0c.hex_b8.Def_GroundTheory_GlobalFields_GlobalReciprocity_RealPlacesQuadratic
import Definitions.hex_aa.hex_d7.Def_GroundTheory_GlobalFields_NormResidueSymbol_Functorial
import Theorems.hex_e7.hex_fe.Thm_GroundTheory_Global_IdeleClassLimit_of_injective
import Theorems.hex_e8.hex_08.Thm_GroundTheory_Global_IdeleClassLimit_smul_def

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.Global
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion IntermediateField
  GroundTheory.LocalField.Abstract IdeleGroup
open scoped GroundTheory.LocalField.Abstract ComplexConjugate NumberField.LiesOver
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
section SqrtNegOne
variable {F k : Type*} [Field F] [Field k] [Algebra k F]
end SqrtNegOne
section FixedField
variable {F E : Type*} [Field F] [Field E] [Algebra F E]
theorem mem_fixedField_zpowers (τ : E ≃ₐ[F] E) (x : E) :
    x ∈ fixedField (Subgroup.zpowers τ) ↔ τ x = x := by
  rw [mem_fixedField_iff]
  refine ⟨fun h ↦ h τ (Subgroup.mem_zpowers τ), fun h f hf ↦ ?_⟩
  have hle : Subgroup.zpowers τ ≤ MulAction.stabilizer (E ≃ₐ[F] E) x :=
    Subgroup.zpowers_le.2 (by rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]; exact h)
  have h' := hle hf
  rwa [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def] at h'
end FixedField
namespace IdeleClassLimit
open FiniteSubfield
section Fixed
variable {K E : FiniteSubfield} [Fact (K ≤ E)] (τ : E.1 ≃ₐ[K.1] E.1)
def fixedSubfield : FiniteSubfield :=
  ⟨IntermediateField.lift ((fixedField (Subgroup.zpowers τ)).restrictScalars ℚ),
    FiniteDimensional.of_injective
      (IntermediateField.inclusion (IntermediateField.lift_le _)).toLinearMap
      fun _ _ h ↦ (IntermediateField.inclusion (IntermediateField.lift_le _)).injective h⟩
theorem mem_fixedSubfield {x : ℚ̄} :
    x ∈ (fixedSubfield τ).1 ↔ ∃ h : x ∈ E.1, τ ⟨x, h⟩ = ⟨x, h⟩ := by
  change x ∈ IntermediateField.lift ((fixedField (Subgroup.zpowers τ)).restrictScalars ℚ) ↔ _
  constructor
  · intro hx
    have h : x ∈ E.1 := IntermediateField.lift_le _ hx
    refine ⟨h, (mem_fixedField_zpowers τ _).1 ?_⟩
    have h' := (IntermediateField.mem_lift (E := (fixedField (Subgroup.zpowers τ)).restrictScalars ℚ)
      (⟨x, h⟩ : E.1)).1 hx
    exact (IntermediateField.mem_restrictScalars ℚ).1 h'
  · rintro ⟨h, hx⟩
    exact (IntermediateField.mem_lift (E := (fixedField (Subgroup.zpowers τ)).restrictScalars ℚ)
      (⟨x, h⟩ : E.1)).2 ((IntermediateField.mem_restrictScalars ℚ).2
        ((mem_fixedField_zpowers τ _).2 hx))
theorem fixedSubfield_le : fixedSubfield τ ≤ E :=
  show (fixedSubfield τ).1 ≤ E.1 from IntermediateField.lift_le _
theorem le_fixedSubfield : K ≤ fixedSubfield τ := fun x hx ↦
  (mem_fixedSubfield τ).2 ⟨(Fact.out : K ≤ E) hx, τ.commutes (⟨x, hx⟩ : K.1)⟩
instance fact_fixedSubfield_le : Fact (fixedSubfield τ ≤ E) :=
  ⟨fixedSubfield_le τ⟩
instance fact_le_fixedSubfield : Fact (K ≤ fixedSubfield τ) :=
  ⟨le_fixedSubfield τ⟩
variable {τ} (hτ : τ * τ = 1) {i : E.1} (hi : i * i = -1) (hτi : τ i = -i)
include hτ hi hτi
end Fixed
section Main
variable (K L : FiniteSubfield) [hKL : Fact (K ≤ L)]
  [(L.1.fixingSubgroup.subgroupOf K.1.fixingSubgroup).Normal] [IsMulCommutative (L.1 ≃ₐ[K.1] L.1)]
end Main
end IdeleClassLimit
end
end GroundTheory.Global



-- Prove2me | Definitions.hex_0d.hex_85.Def_GroundTheory_LocalFields_NormCorrespondence
-- name    : GroundTheory_LocalFields_NormCorrespondence
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T06:50:49.641002+00:00
-- url     : https://prove2.me/theorems/0d85fd92-8a15-5dac-b0b0-48a5526ca635
-- title:
--   Norm Correspondence
-- statement:
--   Definitions and structural lemmas for Norm Correspondence, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/NormCorrespondence.lean

import Mathlib
import Definitions.hex_4e.hex_94.Def_GroundTheory_LocalFields_LocalArtinMap
import Theorems.hex_68.hex_7f.Thm_GroundTheory_LocalField_exists_range_normUnits_eq
import Theorems.hex_44.hex_91.Thm_GroundTheory_LocalField_isOpen_range_normUnits_and_finiteIndex
import Theorems.hex_c2.hex_79.Thm_GroundTheory_LocalField_range_normUnits_le_range_normUnits_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GroundTheory.LocalField
open Abstract ValuativeRel
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
section Index
end Index
section Lattice
omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [IsSepClosure K Ω] in
theorem mul_comm_of_isAbelianGalois' (L : IntermediateField K Ω) [IsAbelianGalois K L]
    (σ τ : L ≃ₐ[K] L) : σ * τ = τ * σ :=
  mul_comm' σ τ
theorem range_normUnits_le_iff {L L' : IntermediateField K Ω} [FiniteDimensional K L]
    [FiniteDimensional K L'] [IsAbelianGalois K L] [IsAbelianGalois K L'] :
    (normUnits K L).range ≤ (normUnits K L').range ↔ L' ≤ L :=
  range_normUnits_le_range_normUnits_iff (mul_comm_of_isAbelianGalois' L)
    (mul_comm_of_isAbelianGalois' L')
theorem exists_isAbelianGalois_range_normUnits_eq (H : Subgroup Kˣ) [H.FiniteIndex]
    (hH : IsOpen (H : Set Kˣ)) :
    ∃ (L : IntermediateField K Ω) (_ : FiniteDimensional K L) (_ : IsAbelianGalois K L),
      (normUnits K L).range = H := by
  obtain ⟨L, hL, hG, hc, hLH⟩ := exists_range_normUnits_eq (Ω := Ω) H hH
  exact ⟨L, hL, { toIsGalois := hG, toIsMulCommutative := ⟨⟨hc⟩⟩ }, hLH⟩
end Lattice
section OrderIso
variable (K) in

def openFiniteIndexSubgroups : Set (Subgroup Kˣ) :=
  {H | IsOpen (H : Set Kˣ) ∧ H.FiniteIndex}
variable (K Ω) in

def normGroupMap (L : finiteAbelianExtensions K Ω) : openFiniteIndexSubgroups K :=
  have := L.2.1
  ⟨(normUnits K (L : IntermediateField K Ω)).range,
    isOpen_range_normUnits_and_finiteIndex (Ω := Ω) _⟩
theorem normGroupMap_injective : Function.Injective (normGroupMap K Ω) := by
  intro L L' h
  have := L.2.1
  have := L.2.2
  have := L'.2.1
  have := L'.2.2
  have h' : (normUnits K (L : IntermediateField K Ω)).range =
      (normUnits K (L' : IntermediateField K Ω)).range := congrArg Subtype.val h
  exact Subtype.ext (le_antisymm (range_normUnits_le_iff.1 h'.ge) (range_normUnits_le_iff.1 h'.le))
theorem normGroupMap_surjective : Function.Surjective (normGroupMap K Ω) := by
  intro H
  have := H.2.2
  obtain ⟨L, h1, h2, hL⟩ := exists_isAbelianGalois_range_normUnits_eq (Ω := Ω) H.1 H.2.1
  exact ⟨⟨L, h1, h2⟩, Subtype.ext hL⟩
theorem normGroupMap_le_iff {L L' : finiteAbelianExtensions K Ω} :
    normGroupMap K Ω L ≤ normGroupMap K Ω L' ↔ L' ≤ L := by
  have := L.2.1
  have := L.2.2
  have := L'.2.1
  have := L'.2.2
  exact range_normUnits_le_iff
variable (K Ω) in

def normGroupOrderIso : finiteAbelianExtensions K Ω ≃o (openFiniteIndexSubgroups K)ᵒᵈ where
  toEquiv := (Equiv.ofBijective _ ⟨normGroupMap_injective, normGroupMap_surjective⟩).trans
    OrderDual.toDual
  map_rel_iff' := normGroupMap_le_iff
end OrderIso
end GroundTheory.LocalField



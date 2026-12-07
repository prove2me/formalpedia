-- Prove2me | Definitions.hex_df.hex_0d.Def_GroundTheory_GlobalFields_ComplexMultiplication_HilbertClassField
-- name    : GroundTheory_GlobalFields_ComplexMultiplication_HilbertClassField
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:18:20.417079+00:00
-- url     : https://prove2.me/theorems/df0dd4da-71c3-562a-a2ab-6d7e46aa312e
-- title:
--   Hilbert Class Field
-- statement:
--   Definitions and structural lemmas for Hilbert Class Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/HilbertClassField.lean

import Mathlib
import Definitions.hex_15.hex_31.Def_GroundTheory_GlobalFields_ComplexMultiplication_HilbertClassFieldArtin
import Theorems.hex_78.hex_12.Thm_GroundTheory_Global_Elliptic_ELL_j_injective
import Theorems.hex_80.hex_4e.Thm_GroundTheory_Global_Elliptic_ellMulAction_one_smul
import Theorems.hex_4e.hex_45.Thm_GroundTheory_Global_Elliptic_ell_smul_eq_self_iff
import Theorems.hex_b8.hex_a8.Thm_GroundTheory_Global_Elliptic_exists_models_isogenous
import Theorems.hex_5d.hex_d6.Thm_GroundTheory_Global_Elliptic_galClassOf_apply_j
import Theorems.hex_f9.hex_c3.Thm_GroundTheory_Global_Elliptic_galClassOf_eq_artin
import Theorems.hex_8d.hex_fe.Thm_GroundTheory_Global_Elliptic_mem_fixingSubgroup_restrict_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Global
namespace Elliptic
noncomputable section
open NumberField IsDedekindDomain Module IntermediateField WeierstrassCurve GroundTheory.Arith.Abelian
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] (hK : finrank ℚ K = 2)
  [IsTotallyComplex K]
omit [NumberField K] in

theorem mem_fixingSubgroup_adjoin_simple_iff {F E : Type*} [Field F] [Field E] [Algebra F E]
    (α : E) (τ : E ≃ₐ[F] E) : τ ∈ (F⟮α⟯).fixingSubgroup ↔ τ α = α := by
  constructor
  · intro hτ
    exact (mem_fixingSubgroup_iff _ _).1 hτ α (mem_adjoin_simple_self F α)
  · intro hτ
    have hst : τ ∈ MulAction.stabilizer (E ≃ₐ[F] E) α := hτ
    have hle : F⟮α⟯ ≤ fixedField (Subgroup.zpowers τ) := by
      rw [adjoin_simple_le_iff, mem_fixedField_iff]
      intro f hf
      exact (Subgroup.zpowers_le.2 hst) hf
    exact (le_iff_le _ _).1 hle (Subgroup.mem_zpowers τ)
include hK in

theorem adjoin_j_eq_hilbertClassField (x : ELL K) : K⟮ELL.j x⟯ = hilbertClassField K ℂ := by
  classical
  obtain ⟨L, hHL, hLfin, hLgal, hL, E, hEl, hE, hiso⟩ :=
    exists_models_isogenous hK (hilbertClassField K ℂ)
  have key := galClassOf_eq_artin hK L hHL hL E hE hiso
  set a : L := ⟨ELL.j x, hL x⟩
  have hfix : ∀ τ : L ≃ₐ[K] L, τ ∈ (K⟮a⟯).fixingSubgroup ↔ τ ∈ (restrict hHL).fixingSubgroup := by
    intro τ
    rw [mem_fixingSubgroup_restrict_iff, ← (hilbertClassFieldArtinEquiv K ℂ).symm.map_eq_one_iff,
      ← key, mem_fixingSubgroup_adjoin_simple_iff]
    constructor
    · intro h1
      have h2 := galClassOf_apply_j hK L hL τ x
      rw [h1] at h2
      exact (ell_smul_eq_self_iff (algebraMap K ℂ) hK _ x).1 (ELL.j_injective h2.symm)
    · intro h1
      apply Subtype.ext
      rw [galClassOf_apply_j hK L hL τ x, h1, ellMulAction_one_smul]
  have hJH : K⟮a⟯ = restrict hHL :=
    calc K⟮a⟯ = fixedField (fixingSubgroup K⟮a⟯) := (IsGalois.fixedField_fixingSubgroup _).symm
      _ = fixedField (fixingSubgroup (restrict hHL)) := by
        congr 1
        ext τ
        exact hfix τ
      _ = restrict hHL := IsGalois.fixedField_fixingSubgroup _
  have h := congrArg lift hJH
  rwa [lift_adjoin_simple, lift_restrict] at h
include hK in

theorem j_mem_hilbertClassField (x : ELL K) : ELL.j x ∈ hilbertClassField K ℂ := by
  rw [← adjoin_j_eq_hilbertClassField hK x]
  exact mem_adjoin_simple_self K _
include hK in

theorem j_weierstrassCurve_mem_hilbertClassField (Λ : PeriodPair)
    (hΛ : latticeEnd Λ = cmRing (algebraMap K ℂ)) :
    (weierstrassCurve Λ).j ∈ hilbertClassField K ℂ :=
  j_mem_hilbertClassField hK (ellOf (algebraMap K ℂ) Λ hΛ)
end
end Elliptic
end GroundTheory.Global



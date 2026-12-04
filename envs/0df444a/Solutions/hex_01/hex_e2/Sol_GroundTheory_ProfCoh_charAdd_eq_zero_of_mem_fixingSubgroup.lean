-- Prove2me | solution 1 for GroundTheory.ProfCoh.charAdd_eq_zero_of_mem_fixingSubgroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:16:14.432841+00:00
-- url     : https://prove2.me/submissions/c01dd9fa-7f66-4116-b23c-e3bc43e1cf51

import Mathlib
import Definitions.hex_29.hex_e6.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_CupSymbolDefs
import Definitions.hex_e0.hex_da.Def_GroundTheory_ProfiniteCohomology_CyclicCupBrauer
import Definitions.hex_2d.hex_14.Def_GroundTheory_ProfiniteCohomology_CyclicCup
import Definitions.hex_25.hex_56.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_ExistsEqNsmulOfProjEqZero
import Definitions.hex_2d.hex_df.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_CupSymbolUnramified
import Theorems.hex_aa.hex_6e.Thm_GroundTheory_LocalField_Abstract_ProfiniteInteger_mem_multiples
import Theorems.hex_0f.hex_8d.Thm_GroundTheory_LocalField_Abstract_ProfiniteInteger_proj_eq_zero_iff
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_6f.hex_d1.Thm_GroundTheory_ProfCoh_mem_charKer


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory IntermediateField GroundTheory.LocalField ValuativeRel groupCohomology
open GroundTheory.LocalField.Abstract GroundTheory.LocalField.Abstract.ProfiniteInteger
attribute [local instance 2000] Rep.hV2 Submodule.module Submodule.Quotient.module
variable {F Ω : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field Ω] [Algebra F Ω] [IsSepClosure F Ω]
  [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω] [ValuativeExtension F Ω]
variable (ψ : Additive Gal(Ω/F) →ₜ+ QZ)
omit [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω] [ValuativeExtension F Ω]
namespace GroundTheory.ProfCoh
theorem _root_.solution
    (hψ : ∀ g ∈ (unramifiedDegree F Ω).ker, ψ (Additive.ofMul g) = 0) :
    ∀ g ∈ (unramifiedLevel F Ω (charIndex ψ)).fixingSubgroup, ψ (Additive.ofMul g) = 0 := by
  intro g hg
  set n := charIndex ψ
  have hζ := isPrimitiveRoot_unramifiedRoot F Ω n
  have hfix : g (unramifiedRoot F Ω n) = unramifiedRoot F Ω n :=
    hg ⟨_, mem_adjoin_simple_self F (unramifiedRoot F Ω n)⟩
  have hc : ((0 : ℕ) : ZMod n) = unramifiedCoord F g n :=
    (natCast_eq_unramifiedCoord_iff hζ g 0).2 (by rw [pow_zero, pow_one]; exact hfix)
  have hp : proj n (Multiplicative.toAdd (unramifiedDegree F Ω g)) = 0 := by
    rw [proj_toAdd_unramifiedDegree, ← hc, Nat.cast_zero]
  obtain ⟨z, hz⟩ := mem_multiples.1 (proj_eq_zero_iff.1 hp)
  obtain ⟨h, hh⟩ := unramifiedDegree_surjective (K := F) (Ω := Ω) (Multiplicative.ofAdd z)
  have hk : (h ^ (n : ℕ))⁻¹ * g ∈ (unramifiedDegree F Ω).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_pow, hh]
    apply Multiplicative.toAdd.injective
    rw [toAdd_mul, toAdd_inv, toAdd_pow, toAdd_ofAdd, hz, toAdd_one, neg_add_cancel]
  have hn : h ^ (n : ℕ) ∈ charKer (charAdd ψ) := Subgroup.pow_index_mem _ h
  have e1 := hψ _ hk
  have e2 : ψ (Additive.ofMul (h ^ (n : ℕ))) = 0 := by
    have := mem_charKer.1 hn
    exact QZ.toAddCircle.injective (this.trans (map_zero _).symm)
  have : g = h ^ (n : ℕ) * ((h ^ (n : ℕ))⁻¹ * g) := by group
  rw [this, ofMul_mul, map_add, e1, e2, add_zero]
end GroundTheory.ProfCoh

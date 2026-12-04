-- Prove2me | solution 1 for GroundTheory.ProfCoh.CyclotomicLayer.zhatLayerField_le_rootsOfUnityField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:00:07.449684+00:00
-- url     : https://prove2.me/submissions/882833cf-ae26-4e6d-aaaf-443d362f6cd2

import Mathlib
import Definitions.hex_f9.hex_f0.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalDegrees
import Definitions.hex_a9.hex_11.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BrauerSplitLayers
import Theorems.hex_c2.hex_c5.Thm_GroundTheory_ProfCoh_CyclotomicLayer_degreeMod_eq_one_of_mem_fixingSubgroup
import Theorems.hex_a7.hex_ef.Thm_GroundTheory_LocalField_IsUnramifiedSubextension_isGalois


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
open NumberField IntermediateField GroundTheory.Global GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract
  FiniteSubfield IsDedekindDomain
open scoped GroundTheory.LocalField.Abstract Pointwise GroundTheory.Global.SemiLocal
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.ProfCoh.CyclotomicLayer
namespace GroundTheory.ProfCoh.CyclotomicLayer
theorem _root_.solution (q : Nat.Primes) (a : ℕ) :
    zhatLayerField (primePowPNat (q : ℕ) a) ≤ rootsOfUnityField ((q : ℕ) ^ (a + unitsLevel (q : ℕ))) := by
  have : IsGalois ℚ ℚ̄ := IsAlgClosure.isGalois ℚ ℚ̄
  intro x hx
  rw [zhatLayerField, mem_fixedField_iff] at hx
  rw [← InfiniteGalois.fixedField_fixingSubgroup (rootsOfUnityField _), mem_fixedField_iff]
  intro σ hσ
  exact hx σ (MonoidHom.mem_ker.2 (degreeMod_eq_one_of_mem_fixingSubgroup q a hσ))
end GroundTheory.ProfCoh.CyclotomicLayer

-- Prove2me | solution 1 for GroundTheory.Global.IdeleClassLimit.layerField_le_sup_zhatField
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:05:35.460426+00:00
-- url     : https://prove2.me/submissions/e0d533fa-7ea4-4cf8-92e8-45c4f9d0cb0c

import Mathlib
import Definitions.hex_85.hex_77.Def_GroundTheory_GlobalFields_GlobalReciprocity_Layers
import Definitions.hex_82.hex_7c.Def_GroundTheory_GlobalFields_GlobalReciprocity_NormSquare
import Definitions.hex_8b.hex_f5.Def_GroundTheory_GlobalFields_GlobalReciprocity_LocalSurjective
import Definitions.hex_fb.hex_87.Def_GroundTheory_GlobalFields_GlobalReciprocity_DegreeLift
import Definitions.hex_49.hex_ce.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_PowInvariant
import Definitions.hex_5d.hex_1b.Def_GroundTheory_GlobalFields_GlobalReciprocity_FinitePlaces
import Theorems.hex_10.hex_05.Thm_GroundTheory_Global_Cyclotomic_fixingSubgroup_zhatField
import Theorems.hex_18.hex_ef.Thm_GroundTheory_Global_IdeleClassLimit_fixingSubgroup_layerField
import Theorems.hex_51.hex_c7.Thm_GroundTheory_Global_IdeleClassLimit_fixingSubgroup_powerField
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option autoImplicit false

section
namespace GroundTheory.Global
open IsDedekindDomain NumberField IntermediateField GroundTheory.LocalField.Abstract IdeleGroup SemiLocal
open scoped Pointwise GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
namespace IdeleClassLimit
open FiniteSubfield _root_.GroundTheory.Global.Cyclotomic ProfiniteInteger
end IdeleClassLimit
end
end GroundTheory.Global
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IntermediateField GroundTheory.LocalField.Abstract IdeleGroup SemiLocal
open scoped Pointwise GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.IdeleClassLimit
open FiniteSubfield _root_.GroundTheory.Global.Cyclotomic ProfiniteInteger
variable (K L : FiniteSubfield) [hKL : Fact (K ≤ L)]
  [hN : (L.1.fixingSubgroup.subgroupOf K.1.fixingSubgroup).Normal] (m : ℕ+) (s : Gal(ℚ̄/ℚ))
  (hs : s ∈ K.1.fixingSubgroup)
theorem solution {g : ℕ}
    (hm : ∀ k : ℤ, proj m ((k : ℤ̂) * Multiplicative.toAdd (degree s)) = 0 → (g : ℤ) ∣ k)
    (hg : ∀ k : ℤ, (g : ℤ) ∣ k → s ^ k ∈ L.1.fixingSubgroup) :
    (layerField L m).1 ≤ (powerField K L m s hs).1 ⊔ zhatField := by
  have hle : (powerField K L m s hs).1.fixingSubgroup ⊓ degree.ker ≤
      (layerField L m).1.fixingSubgroup := by
    rintro τ ⟨hτS, hτ⟩
    rw [SetLike.mem_coe, fixingSubgroup_powerField] at hτS
    obtain ⟨k, hk⟩ : ∃ k : ℤ, s ^ k * τ ∈ (layerGroup L m : Subgroup Gal(ℚ̄/ℚ)) := by
      obtain ⟨k, u, hu, hτu⟩ := hτS
      refine ⟨-k, ?_⟩
      rw [hτu, zpow_neg, inv_mul_cancel_left]
      exact hu
    rw [fixingSubgroup_layerField]
    have hd : degree (s ^ k * τ) = degree s ^ k := by
      rw [map_mul, MonoidHom.mem_ker.1 hτ, mul_one, map_zpow]
    have hk0 : proj m ((k : ℤ̂) * Multiplicative.toAdd (degree s)) = 0 := by
      have := mem_degreeLevel.1 hk.2
      rwa [hd, toAdd_zpow, zsmul_eq_mul] at this
    have hsk : s ^ k ∈ (layerGroup L m : Subgroup Gal(ℚ̄/ℚ)) := by
      refine ⟨hg k (hm k hk0), mem_degreeLevel.2 ?_⟩
      rwa [map_zpow, toAdd_zpow, zsmul_eq_mul]
    have := mul_mem (inv_mem hsk) hk
    rwa [inv_mul_cancel_left] at this
  rw [← fixingSubgroup_zhatField, ← IntermediateField.fixingSubgroup_sup] at hle
  rw [← InfiniteGalois.fixedField_fixingSubgroup ((powerField K L m s hs).1 ⊔ zhatField)]
  intro x hx
  rw [IntermediateField.mem_fixedField_iff]
  intro τ hτ
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 (hle hτ) x hx

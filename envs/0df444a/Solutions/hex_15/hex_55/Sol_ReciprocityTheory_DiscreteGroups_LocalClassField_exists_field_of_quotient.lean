-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.exists_field_of_quotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:31:31.821133+00:00
-- url     : https://prove2.me/submissions/cb98cb8d-34c7-4eaf-9faa-54ecdc88227c

import Mathlib
import Definitions.hex_ad.hex_83.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsIntEKMulVbar
import Definitions.hex_29.hex_fb.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GalBasic
import Definitions.hex_c5.hex_fc.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_CyclicBr
import Definitions.hex_9b.hex_76.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_EqZeroOfMemBrKerOfCoprime
import Definitions.hex_ff.hex_81.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_EqZeroOfResEqZeroOfCoprime
import Definitions.hex_51.hex_0a.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_BrBound
import Theorems.hex_d6.hex_20.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_subG_eq_of_isOpen
import Theorems.hex_84.hex_a6.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_isOpen_subG
import Theorems.hex_fa.hex_41.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_subG_le_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh Function
variable (p : ℕ) [Fact p.Prime] (K L : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {p K L}
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution (hK : FiniteDimensional ℚ_[p] K) (hL : FiniteDimensional ℚ_[p] L) (h : K ≤ L)
    [(subG p K L).Normal] (N : Subgroup (GalLK p K L)) :
    ∃ K' : IntermediateField ℚ_[p] (PadicAlgCl p), K ≤ K' ∧ K' ≤ L ∧ FiniteDimensional ℚ_[p] K' ∧
      subG p K K' = N.comap (QuotientGroup.mk' (subG p K L)) ∧ degLK p K K' = N.index := by
  have hle : subG p K L ≤ N.comap (QuotientGroup.mk' (subG p K L)) := fun σ hσ => by
    rw [Subgroup.mem_comap]
    have : QuotientGroup.mk' (subG p K L) σ = 1 := (QuotientGroup.eq_one_iff σ).2 hσ
    rw [this]; exact N.one_mem
  obtain ⟨K', h1, h2, h3⟩ := exists_subG_eq_of_isOpen hK (N.comap (QuotientGroup.mk' (subG p K L)))
    (Subgroup.isOpen_mono hle (isOpen_subG hL))
  refine ⟨K', h1, ?_, h2, h3, ?_⟩
  · have := (subG_le_iff (L' := L) h1).1 (h3 ▸ hle)
    rwa [sup_eq_right.2 h] at this
  · show (subG p K K').index = _
    rw [h3, Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective _)]
end ReciprocityTheory.DiscreteGroups.LocalClassField

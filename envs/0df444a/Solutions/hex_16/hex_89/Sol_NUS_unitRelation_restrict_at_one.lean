-- Prove2me | solution 1 for NUS.unitRelation_restrict_at_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:33:45.739087+00:00
-- url     : https://prove2.me/submissions/db587300-9421-4151-9607-6effbc06e321

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_d6.hex_93.Thm_NUS_unitRelation_normalize_at_one
import Theorems.hex_26.hex_98.Thm_NUS_Bernoulli_optionOutcome_none
import Theorems.hex_31.hex_61.Thm_NUS_Bernoulli_optionOutcome_some
import Theorems.hex_75.hex_33.Thm_NUS_Bernoulli_piOptionEquivProd_symm_apply
attribute [local simp] NUS.Bernoulli.optionOutcome_none
attribute [local simp] NUS.Bernoulli.optionOutcome_some
attribute [local simp] NUS.Bernoulli.piOptionEquivProd_symm_apply



set_option autoImplicit false
open NUS
open MinimalNUS
namespace NUS
theorem _root_.solution {V : Type*} [Fintype V] [DecidableEq V]
    {w : V → ℤ} (i : V) (hu : IsUnitRelation w) (hi : w i = 1)
    (T : Finset V) (hiT : i ∉ T) :
    IsUnitRelation (fun v : {v : V // v ∉ T} => w v.1) := by
  rcases unitRelation_normalize_at_one i hu hi with hw | ⟨b, hbi, hw⟩
  · left
    refine ⟨⟨i, hiT⟩, ?_⟩
    funext v
    rw [hw]
    simp [Pi.single_apply, Subtype.ext_iff]
  · by_cases hbT : b ∈ T
    · left
      refine ⟨⟨i, hiT⟩, ?_⟩
      funext v
      rw [hw]
      have hvb : v.1 ≠ b := fun e => v.2 (e ▸ hbT)
      simp [Pi.single_apply, hvb, Subtype.ext_iff]
    · right; left
      refine ⟨⟨i, hiT⟩, ⟨b, hbT⟩, ?_, ?_⟩
      · exact fun e => hbi (congrArg Subtype.val e).symm
      · funext v
        rw [hw]
        simp [Pi.single_apply, Subtype.ext_iff]
end NUS

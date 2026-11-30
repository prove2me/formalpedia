-- Prove2me | solution 1 for UpperTheory.V.K.tensCard
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:55:58.898059+00:00
-- url     : https://prove2.me/submissions/a3d49ea4-4630-42f2-bb66-4007bb2b1580

import Mathlib
import Definitions.hex_07.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LengthEqLengthInvariantsOfTorsionLevels
import Definitions.hex_fd.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_TensSurj
import Definitions.hex_f6.hex_9c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_TensTors
import Definitions.hex_8b.hex_9b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_TensCard
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_56.hex_8d.Thm_UpperTheory_V_K_tensSurj
import Theorems.hex_e2.hex_ff.Thm_UpperTheory_V_K_tensTors


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory.TateLimit
namespace UpperTheory.V.K
theorem _root_.solution :
    ∀ (l : ℕ) [Fact l.Prime] (H : Type) [AddCommGroup H] [Finite (AddCommGroup.torsion H)] (Y : Submodule ℤ_[l] (ℤ_[l] ⊗[ℤ] H)) [Finite Y], Nat.card Y ≤ Nat.card (AddCommGroup.torsion H) := by
  intro l _ H _ _ Y _
  have hT : AddMonoid.IsTorsion (AddCommGroup.torsion H) := fun t => isOfFinAddOrder_of_finite t
  have key : ∀ y : Y, ∃ t : AddCommGroup.torsion H,
      ((1 : ℤ_[l]) ⊗ₜ[ℤ] (t : H) : ℤ_[l] ⊗[ℤ] H) = (y : ℤ_[l] ⊗[ℤ] H) := by
    intro y
    have hy : IsOfFinAddOrder (y : ℤ_[l] ⊗[ℤ] H) := by
      obtain ⟨n, hn, hny⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 (isOfFinAddOrder_of_finite y)
      refine isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, hn, ?_⟩
      have := congrArg Y.subtype hny
      rw [map_nsmul, map_zero] at this
      exact this
    obtain ⟨z, hz⟩ := UpperTheory.V.K.tensTors l H _ hy
    obtain ⟨t, rfl⟩ := UpperTheory.V.K.tensSurj l _ hT z
    refine ⟨t, ?_⟩
    rw [← hz, LinearMap.lTensor_tmul]
    rfl
  choose f hf using key
  refine Nat.card_le_card_of_injective f ?_
  intro a b hab
  apply Subtype.ext
  rw [← hf a, ← hf b, hab]
end UpperTheory.V.K

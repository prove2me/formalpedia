-- Prove2me | solution 1 for UpperTheory.V.UnitaryThreeInertia.TorStep.isLocallyConstant_chr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:13:07.412454+00:00
-- url     : https://prove2.me/submissions/b8b32e5f-89ed-48d0-bada-b1b698d3ea85

import Definitions.hex_fb.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsCharZeroPt
import Definitions.hex_bd.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_TorStep
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right



set_option autoImplicit false
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia
open UpperTheory UpperTheory.V UpperTheory.V.UnitaryThreeInertia UpperTheory.V.UnitaryThreeInertia.TorStep
namespace UpperTheory.V.UnitaryThreeInertia.TorStep
theorem _root_.solution {O D : Type} [CommRing O] [IsLocalRing O] [Group D] [TopologicalSpace D] (Ψ : D →* Oˣ)
    (hΨ : ∀ n : ℕ, IsLocallyConstant fun g => Ideal.Quotient.mk (maximalIdeal O ^ n) (Ψ g : O))
    (A : Type) [CommRing A] [Algebra O A] [IsCO O A] [Finite A] : IsLocallyConstant (chr Ψ A) := by
  obtain ⟨n, hn⟩ : IsNilpotent (maximalIdeal A) := by
    have := IsArtinianRing.isNilpotent_jacobson_bot (R := A)
    rwa [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top] at this
  have hk : ∀ a ∈ maximalIdeal O ^ n, algebraMap O A a = 0 := by
    intro a ha
    have h1 : maximalIdeal O ^ n ≤ (maximalIdeal A ^ n).comap (algebraMap O A) := by
      refine le_trans (Ideal.pow_right_mono (fun y hy => ?_) n) (Ideal.le_comap_pow _ n)
      exact map_nonunit (algebraMap O A) y hy
    have h2 := h1 ha
    rw [hn] at h2
    simpa using h2
  refine IsLocallyConstant.desc _ (Units.val) ?_ Units.val_injective
  exact (hΨ n).comp (Ideal.Quotient.lift _ _ hk)
end UpperTheory.V.UnitaryThreeInertia.TorStep

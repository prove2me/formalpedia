-- Prove2me | solution 1 for UpperTheory.V.UnitaryThreeInertia.Obs.Sm.cob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:56:48.413126+00:00
-- url     : https://prove2.me/submissions/f981156c-c151-4d93-99e8-a87fe97ec472

import Definitions.hex_fb.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsCharZeroPt
import Definitions.hex_80.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_AdRepBaseLiftApply
import Definitions.hex_87.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_TriangularConditionAtLOfFirstOrderDeformation
import Definitions.hex_ef.hex_82.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_LocAtDeformD
import Definitions.hex_05.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_LocAtDeformU
import Definitions.hex_9f.hex_c7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_ExistsSetLift
import Theorems.hex_55.hex_43.Thm_UpperTheory_V_UnitaryThreeInertia_Obs_Sm_ex_add
import Theorems.hex_39.hex_ba.Thm_UpperTheory_V_UnitaryThreeInertia_Obs_Sm_ex_inj
import Theorems.hex_da.hex_65.Thm_UpperTheory_V_UnitaryThreeInertia_Obs_Sm_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia
open UpperTheory UpperTheory.V UpperTheory.V.UnitaryThreeInertia UpperTheory.V.UnitaryThreeInertia.Obs
variable {O R N : Type} [CommRing O] [CommRing R] [IsLocalRing R] [Algebra O R] [AddCommGroup N] [Module O N]
  {D : Type} [Group D]
variable {ε : N →ₗ[O] R}
variable (h : Sm ε) (η : D →* ℤˣ) (Ψ : D →* Oˣ)
namespace UpperTheory.V.UnitaryThreeInertia.Obs
namespace Sm
theorem _root_.solution (hε : Function.Injective ε) (s : D → GG 3 R) (ρ : D →* GG 3 R) (hρ : Red η Ψ ρ)
    (K : D × D → Matrix (Fin 3) (Fin 3) N) (hK : ∀ g g', s g * s g' = h.ex (K (g, g')) * s (g * g'))
    (A : D → Matrix (Fin 3) (Fin 3) N) (hA : ∀ g, s g = h.ex (A g) * ρ g) (g g' : D) :
    act η Ψ g (A g') - A (g * g') + A g = K (g, g') := by
  have e1 : s g * s g' = h.ex (A g + act η Ψ g (A g')) * ρ (g * g') := by
    rw [hA g, hA g', mul_assoc, ← mul_assoc (ρ g), h.conj η Ψ g (ρ g) (hρ.mult g) (hρ.red g),
      mul_assoc, ← map_mul, ← mul_assoc, ← h.ex_add]
  have e2 : s g * s g' = h.ex (K (g, g') + A (g * g')) * ρ (g * g') := by
    rw [hK g g', hA (g * g'), ← mul_assoc, ← h.ex_add]
  have e3 := h.ex_inj hε (mul_right_cancel (e1.symm.trans e2))
  rw [show act η Ψ g (A g') - A (g * g') + A g = A g + act η Ψ g (A g') - A (g * g') by abel, e3,
    add_sub_cancel_right]
end Sm
end UpperTheory.V.UnitaryThreeInertia.Obs

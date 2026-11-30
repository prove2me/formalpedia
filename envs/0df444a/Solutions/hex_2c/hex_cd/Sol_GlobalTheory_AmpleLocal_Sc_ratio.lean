-- Prove2me | solution 1 for GlobalTheory.AmpleLocal.Sc.ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:10:39.034942+00:00
-- url     : https://prove2.me/submissions/da93c94b-b251-45fd-a089-3672396c4864

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsOneAddKill
import Theorems.hex_44.hex_00.Thm_GlobalTheory_AmpleLocal_reg_mono
import Theorems.hex_87.hex_9d.Thm_GlobalTheory_AmpleLocal_reg_congr
import Theorems.hex_e9.hex_45.Thm_GlobalTheory_AmpleLocal_reg_glue
import Theorems.hex_af.hex_87.Thm_GlobalTheory_AmpleLocal_reg_inv
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open GlobalTheory GlobalTheory.AmpleLocal
variable {Z : Scheme.{0}}
variable {ι : Type} {U : ι → Z.Opens} {G : ι → Fn Z}
variable (hU : ∀ z, ∃ i, z ∈ U i) (hG : ∀ i z, IsUnit (G i z))
include hU hG
namespace GlobalTheory.AmpleLocal
namespace Sc
theorem _root_.solution {D W : Z.Opens} {n : ℕ} {F σ : Fn Z} (h : Sc U G W n F) (hσ : Sc U G W n σ) (hD : IsLoc D W σ) :
    F * inv σ ∈ Reg D := by
  refine reg_glue fun z hz => ?_
  obtain ⟨i, hi⟩ := hU z
  have le : D ⊓ U i ≤ W ⊓ U i := inf_le_inf_right _ hD.le
  refine ⟨D ⊓ U i, ⟨hz, hi⟩, reg_congr (mul_mem (reg_mono le (h i)) (reg_inv (reg_mono le (hσ i))
    fun y hy => ((hG i y).pow n).mul (hD.unit hy.1))) fun y _ => ?_⟩
  show G i y ^ n * F y * Ring.inverse (G i y ^ n * σ y) = F y * Ring.inverse (σ y)
  have := Ring.mul_inverse_cancel _ ((hG i y).pow n)
  rw [Ring.mul_inverse_rev]
  linear_combination (F y * Ring.inverse (σ y)) * this
end Sc
end GlobalTheory.AmpleLocal

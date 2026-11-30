-- Prove2me | solution 1 for P2M_LateralTheory_DivDb_EnvStab__lie_conj_7b01d2fcb407
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:53:08.457309+00:00
-- url     : https://prove2.me/submissions/105e5310-5ab1-4575-98a4-8600633b8189

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_c8.hex_75.Def_Development_EtaleCohomology_DivisorCycles_CoeMulInv
import Theorems.hex_d7.hex_33.Thm_P2M_LateralTheory_DivDb_EnvStab__mem_img_00b31aa151fa
import Theorems.hex_58.hex_e4.Thm_P2M_LateralTheory_DivDb_EnvStab__img_cases_d76e7b8922f4
import Theorems.hex_12.hex_01.Thm_P2M_LateralTheory_DivDb_EnvStab__coe_mul_inv_d09cca0c7629

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.EnvStab₂
open LateralTheory.DivDb
variable {Γ C : Type} [Group Γ] [Field C] {N : ℕ}
namespace LateralTheory.DivDb.EnvStab₂
theorem _root_.solution (hC : Chain) (ρ : Γ →* GL (Fin N) C) (g : Γ) (Y : Mat C N) (hY : Y ∈ lie ρ) :
    ((ρ g : GL (Fin N) C) : Mat C N) * Y * ((ρ g⁻¹ : GL (Fin N) C) : Mat C N) ∈ lie ρ := by
  intro f hf
  obtain ⟨f', hev, hd⟩ := hC C N N (conjL (ρ g : Mat C N) (ρ g⁻¹ : Mat C N)) f
  have hf' : f' ∈ Van (img ρ ⊤ : Set (Mat C N)) := by
    intro x hx
    obtain ⟨h, rfl⟩ := img_cases ρ hx
    rw [hev]
    apply hf
    have : conjL (C := C) (N := N) (ρ g : Mat C N) (ρ g⁻¹ : Mat C N) (ρ h : Mat C N)
        = ((ρ (g * h * g⁻¹) : GL (Fin N) C) : Mat C N) := by
      simp [conjL, map_mul, Units.val_mul]
    rw [this]; exact mem_img ρ _
  have h1 : conjL (C := C) (N := N) (ρ g : Mat C N) (ρ g⁻¹ : Mat C N) 1 = 1 := by
    simp only [conjL, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_one]; exact coe_mul_inv ρ g
  have := hd 1 Y
  rw [h1] at this
  show dAt f 1 (conjL (C := C) (N := N) (ρ g : Mat C N) (ρ g⁻¹ : Mat C N) Y) = 0
  rw [← this]
  exact hY f' hf'
end LateralTheory.DivDb.EnvStab₂

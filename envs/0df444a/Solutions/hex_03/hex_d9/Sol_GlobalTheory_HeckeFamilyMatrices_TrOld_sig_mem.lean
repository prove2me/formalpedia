-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.TrOld.sig_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:32:41.563562+00:00
-- url     : https://prove2.me/submissions/d03fff2d-a8a9-4374-8231-68dcf6521f0e

import Mathlib
import Definitions.hex_fe.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlashToGLSmul
import Definitions.hex_5c.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NebentypusOldformTraceToGammaZero
import Theorems.hex_74.hex_5f.Thm_GlobalTheory_HeckeFamilyMatrices_TrOld_mulInv_10
import Theorems.hex_84.hex_7c.Thm_GlobalTheory_HeckeFamilyMatrices_TrOld_mem_iff
import Theorems.hex_bd.hex_01.Thm_GlobalTheory_HeckeFamilyMatrices_TrOld_rep_none_10
import Theorems.hex_38.hex_74.Thm_GlobalTheory_HeckeFamilyMatrices_TrOld_rep_none_11
import Theorems.hex_16.hex_98.Thm_GlobalTheory_HeckeFamilyMatrices_TrOld_rep_some_10
import Theorems.hex_02.hex_e4.Thm_GlobalTheory_HeckeFamilyMatrices_TrOld_rep_some_11
import Theorems.hex_8b.hex_49.Thm_GlobalTheory_HeckeFamilyMatrices_TrOld_rep_10
import Theorems.hex_0f.hex_ed.Thm_GlobalTheory_HeckeFamilyMatrices_TrOld_cop

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm Manifold
noncomputable section
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.TrOld
variable {N l : ℕ} {a b : ℤ} {h : (l : ℤ) * b - N * a = 1}
namespace GlobalTheory.HeckeFamilyMatrices.TrOld
theorem _root_.solution [NeZero l] (hl : l.Prime) (x : SL(2, ℤ)) (hx : x ∈ Gamma0 N) :
    x * (rep N l a b h (sig l x))⁻¹ ∈ Gamma0 (N * l) := by
  have := Fact.mk hl
  have hc : IsCoprime (N : ℤ) l := cop (h := h)
  have hδ : ∀ o, (N : ℤ) ∣ mat (rep N l a b h o) 1 0 := fun o =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (rep_10 o)
  rw [mem_iff] at hx
  rw [mem_iff, mulInv_10]
  push_cast
  apply hc.mul_dvd
  · exact dvd_sub (Dvd.dvd.mul_right hx _) (Dvd.dvd.mul_left (hδ _) _)
  · unfold sig
    split_ifs with hd
    · rw [rep_none_10, rep_none_11]
      simpa using hd
    · rw [rep_some_10, rep_some_11, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hc0 : ((mat x 1 0 : ℤ) : ZMod l) ≠ 0 := by
        rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hu := mul_inv_cancel₀ hc0
      have hl0 : ((l : ℕ) : ZMod l) = 0 := ZMod.natCast_self l
      push_cast
      simp only [ZMod.natCast_zmod_val]
      linear_combination ((N : ZMod l) * ((mat x 1 1 : ℤ) : ZMod l)) * hu +
        (((mat x 1 0 : ℤ) : ZMod l) * (b : ZMod l)) * hl0
end GlobalTheory.HeckeFamilyMatrices.TrOld

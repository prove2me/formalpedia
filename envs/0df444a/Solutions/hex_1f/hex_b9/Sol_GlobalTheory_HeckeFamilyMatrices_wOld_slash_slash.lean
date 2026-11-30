-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.wOld_slash_slash
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:47:32.456678+00:00
-- url     : https://prove2.me/submissions/45b941a8-ce47-4537-b664-f5f8928a29b0

import Mathlib
import Definitions.hex_fe.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlashToGLSmul
import Definitions.hex_a4.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OldformLevelRaisingSlashSlashNebentypus
import Theorems.hex_0d.hex_4c.Thm_GlobalTheory_HeckeFamilyMatrices_oldformLevelRaisingMatrix_det_eq_level
import Theorems.hex_4b.hex_3e.Thm_GlobalTheory_HeckeFamilyMatrices_atkin_lehner_square_mul
import Theorems.hex_41.hex_ce.Thm_GlobalTheory_HeckeFamilyMatrices_wSqOld_mem
import Theorems.hex_9e.hex_82.Thm_GlobalTheory_HeckeFamilyMatrices_wSqOld_entry
import Theorems.hex_be.hex_97.Thm_GlobalTheory_HeckeFamilyMatrices_slash_SL_eq
import Theorems.hex_3f.hex_d5.Thm_GlobalTheory_HeckeFamilyMatrices_slash_toGL_smul
import Theorems.hex_b9.hex_54.Thm_GlobalTheory_HeckeFamilyMatrices_toGL_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.HeckeFamilyMatrices UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm Manifold
open GlobalTheory GlobalTheory.HeckeFamilyMatrices
namespace GlobalTheory.HeckeFamilyMatrices
theorem _root_.solution (N l : ℕ) (k : ℤ) (a b : ℤ) (h : (l : ℤ) * b - N * a = 1) (χ : DirichletCharacter ℂ N)
    (G : ℍ → ℂ) (hl : 0 < l) (hG : ChiInv k N (N * l) χ G) :
    (G ∣[k] toGL (wOld N l a b)) ∣[k] toGL (wOld N l a b) = ((l : ℂ) ^ (k - 2) * χ (b : ZMod N)) • G := by
  have hd : (wOld N l a b).det ≠ 0 := by rw [oldformLevelRaisingMatrix_det_eq_level N l a b h]; exact_mod_cast hl.ne'
  have hM : 0 < (mat (wSqOld N l a b h)).det := by simp [mat]
  rw [← SlashAction.slash_mul, ← toGL_mul _ _ hd hd, atkin_lehner_square_mul N l a b h, slash_toGL_smul k l hl _ hM,
    ← slash_SL_eq, hG _ (wSqOld_mem N l a b h), wSqOld_entry, smul_smul]
end GlobalTheory.HeckeFamilyMatrices

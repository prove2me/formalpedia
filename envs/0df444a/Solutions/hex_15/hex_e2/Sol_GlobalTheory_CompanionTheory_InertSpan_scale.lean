-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.InertSpan.scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-24T19:21:22.420569+00:00
-- url     : https://prove2.me/submissions/e3050e06-b03d-4186-9de2-0583b8f8fe81

import Mathlib
import Definitions.hex_b9.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasLenOfLatLen
import Definitions.hex_fc.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_SpanEquality
import Theorems.hex_80.hex_9e.Thm_GlobalTheory_CompanionTheory_InertSpan_blockVector_first
import Theorems.hex_ba.hex_b9.Thm_GlobalTheory_CompanionTheory_InertSpan_blockVector_middle
import Theorems.hex_29.hex_33.Thm_GlobalTheory_CompanionTheory_InertSpan_blockVector_last
import Theorems.hex_49.hex_f0.Thm_GlobalTheory_CompanionTheory_InertSpan_vec_ext
import Theorems.hex_b4.hex_dd.Thm_GlobalTheory_CompanionTheory_InertSpan_blockMatrix_first
import Theorems.hex_88.hex_7e.Thm_GlobalTheory_CompanionTheory_InertSpan_blockMatrix_middle
import Theorems.hex_f7.hex_c8.Thm_GlobalTheory_CompanionTheory_InertSpan_blockMatrix_last
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_d5.hex_e2.Thm_GlobalTheory_InertZeta_blk_last
import Theorems.hex_96.hex_6a.Thm_GlobalTheory_InertZeta_blk_mid
import Theorems.hex_58.hex_4d.Thm_GlobalTheory_InertZeta_blk_zero
import Theorems.hex_94.hex_6b.Thm_GlobalTheory_InertZeta_val_mid
import Theorems.hex_7d.hex_c7.Thm_GlobalTheory_UnitarySwap_mem_int
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf
attribute [local simp] GlobalTheory.InertZeta.blk_last
attribute [local simp] GlobalTheory.InertZeta.blk_mid
attribute [local simp] GlobalTheory.InertZeta.blk_zero
attribute [local simp] GlobalTheory.InertZeta.val_mid


attribute [local simp] GlobalTheory.CompanionTheory.InertSpan.blockVector_first
attribute [local simp] GlobalTheory.CompanionTheory.InertSpan.blockVector_middle
attribute [local simp] GlobalTheory.CompanionTheory.InertSpan.blockVector_last
attribute [local simp] GlobalTheory.CompanionTheory.InertSpan.blockMatrix_first
attribute [local simp] GlobalTheory.CompanionTheory.InertSpan.blockMatrix_middle
attribute [local simp] GlobalTheory.CompanionTheory.InertSpan.blockMatrix_last

set_option autoImplicit false
noncomputable section
open Formalism.UG Matrix GlobalTheory.InertZeta
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.InertSpan
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {N : ℕ}
namespace GlobalTheory.CompanionTheory.InertSpan
theorem _root_.solution (R : Submodule (intL L) (Fin (N + 2) → L)) {w t : L} (hw : w ≠ 0)
    (hv : Valued.v t ≤ Valued.v w) (h : vec3 (0 : L) 0 w ∈ R) : vec3 (0 : L) 0 t ∈ R := by
  have hi : t / w ∈ intL L := by
    rw [GlobalTheory.UnitarySwap.mem_int, map_div₀]
    exact div_le_one_of_le₀ hv zero_le'
  have e : vec3 (0 : L) (0 : Fin N → L) t = (t / w) • vec3 (0 : L) (0 : Fin N → L) w :=
    vec_ext (by simp) (fun j => by simp) (by simp [hw])
  rw [e]
  exact R.smul_mem ⟨t / w, hi⟩ h
end GlobalTheory.CompanionTheory.InertSpan

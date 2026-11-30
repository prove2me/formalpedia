-- Prove2me | solution 1 for GlobalTheory.InertZeta.HasLen.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-24T18:04:42.177577+00:00
-- url     : https://prove2.me/submissions/10338ba9-7388-42aa-956f-fecf6eaea13d

import Mathlib
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_f0.hex_76.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemSiegelOfIffRightAct
import Definitions.hex_3c.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiJMulApply
import Definitions.hex_b9.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasLenOfLatLen
import Theorems.hex_2c.hex_c6.Thm_GlobalTheory_InertZeta_IsInt_v_det_le
import Theorems.hex_26.hex_c6.Thm_GlobalTheory_InertZeta_IsFrac_v_det_le
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.UG Matrix MeasureTheory GlobalTheory.SatakeWeyl
open GlobalTheory GlobalTheory.InertZeta
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}
namespace GlobalTheory.InertZeta
namespace HasLen
theorem _root_.solution {g : Matrix (Fin n) (Fin n) L} {k k' : ℕ} (h : HasLen g k) (h' : HasLen g k') : k = k' := by
  obtain ⟨U, V, C, h, e⟩ := h
  obtain ⟨U', V', C', h', e'⟩ := h'
  have := le_antisymm (h.v_det_le h') (h'.v_det_le h)
  rw [e, e', WithZero.exp_inj] at this
  omega
end HasLen
end GlobalTheory.InertZeta

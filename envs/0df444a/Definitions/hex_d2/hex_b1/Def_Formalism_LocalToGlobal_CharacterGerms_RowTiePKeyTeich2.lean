-- Prove2me | Definitions.hex_d2.hex_b1.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyTeich2
-- name    : Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyTeich2
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T05:34:14.663221+00:00
-- url     : https://prove2.me/theorems/d2b1887b-0b44-5334-9840-739ae133418d
-- title:
--   Row Tie PKey Teich2
-- statement:
--   Definitions and structural lemmas for Row Tie PKey Teich2, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePKeyTeich2.lean

import Definitions.hex_81.hex_34.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyTeichDef
import Theorems.hex_44.hex_5e.Thm_Formalism_BaseCaseIdentities_OrdGE_add
import Theorems.hex_95.hex_5c.Thm_Formalism_BaseCaseIdentities_OrdGE_mono
import Theorems.hex_db.hex_a2.Thm_Formalism_BaseCaseIdentities_OrdGE_mul
import Theorems.hex_ca.hex_49.Thm_Formalism_BaseCaseIdentities_OrdGE_neg
import Theorems.hex_fc.hex_59.Thm_Formalism_BaseCaseIdentities_OrdGE_sum
import Theorems.hex_06.hex_48.Thm_Formalism_BaseCaseIdentities_OrdGE_zero
import Theorems.hex_8c.hex_c7.Thm_Formalism_G_LogCR_Agree_mono
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_ee.hex_f8.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_Ord_mono
import Theorems.hex_95.hex_2c.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_TendsS_add
import Theorems.hex_18.hex_45.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_Tends_neg
import Theorems.hex_6f.hex_4e.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_add
import Theorems.hex_8d.hex_e7.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mono
import Theorems.hex_d3.hex_c3.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul
import Theorems.hex_ba.hex_0e.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_neg
import Theorems.hex_45.hex_6b.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_one
import Theorems.hex_2c.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_sum
import Theorems.hex_56.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.FormalSeriesBounds
namespace RowTiePKeyTeich
open RowTiePKey RowTiePE0
section Lim
variable {C : Type} [Field C] {V : VF C} {n : ℕ}
def IntM (V : VF C) (n : ℕ) : Subring (Matrix (Fin n) (Fin n) C) where
  carrier := {M | ∀ i j, V.Ge 0 (M i j)}
  mul_mem' := fun {a b} ha hb i j => by
    simp only [Matrix.mul_apply]
    exact VF.Ge.sum fun m _ => ((ha i m).mul (hb m j)).mono (by norm_num)
  one_mem' := fun i j => by
    by_cases h : i = j
    · simp only [Matrix.one_apply, h, if_true]; exact VF.Ge.one
    · simp only [Matrix.one_apply, h, if_false]; exact VF.Ge.zero 0
  add_mem' := fun {a b} ha hb i j => (ha i j).add (hb i j)
  zero_mem' := fun _ _ => VF.Ge.zero 0
  neg_mem' := fun {a} ha i j => (ha i j).neg
end Lim
end RowTiePKeyTeich
end Formalism.L2.FormalSeriesBounds



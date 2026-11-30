-- Prove2me | Definitions.hex_16.hex_0e.Def_Sensitivity213981Formal_Packed5591Checks
-- name    : Sensitivity213981Formal_Packed5591Checks
-- status  : Definition
-- author  : @yousofy
-- created : 2026-10-26T21:16:28.617686+00:00
-- url     : https://prove2.me/theorems/160ec08a-51b4-4fc6-aee4-2863e9b3f2f7
-- title:
--   Packed5591 Checks — sensitivity certificate definitions
-- statement:
--   The definitions for Packed5591 Checks in the Boolean sensitivity construction. This interface preserves the data, predicates, finite structures, and essential constructor facts of the verified source module. All variables, indexing types, and numerical constants have the meanings specified by these definitions. The subsequent certificate theorems establish the required bounds; this interface adds no unproved assumptions.
--
--   The principal source declarations are `Sensitivity5591Packed.checked_blocks`, `Sensitivity5591Packed.checked_all`, `Sensitivity5591Packed.euler_correct`, `Sensitivity5591Packed.intersection_bound`.
-- source:
--   https://chatgpt.com/library?file_id=libfile_431310a5a24c81918d3f7bda6cf4262b&account_id=personal; verified archive SHA-256 15679de91204c2f0619380925cb21f560610f5a2467627ac5de8715f34ff3ddd; Packed5591Checks.lean, lines 1–114.

import Definitions.hex_f0.hex_a4.Def_Sensitivity213981Formal_Namespaces
import Definitions.hex_a8.hex_3f.Def_Sensitivity213981Formal_NamespacesComplete
import Definitions.hex_57.hex_ab.Def_Sensitivity213981Formal_Packed5591Check00
import Definitions.hex_d9.hex_0c.Def_Sensitivity213981Formal_Packed5591Check01
import Definitions.hex_d5.hex_7a.Def_Sensitivity213981Formal_Packed5591Check02
import Definitions.hex_da.hex_80.Def_Sensitivity213981Formal_Packed5591Check03
import Definitions.hex_91.hex_64.Def_Sensitivity213981Formal_Packed5591Check04
import Definitions.hex_16.hex_34.Def_Sensitivity213981Formal_Packed5591Check05
import Definitions.hex_2b.hex_92.Def_Sensitivity213981Formal_Packed5591Check06
import Definitions.hex_ca.hex_29.Def_Sensitivity213981Formal_Packed5591Check07
import Definitions.hex_8e.hex_99.Def_Sensitivity213981Formal_Packed5591Check08
import Definitions.hex_a3.hex_4e.Def_Sensitivity213981Formal_Packed5591Check09
import Definitions.hex_57.hex_60.Def_Sensitivity213981Formal_Packed5591Check10
import Definitions.hex_c5.hex_5d.Def_Sensitivity213981Formal_Packed5591Check11
import Definitions.hex_0f.hex_9a.Def_Sensitivity213981Formal_Packed5591Check12
import Definitions.hex_5f.hex_87.Def_Sensitivity213981Formal_Packed5591Check13
import Definitions.hex_cf.hex_ad.Def_Sensitivity213981Formal_Packed5591Check14
import Definitions.hex_ba.hex_04.Def_Sensitivity213981Formal_Packed5591Check15
import Definitions.hex_91.hex_58.Def_Sensitivity213981Formal_Packed5591Check16
import Definitions.hex_1d.hex_6c.Def_Sensitivity213981Formal_Packed5591Check17
import Definitions.hex_9f.hex_8a.Def_Sensitivity213981Formal_Packed5591Check18
import Definitions.hex_7d.hex_34.Def_Sensitivity213981Formal_Packed5591Check19
import Definitions.hex_09.hex_2d.Def_Sensitivity213981Formal_Packed5591Check20
import Definitions.hex_69.hex_3d.Def_Sensitivity213981Formal_Packed5591Check21
import Definitions.hex_c3.hex_a9.Def_Sensitivity213981Formal_Packed5591Check22
import Definitions.hex_f2.hex_19.Def_Sensitivity213981Formal_Packed5591Check23
import Definitions.hex_9f.hex_c7.Def_Sensitivity213981Formal_Packed5591Check24
import Definitions.hex_19.hex_db.Def_Sensitivity213981Formal_Packed5591Check25
import Definitions.hex_bf.hex_80.Def_Sensitivity213981Formal_Packed5591Check26
import Definitions.hex_8e.hex_8a.Def_Sensitivity213981Formal_Packed5591Check27
import Definitions.hex_18.hex_e1.Def_Sensitivity213981Formal_Packed5591Check28
import Definitions.hex_dc.hex_62.Def_Sensitivity213981Formal_Packed5591Check29
import Definitions.hex_1c.hex_a5.Def_Sensitivity213981Formal_Packed5591Check30
import Definitions.hex_df.hex_47.Def_Sensitivity213981Formal_Packed5591Check31
import Definitions.hex_58.hex_7d.Def_Sensitivity213981Formal_Packed5591Check32
import Definitions.hex_4c.hex_e8.Def_Sensitivity213981Formal_Packed5591Check33
import Definitions.hex_b6.hex_d6.Def_Sensitivity213981Formal_Packed5591Check34
import Definitions.hex_db.hex_a9.Def_Sensitivity213981Formal_Packed5591Check35
import Definitions.hex_48.hex_e0.Def_Sensitivity213981Formal_Packed5591Check36
import Definitions.hex_48.hex_be.Def_Sensitivity213981Formal_Packed5591Check37
import Definitions.hex_70.hex_53.Def_Sensitivity213981Formal_Packed5591Check38
import Definitions.hex_fd.hex_2d.Def_Sensitivity213981Formal_Packed5591Check39
import Definitions.hex_6f.hex_f7.Def_Sensitivity213981Formal_Packed5591Check40
import Definitions.hex_25.hex_5f.Def_Sensitivity213981Formal_Packed5591Check41
import Definitions.hex_1c.hex_77.Def_Sensitivity213981Formal_Packed5591Check42
import Definitions.hex_10.hex_6c.Def_Sensitivity213981Formal_Packed5591Check43
import Definitions.hex_03.hex_e4.Def_SensitivityCampaign
import Definitions.hex_64.hex_1a.Def_SensitivitySeparation
import Init.Data.Nat.Bitwise.Lemmas
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace Sensitivity213981Formal
section

set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Sensitivity5591Packed

theorem checked_blocks:∀b:Fin 44,checkRange (128*b.val) (min 128 (5591-128*b.val))=true:=by
  intro b
  fin_cases b
  · exact checked_0
  · exact checked_1
  · exact checked_2
  · exact checked_3
  · exact checked_4
  · exact checked_5
  · exact checked_6
  · exact checked_7
  · exact checked_8
  · exact checked_9
  · exact checked_10
  · exact checked_11
  · exact checked_12
  · exact checked_13
  · exact checked_14
  · exact checked_15
  · exact checked_16
  · exact checked_17
  · exact checked_18
  · exact checked_19
  · exact checked_20
  · exact checked_21
  · exact checked_22
  · exact checked_23
  · exact checked_24
  · exact checked_25
  · exact checked_26
  · exact checked_27
  · exact checked_28
  · exact checked_29
  · exact checked_30
  · exact checked_31
  · exact checked_32
  · exact checked_33
  · exact checked_34
  · exact checked_35
  · exact checked_36
  · exact checked_37
  · exact checked_38
  · exact checked_39
  · exact checked_40
  · exact checked_41
  · exact checked_42
  · exact checked_43

theorem checked_all(v:Fin 5591):checkAt v.val=true:=by
  have hb:v.val/128< 44:=by omega
  have h:=checked_blocks ⟨v.val/128,hb⟩
  change checkRange (128*(v.val/128)) (min 128 (5591-128*(v.val/128)))=true at h
  apply checkRange_sound _ _ h v.val <;> omega

theorem euler_correct(v:Fin 5591):decide (euler v.val=1)=base.testBit (16*v.val):=by
  have h:=(Bool.and_eq_true_iff.mp (checked_all v)).1
  exact beq_iff_eq.mp h

theorem intersection_bound(v:Fin 5591)(hv:2≤ v.val):intersection v.val%65535≤ 800:=by
  have h:=(Bool.and_eq_true_iff.mp (checked_all v)).2
  simpa only [checkAt,if_neg (by omega : ¬ v.val< 2),decide_eq_true_eq] using h

end Sensitivity5591Packed



end
end Sensitivity213981Formal



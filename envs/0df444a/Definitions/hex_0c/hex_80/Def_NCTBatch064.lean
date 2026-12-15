-- Prove2me | Definitions.hex_0c.hex_80.Def_NCTBatch064
-- name    : NCTBatch064
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:24:30.031815+00:00
-- url     : https://prove2.me/theorems/0c8000b6-3ce8-5614-9857-8efbe86467db
-- title:
--   One step of the interpreter
-- statement:
--   The evaluation machine has finitely many forms of transition. The one-step simulation realizes the prescribed update of the coded configuration and accounts for its cost on the multitape interpreter.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/TM/Interp/Step.lean

import Definitions.hex_4d.hex_b7.Def_NCTBatch064B
import Definitions.hex_a2.hex_5a.Def_NCTBatch064C

/- MIPRE.TM.Interp.Step -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# One step of the evaluation machine

The representation of a configuration of the CEK machine on the tapes (`RepOf`), the
dispatcher, and, for each case of `Machine.step`, the run of the case program from the
representation of `m` to that of `step m`, charging `stepCost m` (`StepTo`), or halting
silently when the budget is short.
-/

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false

namespace MIPRE.TM.Interp

open Turing MultiInputTM Phase MIPRE.Cost MIPRE.Cost.Machine

variable {input : Fin 7 → List Sym}

/-! ## `ret` to a `loop1` frame -/

theorem case_retLoopNil {c : Cfg input} {ds : WT → TapeSt} (hd : Desc c (at_ .retLoop1 0) ds)
    {b : Prog} {env env' : Env} {k : List Frame} {r : ℕ}
    (hr : RepOf ds ⟨.ret .nil, env, .loop1 b env' :: k⟩ r 1 ((kontRepr k).length + 1)) :
    PreTo c (caseBound ⟨.ret .nil, env, .loop1 b env' :: k⟩ (ds X).l.length) (at_ .retLoopNil 11)
      ⟨.ret .nil, env', k⟩ r (ctrlRepr (.ret .nil)).length (kontRepr k).length
      ((ds X).l.length + sz ⟨.ret .nil, env, .loop1 b env' :: k⟩) := by
  obtain ⟨g, hds⟩ := hr.eq
  have hX := hr.scratch
  rw [hds] at hd
  simp only [kontRepr_cons', frameBody_loop1] at hd
  try simp only [Function.update_idem, Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Nat.reduceAdd, C_ne_E, C_ne_K, C_ne_X, C_ne_CNT, C_ne_BUD, E_ne_C, E_ne_K, E_ne_X, E_ne_CNT, E_ne_BUD, K_ne_C, K_ne_E, K_ne_X, K_ne_CNT, K_ne_BUD, X_ne_C, X_ne_E, X_ne_K, X_ne_CNT, X_ne_BUD, CNT_ne_C, CNT_ne_E, CNT_ne_K, CNT_ne_X, CNT_ne_BUD, BUD_ne_C, BUD_ne_E, BUD_ne_K, BUD_ne_X, BUD_ne_CNT, overwrite_zero, overwrite_cons_succ, overwrite_cons_one_add, overwrite_append_nil', overwrite_append', List.cons_append, List.nil_append, List.append_nil, List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_append, List.length_nil, List.length_singleton, length_S, length_S_ofNat, Nat.add_zero, Nat.zero_add, List.drop_left', Nat.add_sub_cancel, Data.size_nil, Data.size_cons, Data.size_ofNat, S_cons, S_nil, ctrlRepr_var, ctrlRepr_nil, ctrlRepr_cons, ctrlRepr_elim, ctrlRepr_let, ctrlRepr_loop, ctrlRepr_const, ctrlRepr_ret] at hd
  obtain ⟨c₁, hr₁, hd₁⟩ := D_branch_taken rfl hd (by simp)
  obtain ⟨c₂, hr₂, hd₂⟩ := D_move_right rfl (by decide) hd₁
  try simp only [Function.update_idem, Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Nat.reduceAdd, C_ne_E, C_ne_K, C_ne_X, C_ne_CNT, C_ne_BUD, E_ne_C, E_ne_K, E_ne_X, E_ne_CNT, E_ne_BUD, K_ne_C, K_ne_E, K_ne_X, K_ne_CNT, K_ne_BUD, X_ne_C, X_ne_E, X_ne_K, X_ne_CNT, X_ne_BUD, CNT_ne_C, CNT_ne_E, CNT_ne_K, CNT_ne_X, CNT_ne_BUD, BUD_ne_C, BUD_ne_E, BUD_ne_K, BUD_ne_X, BUD_ne_CNT, overwrite_zero, overwrite_cons_succ, overwrite_cons_one_add, overwrite_append_nil', overwrite_append', List.cons_append, List.nil_append, List.append_nil, List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_append, List.length_nil, List.length_singleton, length_S, length_S_ofNat, Nat.add_zero, Nat.zero_add, List.drop_left', Nat.add_sub_cancel, Data.size_nil, Data.size_cons, Data.size_ofNat, S_cons, S_nil, ctrlRepr_var, ctrlRepr_nil, ctrlRepr_cons, ctrlRepr_elim, ctrlRepr_let, ctrlRepr_loop, ctrlRepr_const, ctrlRepr_ret] at hd₂
  obtain ⟨n₃, hn₃, c₃, hr₃, hd₃⟩ := D_skipTree rfl (by decide) (by decide) hd₂ (by simp <;> omega)
    (v := b.toData) (l₁ := kontRepr k ++ [.one, .one]) (l₂ := [.en] ++ envRepr env' ++ [.fr])
    (by simp [List.append_assoc]) (by simp <;> omega)
  try simp only [Function.update_idem, Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Nat.reduceAdd, C_ne_E, C_ne_K, C_ne_X, C_ne_CNT, C_ne_BUD, E_ne_C, E_ne_K, E_ne_X, E_ne_CNT, E_ne_BUD, K_ne_C, K_ne_E, K_ne_X, K_ne_CNT, K_ne_BUD, X_ne_C, X_ne_E, X_ne_K, X_ne_CNT, X_ne_BUD, CNT_ne_C, CNT_ne_E, CNT_ne_K, CNT_ne_X, CNT_ne_BUD, BUD_ne_C, BUD_ne_E, BUD_ne_K, BUD_ne_X, BUD_ne_CNT, overwrite_zero, overwrite_cons_succ, overwrite_cons_one_add, overwrite_append_nil', overwrite_append', List.cons_append, List.nil_append, List.append_nil, List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_append, List.length_nil, List.length_singleton, length_S, length_S_ofNat, Nat.add_zero, Nat.zero_add, List.drop_left', Nat.add_sub_cancel, Data.size_nil, Data.size_cons, Data.size_ofNat, S_cons, S_nil, ctrlRepr_var, ctrlRepr_nil, ctrlRepr_cons, ctrlRepr_elim, ctrlRepr_let, ctrlRepr_loop, ctrlRepr_const, ctrlRepr_ret] at hd₃
  obtain ⟨c₄, hr₄, hd₄⟩ := D_move_right rfl (by decide) hd₃
  try simp only [Function.update_idem, Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Nat.reduceAdd, C_ne_E, C_ne_K, C_ne_X, C_ne_CNT, C_ne_BUD, E_ne_C, E_ne_K, E_ne_X, E_ne_CNT, E_ne_BUD, K_ne_C, K_ne_E, K_ne_X, K_ne_CNT, K_ne_BUD, X_ne_C, X_ne_E, X_ne_K, X_ne_CNT, X_ne_BUD, CNT_ne_C, CNT_ne_E, CNT_ne_K, CNT_ne_X, CNT_ne_BUD, BUD_ne_C, BUD_ne_E, BUD_ne_K, BUD_ne_X, BUD_ne_CNT, overwrite_zero, overwrite_cons_succ, overwrite_cons_one_add, overwrite_append_nil', overwrite_append', List.cons_append, List.nil_append, List.append_nil, List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_append, List.length_nil, List.length_singleton, length_S, length_S_ofNat, Nat.add_zero, Nat.zero_add, List.drop_left', Nat.add_sub_cancel, Data.size_nil, Data.size_cons, Data.size_ofNat, S_cons, S_nil, ctrlRepr_var, ctrlRepr_nil, ctrlRepr_cons, ctrlRepr_elim, ctrlRepr_let, ctrlRepr_loop, ctrlRepr_const, ctrlRepr_ret] at hd₄
  obtain ⟨c₅, hr₅, hd₅⟩ := D_rewind rfl (by decide) hd₄ (by simp <;> omega)
  try simp only [Function.update_idem, Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Nat.reduceAdd, C_ne_E, C_ne_K, C_ne_X, C_ne_CNT, C_ne_BUD, E_ne_C, E_ne_K, E_ne_X, E_ne_CNT, E_ne_BUD, K_ne_C, K_ne_E, K_ne_X, K_ne_CNT, K_ne_BUD, X_ne_C, X_ne_E, X_ne_K, X_ne_CNT, X_ne_BUD, CNT_ne_C, CNT_ne_E, CNT_ne_K, CNT_ne_X, CNT_ne_BUD, BUD_ne_C, BUD_ne_E, BUD_ne_K, BUD_ne_X, BUD_ne_CNT, overwrite_zero, overwrite_cons_succ, overwrite_cons_one_add, overwrite_append_nil', overwrite_append', List.cons_append, List.nil_append, List.append_nil, List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_append, List.length_nil, List.length_singleton, length_S, length_S_ofNat, Nat.add_zero, Nat.zero_add, List.drop_left', Nat.add_sub_cancel, Data.size_nil, Data.size_cons, Data.size_ofNat, S_cons, S_nil, ctrlRepr_var, ctrlRepr_nil, ctrlRepr_cons, ctrlRepr_elim, ctrlRepr_let, ctrlRepr_loop, ctrlRepr_const, ctrlRepr_ret] at hr₅ hd₅
  obtain ⟨c₆, hr₆, hd₆⟩ := D_copyUntil rfl (by decide) (by decide) hd₅
    (l₁ := kontRepr k ++ [.one, .one] ++ S b.toData ++ [.en]) (w := envRepr env') (l₂ := [.fr])
    (by simp [List.append_assoc]) (by simp <;> omega) (mem_envRepr_ne_fr env') rfl (by simp <;> omega)
  try simp only [Function.update_idem, Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Nat.reduceAdd, C_ne_E, C_ne_K, C_ne_X, C_ne_CNT, C_ne_BUD, E_ne_C, E_ne_K, E_ne_X, E_ne_CNT, E_ne_BUD, K_ne_C, K_ne_E, K_ne_X, K_ne_CNT, K_ne_BUD, X_ne_C, X_ne_E, X_ne_K, X_ne_CNT, X_ne_BUD, CNT_ne_C, CNT_ne_E, CNT_ne_K, CNT_ne_X, CNT_ne_BUD, BUD_ne_C, BUD_ne_E, BUD_ne_K, BUD_ne_X, BUD_ne_CNT, overwrite_zero, overwrite_cons_succ, overwrite_cons_one_add, overwrite_append_nil', overwrite_append', List.cons_append, List.nil_append, List.append_nil, List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_append, List.length_nil, List.length_singleton, length_S, length_S_ofNat, Nat.add_zero, Nat.zero_add, List.drop_left', Nat.add_sub_cancel, Data.size_nil, Data.size_cons, Data.size_ofNat, S_cons, S_nil, ctrlRepr_var, ctrlRepr_nil, ctrlRepr_cons, ctrlRepr_elim, ctrlRepr_let, ctrlRepr_loop, ctrlRepr_const, ctrlRepr_ret] at hd₆
  obtain ⟨c₇, hr₇, hd₇⟩ := D_eraseRight rfl (by decide) hd₆ (by simp <;> omega)
    (by simp only [Function.update_self, List.drop_left']; exact drop_env_ne_fr env _)
  try simp only [Function.update_idem, Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Nat.reduceAdd, C_ne_E, C_ne_K, C_ne_X, C_ne_CNT, C_ne_BUD, E_ne_C, E_ne_K, E_ne_X, E_ne_CNT, E_ne_BUD, K_ne_C, K_ne_E, K_ne_X, K_ne_CNT, K_ne_BUD, X_ne_C, X_ne_E, X_ne_K, X_ne_CNT, X_ne_BUD, CNT_ne_C, CNT_ne_E, CNT_ne_K, CNT_ne_X, CNT_ne_BUD, BUD_ne_C, BUD_ne_E, BUD_ne_K, BUD_ne_X, BUD_ne_CNT, overwrite_zero, overwrite_cons_succ, overwrite_cons_one_add, overwrite_append_nil', overwrite_append', List.cons_append, List.nil_append, List.append_nil, List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_append, List.length_nil, List.length_singleton, length_S, length_S_ofNat, Nat.add_zero, Nat.zero_add, List.drop_left', Nat.add_sub_cancel, Data.size_nil, Data.size_cons, Data.size_ofNat, S_cons, S_nil, ctrlRepr_var, ctrlRepr_nil, ctrlRepr_cons, ctrlRepr_elim, ctrlRepr_let, ctrlRepr_loop, ctrlRepr_const, ctrlRepr_ret] at hr₇ hd₇
  simp only [List.take_left'] at hd₇
  obtain ⟨c₈, hr₈, hd₈⟩ := D_move_right rfl (by decide) hd₇
  try simp only [Function.update_idem, Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Nat.reduceAdd, C_ne_E, C_ne_K, C_ne_X, C_ne_CNT, C_ne_BUD, E_ne_C, E_ne_K, E_ne_X, E_ne_CNT, E_ne_BUD, K_ne_C, K_ne_E, K_ne_X, K_ne_CNT, K_ne_BUD, X_ne_C, X_ne_E, X_ne_K, X_ne_CNT, X_ne_BUD, CNT_ne_C, CNT_ne_E, CNT_ne_K, CNT_ne_X, CNT_ne_BUD, BUD_ne_C, BUD_ne_E, BUD_ne_K, BUD_ne_X, BUD_ne_CNT, overwrite_zero, overwrite_cons_succ, overwrite_cons_one_add, overwrite_append_nil', overwrite_append', List.cons_append, List.nil_append, List.append_nil, List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_append, List.length_nil, List.length_singleton, length_S, length_S_ofNat, Nat.add_zero, Nat.zero_add, List.drop_left', Nat.add_sub_cancel, Data.size_nil, Data.size_cons, Data.size_ofNat, S_cons, S_nil, ctrlRepr_var, ctrlRepr_nil, ctrlRepr_cons, ctrlRepr_elim, ctrlRepr_let, ctrlRepr_loop, ctrlRepr_const, ctrlRepr_ret] at hd₈
  obtain ⟨c₉, hr₉, hd₉⟩ := D_popBack rfl (by decide) hd₈ (l₁ := kontRepr k)
    (w := .one :: .one :: (S b.toData ++ [.en] ++ envRepr env')) (a := .fr)
    (by simp [List.append_assoc]) (by simp <;> omega)
    (by simpa [frameBody_loop1] using frameBody_ne_fr (.loop1 b env')) (kontRepr_nil_or_fr k)
  try simp only [Function.update_idem, Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Nat.reduceAdd, C_ne_E, C_ne_K, C_ne_X, C_ne_CNT, C_ne_BUD, E_ne_C, E_ne_K, E_ne_X, E_ne_CNT, E_ne_BUD, K_ne_C, K_ne_E, K_ne_X, K_ne_CNT, K_ne_BUD, X_ne_C, X_ne_E, X_ne_K, X_ne_CNT, X_ne_BUD, CNT_ne_C, CNT_ne_E, CNT_ne_K, CNT_ne_X, CNT_ne_BUD, BUD_ne_C, BUD_ne_E, BUD_ne_K, BUD_ne_X, BUD_ne_CNT, overwrite_zero, overwrite_cons_succ, overwrite_cons_one_add, overwrite_append_nil', overwrite_append', List.cons_append, List.nil_append, List.append_nil, List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_append, List.length_nil, List.length_singleton, length_S, length_S_ofNat, Nat.add_zero, Nat.zero_add, List.drop_left', Nat.add_sub_cancel, Data.size_nil, Data.size_cons, Data.size_ofNat, S_cons, S_nil, ctrlRepr_var, ctrlRepr_nil, ctrlRepr_cons, ctrlRepr_elim, ctrlRepr_let, ctrlRepr_loop, ctrlRepr_const, ctrlRepr_ret] at hd₉
  obtain ⟨c₁₀, hr₁₀, hd₁₀⟩ := D_rewind rfl (by decide) hd₉ (by simp <;> omega)
  try simp only [Function.update_idem, Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Nat.reduceAdd, C_ne_E, C_ne_K, C_ne_X, C_ne_CNT, C_ne_BUD, E_ne_C, E_ne_K, E_ne_X, E_ne_CNT, E_ne_BUD, K_ne_C, K_ne_E, K_ne_X, K_ne_CNT, K_ne_BUD, X_ne_C, X_ne_E, X_ne_K, X_ne_CNT, X_ne_BUD, CNT_ne_C, CNT_ne_E, CNT_ne_K, CNT_ne_X, CNT_ne_BUD, BUD_ne_C, BUD_ne_E, BUD_ne_K, BUD_ne_X, BUD_ne_CNT, overwrite_zero, overwrite_cons_succ, overwrite_cons_one_add, overwrite_append_nil', overwrite_append', List.cons_append, List.nil_append, List.append_nil, List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_append, List.length_nil, List.length_singleton, length_S, length_S_ofNat, Nat.add_zero, Nat.zero_add, List.drop_left', Nat.add_sub_cancel, Data.size_nil, Data.size_cons, Data.size_ofNat, S_cons, S_nil, ctrlRepr_var, ctrlRepr_nil, ctrlRepr_cons, ctrlRepr_elim, ctrlRepr_let, ctrlRepr_loop, ctrlRepr_const, ctrlRepr_ret] at hr₁₀ hd₁₀
  obtain ⟨c₁₁, hr₁₁, hd₁₁⟩ := D_write rfl (by decide) hd₁₀ (by simp <;> omega)
  try simp only [Function.update_idem, Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Nat.reduceAdd, C_ne_E, C_ne_K, C_ne_X, C_ne_CNT, C_ne_BUD, E_ne_C, E_ne_K, E_ne_X, E_ne_CNT, E_ne_BUD, K_ne_C, K_ne_E, K_ne_X, K_ne_CNT, K_ne_BUD, X_ne_C, X_ne_E, X_ne_K, X_ne_CNT, X_ne_BUD, CNT_ne_C, CNT_ne_E, CNT_ne_K, CNT_ne_X, CNT_ne_BUD, BUD_ne_C, BUD_ne_E, BUD_ne_K, BUD_ne_X, BUD_ne_CNT, overwrite_zero, overwrite_cons_succ, overwrite_cons_one_add, overwrite_append_nil', overwrite_append', List.cons_append, List.nil_append, List.append_nil, List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_append, List.length_nil, List.length_singleton, length_S, length_S_ofNat, Nat.add_zero, Nat.zero_add, List.drop_left', Nat.add_sub_cancel, Data.size_nil, Data.size_cons, Data.size_ofNat, S_cons, S_nil, ctrlRepr_var, ctrlRepr_nil, ctrlRepr_cons, ctrlRepr_elim, ctrlRepr_let, ctrlRepr_loop, ctrlRepr_const, ctrlRepr_ret] at hd₁₁
  obtain ⟨c₁₂, hr₁₂, hd₁₂⟩ := D_write rfl (by decide) hd₁₁ (by simp <;> omega)
  try simp only [Function.update_idem, Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Nat.reduceAdd, C_ne_E, C_ne_K, C_ne_X, C_ne_CNT, C_ne_BUD, E_ne_C, E_ne_K, E_ne_X, E_ne_CNT, E_ne_BUD, K_ne_C, K_ne_E, K_ne_X, K_ne_CNT, K_ne_BUD, X_ne_C, X_ne_E, X_ne_K, X_ne_CNT, X_ne_BUD, CNT_ne_C, CNT_ne_E, CNT_ne_K, CNT_ne_X, CNT_ne_BUD, BUD_ne_C, BUD_ne_E, BUD_ne_K, BUD_ne_X, BUD_ne_CNT, overwrite_zero, overwrite_cons_succ, overwrite_cons_one_add, overwrite_append_nil', overwrite_append', List.cons_append, List.nil_append, List.append_nil, List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_append, List.length_nil, List.length_singleton, length_S, length_S_ofNat, Nat.add_zero, Nat.zero_add, List.drop_left', Nat.add_sub_cancel, Data.size_nil, Data.size_cons, Data.size_ofNat, S_cons, S_nil, ctrlRepr_var, ctrlRepr_nil, ctrlRepr_cons, ctrlRepr_elim, ctrlRepr_let, ctrlRepr_loop, ctrlRepr_const, ctrlRepr_ret] at hd₁₂
  have hR := hr₁.trans hr₂
  have hR := hR.trans hr₃
  have hR := hR.trans hr₄
  have hR := hR.trans hr₅
  have hR := hR.trans hr₆
  have hR := hR.trans hr₇
  have hR := hR.trans hr₈
  have hR := hR.trans hr₉
  have hR := hR.trans hr₁₀
  have hR := hR.trans hr₁₁
  have hR := hR.trans hr₁₂
  refine ⟨_, ?_, c₁₂, _, hR.cast_out (by simp), hd₁₂, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [caseBound, sz, ctrlRepr_ret, kontRepr_cons', frameBody_loop1, List.length_cons,
      List.length_append, length_S, List.length_singleton, List.length_nil, List.length_drop,
      Data.size_cons, Data.size_nil, S_nil]
    omega
  · simp [ctrlRepr_ret] <;> omega
  · simp
  · simp
  · simp [hX]
  · simp [hX]
  · simp [hX]
  · (try simp only [Function.update_idem, Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Nat.reduceAdd, C_ne_E, C_ne_K, C_ne_X, C_ne_CNT, C_ne_BUD, E_ne_C, E_ne_K, E_ne_X, E_ne_CNT, E_ne_BUD, K_ne_C, K_ne_E, K_ne_X, K_ne_CNT, K_ne_BUD, X_ne_C, X_ne_E, X_ne_K, X_ne_CNT, X_ne_BUD, CNT_ne_C, CNT_ne_E, CNT_ne_K, CNT_ne_X, CNT_ne_BUD, BUD_ne_C, BUD_ne_E, BUD_ne_K, BUD_ne_X, BUD_ne_CNT, overwrite_zero, overwrite_cons_succ, overwrite_cons_one_add, overwrite_append_nil', overwrite_append', List.cons_append, List.nil_append, List.append_nil, List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_append, List.length_nil, List.length_singleton, length_S, length_S_ofNat, Nat.add_zero, Nat.zero_add, List.drop_left', Nat.add_sub_cancel, Data.size_nil, Data.size_cons, Data.size_ofNat, S_cons, S_nil, ctrlRepr_var, ctrlRepr_nil, ctrlRepr_cons, ctrlRepr_elim, ctrlRepr_let, ctrlRepr_loop, ctrlRepr_const, ctrlRepr_ret])
    simp only [sz, ctrlRepr_ret, kontRepr_cons', frameBody_loop1, List.length_cons, List.length_append,
      length_S, List.length_singleton, List.length_drop, List.length_nil, Data.size_cons, Data.size_nil]
    omega

theorem case_retLoopStop {c : Cfg input} {ds : WT → TapeSt} (hd : Desc c (at_ .retLoop1 0) ds)
    {r' : Data} {b : Prog} {env env' : Env} {k : List Frame} {r : ℕ}
    (hr : RepOf ds ⟨.ret (.cons .nil r'), env, .loop1 b env' :: k⟩ r 1 ((kontRepr k).length + 1)) :
    PreTo c (caseBound ⟨.ret (.cons .nil r'), env, .loop1 b env' :: k⟩ (ds X).l.length)
      (at_ .retLoopStop 15) ⟨.ret r', env', k⟩ r (ctrlRepr (.ret r')).length (kontRepr k).length
      ((ds X).l.length + sz ⟨.ret (.cons .nil r'), env, .loop1 b env' :: k⟩) := by
  obtain ⟨g, hds⟩ := hr.eq
  have hX := hr.scratch
  rw [hds] at hd
  simp only [kontRepr_cons', frameBody_loop1] at hd
  try simp only [Function.update_idem, Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Nat.reduceAdd, C_ne_E, C_ne_K, C_ne_X, C_ne_CNT, C_ne_BUD, E_ne_C, E_ne_K, E_ne_X, E_ne_CNT, E_ne_BUD, K_ne_C, K_ne_E, K_ne_X, K_ne_CNT, K_ne_BUD, X_ne_C, X_ne_E, X_ne_K, X_ne_CNT, X_ne_BUD, CNT_ne_C, CNT_ne_E, CNT_ne_K, CNT_ne_X, CNT_ne_BUD, BUD_ne_C, BUD_ne_E, BUD_ne_K, BUD_ne_X, BUD_ne_CNT, overwrite_zero, overwrite_cons_succ, overwrite_cons_one_add, overwrite_append_nil', overwrite_append', List.cons_append, List.nil_append, List.append_nil, List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_append, List.length_nil, List.length_singleton, length_S, length_S_ofNat, Nat.add_zero, Nat.zero_add, List.drop_left', Nat.add_sub_cancel, Data.size_nil, Data.size_cons, Data.size_ofNat, S_cons, S_nil, ctrlRepr_var, ctrlRepr_nil, ctrlRepr_cons, ctrlRepr_elim, ctrlRepr_let, ctrlRepr_loop, ctrlRepr_const, ctrlRepr_ret] at hd
  obtain ⟨c₁, hr₁, hd₁⟩ := D_branch_not rfl (by decide) hd (by simp)
  obtain ⟨c₂, hr₂, hd₂⟩ := D_move_right rfl (by decide) hd₁
  try simp only [Function.update_idem, Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Nat.reduceAdd, C_ne_E, C_ne_K, C_ne_X, C_ne_CNT, C_ne_BUD, E_ne_C, E_ne_K, E_ne_X, E_ne_CNT, E_ne_BUD, K_ne_C, K_ne_E, K_ne_X, K_ne_CNT, K_ne_BUD, X_ne_C, X_ne_E, X_ne_K, X_ne_CNT, X_ne_BUD, CNT_ne_C, CNT_ne_E, CNT_ne_K, CNT_ne_X, CNT_ne_BUD, BUD_ne_C, BUD_ne_E, BUD_ne_K, BUD_ne_X, BUD_ne_CNT, overwrite_zero, overwrite_cons_succ, overwrite_cons_one_add, overwrite_append_nil', overwrite_append', List.cons_append, List.nil_append, List.append_nil, List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_append, List.length_nil, List.length_singleton, length_S, length_S_ofNat, Nat.add_zero, Nat.zero_add, List.drop_left', Nat.add_sub_cancel, Data.size_nil, Data.size_cons, Data.size_ofNat, S_cons, S_nil, ctrlRepr_var, ctrlRepr_nil, ctrlRepr_cons, ctrlRepr_elim, ctrlRepr_let, ctrlRepr_loop, ctrlRepr_const, ctrlRepr_ret] at hd₂
  obtain ⟨c₃, hr₃, hd₃⟩ := D_branch_taken rfl hd₂ (by simp)
  -- `retLoopStop`
  obtain ⟨c₄, hr₄, hd₄⟩ := D_move_right rfl (by decide) hd₃
  try simp only [Function.update_idem, Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Nat.reduceAdd, C_ne_E, C_ne_K, C_ne_X, C_ne_CNT, C_ne_BUD, E_ne_C, E_ne_K, E_ne_X, E_ne_CNT, E_ne_BUD, K_ne_C, K_ne_E, K_ne_X, K_ne_CNT, K_ne_BUD, X_ne_C, X_ne_E, X_ne_K, X_ne_CNT, X_ne_BUD, CNT_ne_C, CNT_ne_E, CNT_ne_K, CNT_ne_X, CNT_ne_BUD, BUD_ne_C, BUD_ne_E, BUD_ne_K, BUD_ne_X, BUD_ne_CNT, overwrite_zero, overwrite_cons_succ, overwrite_cons_one_add, overwrite_append_nil', overwrite_append', List.cons_append, List.nil_append, List.append_nil, List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_append, List.length_nil, List.length_singleton, length_S, length_S_ofNat, Nat.add_zero, Nat.zero_add, List.drop_left', Nat.add_sub_cancel, Data.size_nil, Data.size_cons, Data.size_ofNat, S_cons, S_nil, ctrlRepr_var, ctrlRepr_nil, ctrlRepr_cons, ctrlRepr_elim, ctrlRepr_let, ctrlRepr_loop, ctrlRepr_const, ctrlRepr_ret] at hd₄
  obtain ⟨c₅, hr₅, hd₅⟩ := D_rewind rfl (by decide) hd₄ (by simp <;> omega)
  try simp only [Function.update_idem, Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Nat.reduceAdd, C_ne_E, C_ne_K, C_ne_X, C_ne_CNT, C_ne_BUD, E_ne_C, E_ne_K, E_ne_X, E_ne_CNT, E_ne_BUD, K_ne_C, K_ne_E, K_ne_X, K_ne_CNT, K_ne_BUD, X_ne_C, X_ne_E, X_ne_K, X_ne_CNT, X_ne_BUD, CNT_ne_C, CNT_ne_E, CNT_ne_K, CNT_ne_X, CNT_ne_BUD, BUD_ne_C, BUD_ne_E, BUD_ne_K, BUD_ne_X, BUD_ne_CNT, overwrite_zero, overwrite_cons_succ, overwrite_cons_one_add, overwrite_append_nil', overwrite_append', List.cons_append, List.nil_append, List.append_nil, List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_append, List.length_nil, List.length_singleton, length_S, length_S_ofNat, Nat.add_zero, Nat.zero_add, List.drop_left', Nat.add_sub_cancel, Data.size_nil, Data.size_cons, Data.size_ofNat, S_cons, S_nil, ctrlRepr_var, ctrlRepr_nil, ctrlRepr_cons, ctrlRepr_elim, ctrlRepr_let, ctrlRepr_loop, ctrlRepr_const, ctrlRepr_ret] at hr₅ hd₅
  obtain ⟨n₆, hn₆, c₆, hr₆, hd₆⟩ := D_copyTree rfl (by decide) (by decide) (by decide) (by decide) hd₅
    (by simp <;> omega) (v := r') (l₁ := [.one, .one, .zero]) (l₂ := g) (by simp <;> omega)
    (by simp <;> omega) (by simp <;> omega)
  try simp only [Function.update_idem, Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Nat.reduceAdd, C_ne_E, C_ne_K, C_ne_X, C_ne_CNT, C_ne_BUD, E_ne_C, E_ne_K, E_ne_X, E_ne_CNT, E_ne_BUD, K_ne_C, K_ne_E, K_ne_X, K_ne_CNT, K_ne_BUD, X_ne_C, X_ne_E, X_ne_K, X_ne_CNT, X_ne_BUD, CNT_ne_C, CNT_ne_E, CNT_ne_K, CNT_ne_X, CNT_ne_BUD, BUD_ne_C, BUD_ne_E, BUD_ne_K, BUD_ne_X, BUD_ne_CNT, overwrite_zero, overwrite_cons_succ, overwrite_cons_one_add, overwrite_append_nil', overwrite_append', List.cons_append, List.nil_append, List.append_nil, List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_append, List.length_nil, List.length_singleton, length_S, length_S_ofNat, Nat.add_zero, Nat.zero_add, List.drop_left', Nat.add_sub_cancel, Data.size_nil, Data.size_cons, Data.size_ofNat, S_cons, S_nil, ctrlRepr_var, ctrlRepr_nil, ctrlRepr_cons, ctrlRepr_elim, ctrlRepr_let, ctrlRepr_loop, ctrlRepr_const, ctrlRepr_ret] at hd₆
  obtain ⟨c₇, hr₇, hd₇⟩ := D_move_right rfl (by decide) hd₆
  try simp only [Function.update_idem, Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Nat.reduceAdd, C_ne_E, C_ne_K, C_ne_X, C_ne_CNT, C_ne_BUD, E_ne_C, E_ne_K, E_ne_X, E_ne_CNT, E_ne_BUD, K_ne_C, K_ne_E, K_ne_X, K_ne_CNT, K_ne_BUD, X_ne_C, X_ne_E, X_ne_K, X_ne_CNT, X_ne_BUD, CNT_ne_C, CNT_ne_E, CNT_ne_K, CNT_ne_X, CNT_ne_BUD, BUD_ne_C, BUD_ne_E, BUD_ne_K, BUD_ne_X, BUD_ne_CNT, overwrite_zero, overwrite_cons_succ, overwrite_cons_one_add, overwrite_append_nil', overwrite_append', List.cons_append, List.nil_append, List.append_nil, List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_append, List.length_nil, List.length_singleton, length_S, length_S_ofNat, Nat.add_zero, Nat.zero_add, List.drop_left', Nat.add_sub_cancel, Data.size_nil, Data.size_cons, Data.size_ofNat, S_cons, S_nil, ctrlRepr_var, ctrlRepr_nil, ctrlRepr_cons, ctrlRepr_elim, ctrlRepr_let, ctrlRepr_loop, ctrlRepr_const, ctrlRepr_ret] at hd₇
  obtain ⟨n₈, hn₈, c₈, hr₈, hd₈⟩ := D_skipTree rfl (by decide) (by decide) hd₇ (by simp <;> omega)
    (v := b.toData) (l₁ := kontRepr k ++ [.one, .one]) (l₂ := [.en] ++ envRepr env' ++ [.fr])
    (by simp [List.append_assoc]) (by simp <;> omega)
  try simp only [Function.update_idem, Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Nat.reduceAdd, C_ne_E, C_ne_K, C_ne_X, C_ne_CNT, C_ne_BUD, E_ne_C, E_ne_K, E_ne_X, E_ne_CNT, E_ne_BUD, K_ne_C, K_ne_E, K_ne_X, K_ne_CNT, K_ne_BUD, X_ne_C, X_ne_E, X_ne_K, X_ne_CNT, X_ne_BUD, CNT_ne_C, CNT_ne_E, CNT_ne_K, CNT_ne_X, CNT_ne_BUD, BUD_ne_C, BUD_ne_E, BUD_ne_K, BUD_ne_X, BUD_ne_CNT, overwrite_zero, overwrite_cons_succ, overwrite_cons_one_add, overwrite_append_nil', overwrite_append', List.cons_append, List.nil_append, List.append_nil, List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_append, List.length_nil, List.length_singleton, length_S, length_S_ofNat, Nat.add_zero, Nat.zero_add, List.drop_left', Nat.add_sub_cancel, Data.size_nil, Data.size_cons, Data.size_ofNat, S_cons, S_nil, ctrlRepr_var, ctrlRepr_nil, ctrlRepr_cons, ctrlRepr_elim, ctrlRepr_let, ctrlRepr_loop, ctrlRepr_const, ctrlRepr_ret] at hd₈
  obtain ⟨c₉, hr₉, hd₉⟩ := D_move_right rfl (by decide) hd₈
  try simp only [Function.update_idem, Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Nat.reduceAdd, C_ne_E, C_ne_K, C_ne_X, C_ne_CNT, C_ne_BUD, E_ne_C, E_ne_K, E_ne_X, E_ne_CNT, E_ne_BUD, K_ne_C, K_ne_E, K_ne_X, K_ne_CNT, K_ne_BUD, X_ne_C, X_ne_E, X_ne_K, X_ne_CNT, X_ne_BUD, CNT_ne_C, CNT_ne_E, CNT_ne_K, CNT_ne_X, CNT_ne_BUD, BUD_ne_C, BUD_ne_E, BUD_ne_K, BUD_ne_X, BUD_ne_CNT, overwrite_zero, overwrite_cons_succ, overwrite_cons_one_add, overwrite_append_nil', overwrite_append', List.cons_append, List.nil_append, List.append_nil, List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_append, List.length_nil, List.length_singleton, length_S, length_S_ofNat, Nat.add_zero, Nat.zero_add, List.drop_left', Nat.add_sub_cancel, Data.size_nil, Data.size_cons, Data.size_ofNat, S_cons, S_nil, ctrlRepr_var, ctrlRepr_nil, ctrlRepr_cons, ctrlRepr_elim, ctrlRepr_let, ctrlRepr_loop, ctrlRepr_const, ctrlRepr_ret] at hd₉
  obtain ⟨c₁₀, hr₁₀, hd₁₀⟩ := D_rewind rfl (by decide) hd₉ (by simp <;> omega)
  try simp only [Function.update_idem, Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Nat.reduceAdd, C_ne_E, C_ne_K, C_ne_X, C_ne_CNT, C_ne_BUD, E_ne_C, E_ne_K, E_ne_X, E_ne_CNT, E_ne_BUD, K_ne_C, K_ne_E, K_ne_X, K_ne_CNT, K_ne_BUD, X_ne_C, X_ne_E, X_ne_K, X_ne_CNT, X_ne_BUD, CNT_ne_C, CNT_ne_E, CNT_ne_K, CNT_ne_X, CNT_ne_BUD, BUD_ne_C, BUD_ne_E, BUD_ne_K, BUD_ne_X, BUD_ne_CNT, overwrite_zero, overwrite_cons_succ, overwrite_cons_one_add, overwrite_append_nil', overwrite_append', List.cons_append, List.nil_append, List.append_nil, List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_append, List.length_nil, List.length_singleton, length_S, length_S_ofNat, Nat.add_zero, Nat.zero_add, List.drop_left', Nat.add_sub_cancel, Data.size_nil, Data.size_cons, Data.size_ofNat, S_cons, S_nil, ctrlRepr_var, ctrlRepr_nil, ctrlRepr_cons, ctrlRepr_elim, ctrlRepr_let, ctrlRepr_loop, ctrlRepr_const, ctrlRepr_ret] at hr₁₀ hd₁₀
  obtain ⟨c₁₁, hr₁₁, hd₁₁⟩ := D_copyUntil rfl (by decide) (by decide) hd₁₀
    (l₁ := kontRepr k ++ [.one, .one] ++ S b.toData ++ [.en]) (w := envRepr env') (l₂ := [.fr])
    (by simp [List.append_assoc]) (by simp <;> omega) (mem_envRepr_ne_fr env') rfl (by simp <;> omega)
  try simp only [Function.update_idem, Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Nat.reduceAdd, C_ne_E, C_ne_K, C_ne_X, C_ne_CNT, C_ne_BUD, E_ne_C, E_ne_K, E_ne_X, E_ne_CNT, E_ne_BUD, K_ne_C, K_ne_E, K_ne_X, K_ne_CNT, K_ne_BUD, X_ne_C, X_ne_E, X_ne_K, X_ne_CNT, X_ne_BUD, CNT_ne_C, CNT_ne_E, CNT_ne_K, CNT_ne_X, CNT_ne_BUD, BUD_ne_C, BUD_ne_E, BUD_ne_K, BUD_ne_X, BUD_ne_CNT, overwrite_zero, overwrite_cons_succ, overwrite_cons_one_add, overwrite_append_nil', overwrite_append', List.cons_append, List.nil_append, List.append_nil, List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_append, List.length_nil, List.length_singleton, length_S, length_S_ofNat, Nat.add_zero, Nat.zero_add, List.drop_left', Nat.add_sub_cancel, Data.size_nil, Data.size_cons, Data.size_ofNat, S_cons, S_nil, ctrlRepr_var, ctrlRepr_nil, ctrlRepr_cons, ctrlRepr_elim, ctrlRepr_let, ctrlRepr_loop, ctrlRepr_const, ctrlRepr_ret] at hd₁₁
  obtain ⟨c₁₂, hr₁₂, hd₁₂⟩ := D_eraseRight rfl (by decide) hd₁₁ (by simp <;> omega)
    (by simp only [Function.update_self, List.drop_left']; exact drop_env_ne_fr env _)
  try simp only [Function.update_idem, Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Nat.reduceAdd, C_ne_E, C_ne_K, C_ne_X, C_ne_CNT, C_ne_BUD, E_ne_C, E_ne_K, E_ne_X, E_ne_CNT, E_ne_BUD, K_ne_C, K_ne_E, K_ne_X, K_ne_CNT, K_ne_BUD, X_ne_C, X_ne_E, X_ne_K, X_ne_CNT, X_ne_BUD, CNT_ne_C, CNT_ne_E, CNT_ne_K, CNT_ne_X, CNT_ne_BUD, BUD_ne_C, BUD_ne_E, BUD_ne_K, BUD_ne_X, BUD_ne_CNT, overwrite_zero, overwrite_cons_succ, overwrite_cons_one_add, overwrite_append_nil', overwrite_append', List.cons_append, List.nil_append, List.append_nil, List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_append, List.length_nil, List.length_singleton, length_S, length_S_ofNat, Nat.add_zero, Nat.zero_add, List.drop_left', Nat.add_sub_cancel, Data.size_nil, Data.size_cons, Data.size_ofNat, S_cons, S_nil, ctrlRepr_var, ctrlRepr_nil, ctrlRepr_cons, ctrlRepr_elim, ctrlRepr_let, ctrlRepr_loop, ctrlRepr_const, ctrlRepr_ret] at hr₁₂ hd₁₂
  simp only [List.take_left'] at hd₁₂
  obtain ⟨c₁₃, hr₁₃, hd₁₃⟩ := D_move_right rfl (by decide) hd₁₂
  try simp only [Function.update_idem, Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Nat.reduceAdd, C_ne_E, C_ne_K, C_ne_X, C_ne_CNT, C_ne_BUD, E_ne_C, E_ne_K, E_ne_X, E_ne_CNT, E_ne_BUD, K_ne_C, K_ne_E, K_ne_X, K_ne_CNT, K_ne_BUD, X_ne_C, X_ne_E, X_ne_K, X_ne_CNT, X_ne_BUD, CNT_ne_C, CNT_ne_E, CNT_ne_K, CNT_ne_X, CNT_ne_BUD, BUD_ne_C, BUD_ne_E, BUD_ne_K, BUD_ne_X, BUD_ne_CNT, overwrite_zero, overwrite_cons_succ, overwrite_cons_one_add, overwrite_append_nil', overwrite_append', List.cons_append, List.nil_append, List.append_nil, List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_append, List.length_nil, List.length_singleton, length_S, length_S_ofNat, Nat.add_zero, Nat.zero_add, List.drop_left', Nat.add_sub_cancel, Data.size_nil, Data.size_cons, Data.size_ofNat, S_cons, S_nil, ctrlRepr_var, ctrlRepr_nil, ctrlRepr_cons, ctrlRepr_elim, ctrlRepr_let, ctrlRepr_loop, ctrlRepr_const, ctrlRepr_ret] at hd₁₃
  obtain ⟨c₁₄, hr₁₄, hd₁₄⟩ := D_popBack rfl (by decide) hd₁₃ (l₁ := kontRepr k)
    (w := .one :: .one :: (S b.toData ++ [.en] ++ envRepr env')) (a := .fr)
    (by simp [List.append_assoc]) (by simp <;> omega)
    (by simpa [frameBody_loop1] using frameBody_ne_fr (.loop1 b env')) (kontRepr_nil_or_fr k)
  try simp only [Function.update_idem, Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Nat.reduceAdd, C_ne_E, C_ne_K, C_ne_X, C_ne_CNT, C_ne_BUD, E_ne_C, E_ne_K, E_ne_X, E_ne_CNT, E_ne_BUD, K_ne_C, K_ne_E, K_ne_X, K_ne_CNT, K_ne_BUD, X_ne_C, X_ne_E, X_ne_K, X_ne_CNT, X_ne_BUD, CNT_ne_C, CNT_ne_E, CNT_ne_K, CNT_ne_X, CNT_ne_BUD, BUD_ne_C, BUD_ne_E, BUD_ne_K, BUD_ne_X, BUD_ne_CNT, overwrite_zero, overwrite_cons_succ, overwrite_cons_one_add, overwrite_append_nil', overwrite_append', List.cons_append, List.nil_append, List.append_nil, List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_append, List.length_nil, List.length_singleton, length_S, length_S_ofNat, Nat.add_zero, Nat.zero_add, List.drop_left', Nat.add_sub_cancel, Data.size_nil, Data.size_cons, Data.size_ofNat, S_cons, S_nil, ctrlRepr_var, ctrlRepr_nil, ctrlRepr_cons, ctrlRepr_elim, ctrlRepr_let, ctrlRepr_loop, ctrlRepr_const, ctrlRepr_ret] at hd₁₄
  obtain ⟨c₁₅, hr₁₅, hd₁₅⟩ := D_rewind rfl (by decide) hd₁₄ (by simp <;> omega)
  try simp only [Function.update_idem, Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Nat.reduceAdd, C_ne_E, C_ne_K, C_ne_X, C_ne_CNT, C_ne_BUD, E_ne_C, E_ne_K, E_ne_X, E_ne_CNT, E_ne_BUD, K_ne_C, K_ne_E, K_ne_X, K_ne_CNT, K_ne_BUD, X_ne_C, X_ne_E, X_ne_K, X_ne_CNT, X_ne_BUD, CNT_ne_C, CNT_ne_E, CNT_ne_K, CNT_ne_X, CNT_ne_BUD, BUD_ne_C, BUD_ne_E, BUD_ne_K, BUD_ne_X, BUD_ne_CNT, overwrite_zero, overwrite_cons_succ, overwrite_cons_one_add, overwrite_append_nil', overwrite_append', List.cons_append, List.nil_append, List.append_nil, List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_append, List.length_nil, List.length_singleton, length_S, length_S_ofNat, Nat.add_zero, Nat.zero_add, List.drop_left', Nat.add_sub_cancel, Data.size_nil, Data.size_cons, Data.size_ofNat, S_cons, S_nil, ctrlRepr_var, ctrlRepr_nil, ctrlRepr_cons, ctrlRepr_elim, ctrlRepr_let, ctrlRepr_loop, ctrlRepr_const, ctrlRepr_ret] at hr₁₅ hd₁₅
  obtain ⟨c₁₆, hr₁₆, hd₁₆⟩ := D_write rfl (by decide) hd₁₅ (by simp <;> omega)
  try simp only [Function.update_idem, Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Nat.reduceAdd, C_ne_E, C_ne_K, C_ne_X, C_ne_CNT, C_ne_BUD, E_ne_C, E_ne_K, E_ne_X, E_ne_CNT, E_ne_BUD, K_ne_C, K_ne_E, K_ne_X, K_ne_CNT, K_ne_BUD, X_ne_C, X_ne_E, X_ne_K, X_ne_CNT, X_ne_BUD, CNT_ne_C, CNT_ne_E, CNT_ne_K, CNT_ne_X, CNT_ne_BUD, BUD_ne_C, BUD_ne_E, BUD_ne_K, BUD_ne_X, BUD_ne_CNT, overwrite_zero, overwrite_cons_succ, overwrite_cons_one_add, overwrite_append_nil', overwrite_append', List.cons_append, List.nil_append, List.append_nil, List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_append, List.length_nil, List.length_singleton, length_S, length_S_ofNat, Nat.add_zero, Nat.zero_add, List.drop_left', Nat.add_sub_cancel, Data.size_nil, Data.size_cons, Data.size_ofNat, S_cons, S_nil, ctrlRepr_var, ctrlRepr_nil, ctrlRepr_cons, ctrlRepr_elim, ctrlRepr_let, ctrlRepr_loop, ctrlRepr_const, ctrlRepr_ret] at hd₁₆
  obtain ⟨c₁₇, hr₁₇, hd₁₇⟩ := D_rewind rfl (by decide) hd₁₆ (by simp <;> omega)
  try simp only [Function.update_idem, Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Nat.reduceAdd, C_ne_E, C_ne_K, C_ne_X, C_ne_CNT, C_ne_BUD, E_ne_C, E_ne_K, E_ne_X, E_ne_CNT, E_ne_BUD, K_ne_C, K_ne_E, K_ne_X, K_ne_CNT, K_ne_BUD, X_ne_C, X_ne_E, X_ne_K, X_ne_CNT, X_ne_BUD, CNT_ne_C, CNT_ne_E, CNT_ne_K, CNT_ne_X, CNT_ne_BUD, BUD_ne_C, BUD_ne_E, BUD_ne_K, BUD_ne_X, BUD_ne_CNT, overwrite_zero, overwrite_cons_succ, overwrite_cons_one_add, overwrite_append_nil', overwrite_append', List.cons_append, List.nil_append, List.append_nil, List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_append, List.length_nil, List.length_singleton, length_S, length_S_ofNat, Nat.add_zero, Nat.zero_add, List.drop_left', Nat.add_sub_cancel, Data.size_nil, Data.size_cons, Data.size_ofNat, S_cons, S_nil, ctrlRepr_var, ctrlRepr_nil, ctrlRepr_cons, ctrlRepr_elim, ctrlRepr_let, ctrlRepr_loop, ctrlRepr_const, ctrlRepr_ret] at hr₁₇ hd₁₇
  obtain ⟨n₁₈, hn₁₈, c₁₈, hr₁₈, hd₁₈⟩ := D_copyTree rfl (by decide) (by decide) (by decide) (by decide)
    hd₁₇ (by simp <;> omega) (v := r') (l₁ := []) (l₂ := (ds X).l.drop (S r').length)
    (by simp <;> omega) (by simp <;> omega) (by simp <;> omega)
  try simp only [Function.update_idem, Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Nat.reduceAdd, C_ne_E, C_ne_K, C_ne_X, C_ne_CNT, C_ne_BUD, E_ne_C, E_ne_K, E_ne_X, E_ne_CNT, E_ne_BUD, K_ne_C, K_ne_E, K_ne_X, K_ne_CNT, K_ne_BUD, X_ne_C, X_ne_E, X_ne_K, X_ne_CNT, X_ne_BUD, CNT_ne_C, CNT_ne_E, CNT_ne_K, CNT_ne_X, CNT_ne_BUD, BUD_ne_C, BUD_ne_E, BUD_ne_K, BUD_ne_X, BUD_ne_CNT, overwrite_zero, overwrite_cons_succ, overwrite_cons_one_add, overwrite_append_nil', overwrite_append', List.cons_append, List.nil_append, List.append_nil, List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_append, List.length_nil, List.length_singleton, length_S, length_S_ofNat, Nat.add_zero, Nat.zero_add, List.drop_left', Nat.add_sub_cancel, Data.size_nil, Data.size_cons, Data.size_ofNat, S_cons, S_nil, ctrlRepr_var, ctrlRepr_nil, ctrlRepr_cons, ctrlRepr_elim, ctrlRepr_let, ctrlRepr_loop, ctrlRepr_const, ctrlRepr_ret] at hd₁₈
  have hR := hr₁.trans hr₂
  have hR := hR.trans hr₃
  have hR := hR.trans hr₄
  have hR := hR.trans hr₅
  have hR := hR.trans hr₆
  have hR := hR.trans hr₇
  have hR := hR.trans hr₈
  have hR := hR.trans hr₉
  have hR := hR.trans hr₁₀
  have hR := hR.trans hr₁₁
  have hR := hR.trans hr₁₂
  have hR := hR.trans hr₁₃
  have hR := hR.trans hr₁₄
  have hR := hR.trans hr₁₅
  have hR := hR.trans hr₁₆
  have hR := hR.trans hr₁₇
  have hR := hR.trans hr₁₈
  refine ⟨_, ?_, c₁₈, _, hR.cast_out (by simp), hd₁₈, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [caseBound, sz, ctrlRepr_ret, kontRepr_cons', frameBody_loop1, List.length_cons,
      List.length_append, length_S, List.length_singleton, List.length_nil, List.length_drop,
      Data.size_cons, Data.size_nil, S_cons, S_nil]
    omega
  · simp [ctrlRepr_ret] <;> omega
  · simp
  · simp
  · simp [hX]
  · simp [hX]
  · simp [hX]
  · (try simp only [Function.update_idem, Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Nat.reduceAdd, C_ne_E, C_ne_K, C_ne_X, C_ne_CNT, C_ne_BUD, E_ne_C, E_ne_K, E_ne_X, E_ne_CNT, E_ne_BUD, K_ne_C, K_ne_E, K_ne_X, K_ne_CNT, K_ne_BUD, X_ne_C, X_ne_E, X_ne_K, X_ne_CNT, X_ne_BUD, CNT_ne_C, CNT_ne_E, CNT_ne_K, CNT_ne_X, CNT_ne_BUD, BUD_ne_C, BUD_ne_E, BUD_ne_K, BUD_ne_X, BUD_ne_CNT, overwrite_zero, overwrite_cons_succ, overwrite_cons_one_add, overwrite_append_nil', overwrite_append', List.cons_append, List.nil_append, List.append_nil, List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_append, List.length_nil, List.length_singleton, length_S, length_S_ofNat, Nat.add_zero, Nat.zero_add, List.drop_left', Nat.add_sub_cancel, Data.size_nil, Data.size_cons, Data.size_ofNat, S_cons, S_nil, ctrlRepr_var, ctrlRepr_nil, ctrlRepr_cons, ctrlRepr_elim, ctrlRepr_let, ctrlRepr_loop, ctrlRepr_const, ctrlRepr_ret])
    simp only [sz, ctrlRepr_ret, kontRepr_cons', frameBody_loop1, List.length_cons, List.length_append,
      length_S, List.length_singleton, List.length_drop, List.length_nil, Data.size_cons, Data.size_nil,
      S_cons, S_nil]
    omega

theorem case_retLoopCont {c : Cfg input} {ds : WT → TapeSt} (hd : Desc c (at_ .retLoop1 0) ds)
    {y z v' : Data} {b : Prog} {env env' : Env} {k : List Frame} {r : ℕ}
    (hr : RepOf ds ⟨.ret (.cons (.cons y z) v'), env, .loop1 b env' :: k⟩ r 1
      ((kontRepr k).length + 1)) :
    PreTo c (caseBound ⟨.ret (.cons (.cons y z) v'), env, .loop1 b env' :: k⟩ (ds X).l.length)
      (at_ .retLoopCont 29) ⟨.ev b, v' :: env'.tail, .loop1 b (v' :: env'.tail) :: k⟩ r
      (ctrlRepr (.ev b)).length (kontRepr (.loop1 b (v' :: env'.tail) :: k)).length
      ((ds X).l.length + sz ⟨.ret (.cons (.cons y z) v'), env, .loop1 b env' :: k⟩) := by
  obtain ⟨g, hds⟩ := hr.eq
  have hX := hr.scratch
  rw [hds] at hd
  simp only [kontRepr_cons', frameBody_loop1] at hd
  try simp only [Function.update_idem, Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Nat.reduceAdd, C_ne_E, C_ne_K, C_ne_X, C_ne_CNT, C_ne_BUD, E_ne_C, E_ne_K, E_ne_X, E_ne_CNT, E_ne_BUD, K_ne_C, K_ne_E, K_ne_X, K_ne_CNT, K_ne_BUD, X_ne_C, X_ne_E, X_ne_K, X_ne_CNT, X_ne_BUD, CNT_ne_C, CNT_ne_E, CNT_ne_K, CNT_ne_X, CNT_ne_BUD, BUD_ne_C, BUD_ne_E, BUD_ne_K, BUD_ne_X, BUD_ne_CNT, overwrite_zero, overwrite_cons_succ, overwrite_cons_one_add, overwrite_append_nil', overwrite_append', List.cons_append, List.nil_append, List.append_nil, List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_append, List.length_nil, List.length_singleton, length_S, length_S_ofNat, Nat.add_zero, Nat.zero_add, List.drop_left', Nat.add_sub_cancel, Data.size_nil, Data.size_cons, Data.size_ofNat, S_cons, S_nil, ctrlRepr_var, ctrlRepr_nil, ctrlRepr_cons, ctrlRepr_elim, ctrlRepr_let, ctrlRepr_loop, ctrlRepr_const, ctrlRepr_ret] at hd
  obtain ⟨c₁, hr₁, hd₁⟩ := D_branch_not rfl (by decide) hd (by simp)
  obtain ⟨c₂, hr₂, hd₂⟩ := D_move_right rfl (by decide) hd₁
  try simp only [Function.update_idem, Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Nat.reduceAdd, C_ne_E, C_ne_K, C_ne_X, C_ne_CNT, C_ne_BUD, E_ne_C, E_ne_K, E_ne_X, E_ne_CNT, E_ne_BUD, K_ne_C, K_ne_E, K_ne_X, K_ne_CNT, K_ne_BUD, X_ne_C, X_ne_E, X_ne_K, X_ne_CNT, X_ne_BUD, CNT_ne_C, CNT_ne_E, CNT_ne_K, CNT_ne_X, CNT_ne_BUD, BUD_ne_C, BUD_ne_E, BUD_ne_K, BUD_ne_X, BUD_ne_CNT, overwrite_zero, overwrite_cons_succ, overwrite_cons_one_add, overwrite_append_nil', overwrite_append', List.cons_append, List.nil_append, List.append_nil, List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_append, List.length_nil, List.length_singleton, length_S, length_S_ofNat, Nat.add_zero, Nat.zero_add, List.drop_left', Nat.add_sub_cancel, Data.size_nil, Data.size_cons, Data.size_ofNat, S_cons, S_nil, ctrlRepr_var, ctrlRepr_nil, ctrlRepr_cons, ctrlRepr_elim, ctrlRepr_let, ctrlRepr_loop, ctrlRepr_const, ctrlRepr_ret] at hd₂
  obtain ⟨c₃, hr₃, hd₃⟩ := D_branch_not rfl (by decide) hd₂ (by simp)
  obtain ⟨c₄, hr₄, hd₄⟩ := D_jump rfl hd₃
  -- `retLoopCont`
  obtain ⟨n₅, hn₅, c₅, hr₅, hd₅⟩ := D_skipTree rfl (by decide) (by decide) hd₄ (by simp <;> omega)
    (v := .cons y z) (l₁ := [.one, .one]) (l₂ := S v' ++ g) (by simp [S_cons, List.append_assoc])
    (by simp <;> omega)
  simp only [Data.size_cons] at hn₅
  try simp only [Function.update_idem, Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Nat.reduceAdd, C_ne_E, C_ne_K, C_ne_X, C_ne_CNT, C_ne_BUD, E_ne_C, E_ne_K, E_ne_X, E_ne_CNT, E_ne_BUD, K_ne_C, K_ne_E, K_ne_X, K_ne_CNT, K_ne_BUD, X_ne_C, X_ne_E, X_ne_K, X_ne_CNT, X_ne_BUD, CNT_ne_C, CNT_ne_E, CNT_ne_K, CNT_ne_X, CNT_ne_BUD, BUD_ne_C, BUD_ne_E, BUD_ne_K, BUD_ne_X, BUD_ne_CNT, overwrite_zero, overwrite_cons_succ, overwrite_cons_one_add, overwrite_append_nil', overwrite_append', List.cons_append, List.nil_append, List.append_nil, List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_append, List.length_nil, List.length_singleton, length_S, length_S_ofNat, Nat.add_zero, Nat.zero_add, List.drop_left', Nat.add_sub_cancel, Data.size_nil, Data.size_cons, Data.size_ofNat, S_cons, S_nil, ctrlRepr_var, ctrlRepr_nil, ctrlRepr_cons, ctrlRepr_elim, ctrlRepr_let, ctrlRepr_loop, ctrlRepr_const, ctrlRepr_ret] at hd₅
  obtain ⟨c₆, hr₆, hd₆⟩ := D_rewind rfl (by decide) hd₅ (by simp <;> omega)
  try simp only [Function.update_idem, Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Nat.reduceAdd, C_ne_E, C_ne_K, C_ne_X, C_ne_CNT, C_ne_BUD, E_ne_C, E_ne_K, E_ne_X, E_ne_CNT, E_ne_BUD, K_ne_C, K_ne_E, K_ne_X, K_ne_CNT, K_ne_BUD, X_ne_C, X_ne_E, X_ne_K, X_ne_CNT, X_ne_BUD, CNT_ne_C, CNT_ne_E, CNT_ne_K, CNT_ne_X, CNT_ne_BUD, BUD_ne_C, BUD_ne_E, BUD_ne_K, BUD_ne_X, BUD_ne_CNT, overwrite_zero, overwrite_cons_succ, overwrite_cons_one_add, overwrite_append_nil', overwrite_append', List.cons_append, List.nil_append, List.append_nil, List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_append, List.length_nil, List.length_singleton, length_S, length_S_ofNat, Nat.add_zero, Nat.zero_add, List.drop_left', Nat.add_sub_cancel, Data.size_nil, Data.size_cons, Data.size_ofNat, S_cons, S_nil, ctrlRepr_var, ctrlRepr_nil, ctrlRepr_cons, ctrlRepr_elim, ctrlRepr_let, ctrlRepr_loop, ctrlRepr_const, ctrlRepr_ret] at hr₆ hd₆
  obtain ⟨n₇, hn₇, c₇, hr₇, hd₇⟩ := D_copyTree rfl (by decide) (by decide) (by decide) (by decide) hd₆
    (by simp <;> omega) (v := v') (l₁ := [.one, .one] ++ S (.cons y z)) (l₂ := g)
    (by simp [S_cons, List.append_assoc]) (by simp <;> omega) (by simp <;> omega)
  try simp only [Function.update_idem, Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Nat.reduceAdd, C_ne_E, C_ne_K, C_ne_X, C_ne_CNT, C_ne_BUD, E_ne_C, E_ne_K, E_ne_X, E_ne_CNT, E_ne_BUD, K_ne_C, K_ne_E, K_ne_X, K_ne_CNT, K_ne_BUD, X_ne_C, X_ne_E, X_ne_K, X_ne_CNT, X_ne_BUD, CNT_ne_C, CNT_ne_E, CNT_ne_K, CNT_ne_X, CNT_ne_BUD, BUD_ne_C, BUD_ne_E, BUD_ne_K, BUD_ne_X, BUD_ne_CNT, overwrite_zero, overwrite_cons_succ, overwrite_cons_one_add, overwrite_append_nil', overwrite_append', List.cons_append, List.nil_append, List.append_nil, List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_append, List.length_nil, List.length_singleton, length_S, length_S_ofNat, Nat.add_zero, Nat.zero_add, List.drop_left', Nat.add_sub_cancel, Data.size_nil, Data.size_cons, Data.size_ofNat, S_cons, S_nil, ctrlRepr_var, ctrlRepr_nil, ctrlRepr_cons, ctrlRepr_elim, ctrlRepr_let, ctrlRepr_loop, ctrlRepr_const, ctrlRepr_ret] at hd₇
  obtain ⟨c₈, hr₈, hd₈⟩ := D_move_right rfl (by decide) hd₇
  try simp only [Function.update_idem, Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Nat.reduceAdd, C_ne_E, C_ne_K, C_ne_X, C_ne_CNT, C_ne_BUD, E_ne_C, E_ne_K, E_ne_X, E_ne_CNT, E_ne_BUD, K_ne_C, K_ne_E, K_ne_X, K_ne_CNT, K_ne_BUD, X_ne_C, X_ne_E, X_ne_K, X_ne_CNT, X_ne_BUD, CNT_ne_C, CNT_ne_E, CNT_ne_K, CNT_ne_X, CNT_ne_BUD, BUD_ne_C, BUD_ne_E, BUD_ne_K, BUD_ne_X, BUD_ne_CNT, overwrite_zero, overwrite_cons_succ, overwrite_cons_one_add, overwrite_append_nil', overwrite_append', List.cons_append, List.nil_append, List.append_nil, List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_append, List.length_nil, List.length_singleton, length_S, length_S_ofNat, Nat.add_zero, Nat.zero_add, List.drop_left', Nat.add_sub_cancel, Data.size_nil, Data.size_cons, Data.size_ofNat, S_cons, S_nil, ctrlRepr_var, ctrlRepr_nil, ctrlRepr_cons, ctrlRepr_elim, ctrlRepr_let, ctrlRepr_loop, ctrlRepr_const, ctrlRepr_ret] at hd₈
  obtain ⟨n₉, hn₉, c₉, hr₉, hd₉⟩ := D_skipTree rfl (by decide) (by decide) hd₈ (by simp <;> omega)
    (v := b.toData) (l₁ := kontRepr k ++ [.one, .one]) (l₂ := [.en] ++ envRepr env' ++ [.fr])
    (by simp [List.append_assoc]) (by simp <;> omega)
  try simp only [Function.update_idem, Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Nat.reduceAdd, C_ne_E, C_ne_K, C_ne_X, C_ne_CNT, C_ne_BUD, E_ne_C, E_ne_K, E_ne_X, E_ne_CNT, E_ne_BUD, K_ne_C, K_ne_E, K_ne_X, K_ne_CNT, K_ne_BUD, X_ne_C, X_ne_E, X_ne_K, X_ne_CNT, X_ne_BUD, CNT_ne_C, CNT_ne_E, CNT_ne_K, CNT_ne_X, CNT_ne_BUD, BUD_ne_C, BUD_ne_E, BUD_ne_K, BUD_ne_X, BUD_ne_CNT, overwrite_zero, overwrite_cons_succ, overwrite_cons_one_add, overwrite_append_nil', overwrite_append', List.cons_append, List.nil_append, List.append_nil, List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_append, List.length_nil, List.length_singleton, length_S, length_S_ofNat, Nat.add_zero, Nat.zero_add, List.drop_left', Nat.add_sub_cancel, Data.size_nil, Data.size_cons, Data.size_ofNat, S_cons, S_nil, ctrlRepr_var, ctrlRepr_nil, ctrlRepr_cons, ctrlRepr_elim, ctrlRepr_let, ctrlRepr_loop, ctrlRepr_const, ctrlRepr_ret] at hd₉
  obtain ⟨c₁₀, hr₁₀, hd₁₀⟩ := D_move_right rfl (by decide) hd₉
  try simp only [Function.update_idem, Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Nat.reduceAdd, C_ne_E, C_ne_K, C_ne_X, C_ne_CNT, C_ne_BUD, E_ne_C, E_ne_K, E_ne_X, E_ne_CNT, E_ne_BUD, K_ne_C, K_ne_E, K_ne_X, K_ne_CNT, K_ne_BUD, X_ne_C, X_ne_E, X_ne_K, X_ne_CNT, X_ne_BUD, CNT_ne_C, CNT_ne_E, CNT_ne_K, CNT_ne_X, CNT_ne_BUD, BUD_ne_C, BUD_ne_E, BUD_ne_K, BUD_ne_X, BUD_ne_CNT, overwrite_zero, overwrite_cons_succ, overwrite_cons_one_add, overwrite_append_nil', overwrite_append', List.cons_append, List.nil_append, List.append_nil, List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_append, List.length_nil, List.length_singleton, length_S, length_S_ofNat, Nat.add_zero, Nat.zero_add, List.drop_left', Nat.add_sub_cancel, Data.size_nil, Data.size_cons, Data.size_ofNat, S_cons, S_nil, ctrlRepr_var, ctrlRepr_nil, ctrlRepr_cons, ctrlRepr_elim, ctrlRepr_let, ctrlRepr_loop, ctrlRepr_const, ctrlRepr_ret] at hd₁₀
  obtain ⟨c₁₁, hr₁₁, hd₁₁⟩ := D_rewind rfl (by decide) hd₁₀ (by simp <;> omega)
  try simp only [Function.update_idem, Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Nat.reduceAdd, C_ne_E, C_ne_K, C_ne_X, C_ne_CNT, C_ne_BUD, E_ne_C, E_ne_K, E_ne_X, E_ne_CNT, E_ne_BUD, K_ne_C, K_ne_E, K_ne_X, K_ne_CNT, K_ne_BUD, X_ne_C, X_ne_E, X_ne_K, X_ne_CNT, X_ne_BUD, CNT_ne_C, CNT_ne_E, CNT_ne_K, CNT_ne_X, CNT_ne_BUD, BUD_ne_C, BUD_ne_E, BUD_ne_K, BUD_ne_X, BUD_ne_CNT, overwrite_zero, overwrite_cons_succ, overwrite_cons_one_add, overwrite_append_nil', overwrite_append', List.cons_append, List.nil_append, List.append_nil, List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_append, List.length_nil, List.length_singleton, length_S, length_S_ofNat, Nat.add_zero, Nat.zero_add, List.drop_left', Nat.add_sub_cancel, Data.size_nil, Data.size_cons, Data.size_ofNat, S_cons, S_nil, ctrlRepr_var, ctrlRepr_nil, ctrlRepr_cons, ctrlRepr_elim, ctrlRepr_let, ctrlRepr_loop, ctrlRepr_const, ctrlRepr_ret] at hr₁₁ hd₁₁
  obtain ⟨c₁₂, hr₁₂, hd₁₂⟩ := D_copyUntil rfl (by decide) (by decide) hd₁₁
    (l₁ := kontRepr k ++ [.one, .one] ++ S b.toData ++ [.en]) (w := envRepr env') (l₂ := [.fr])
    (by simp [List.append_assoc]) (by simp <;> omega) (mem_envRepr_ne_fr env') rfl (by simp <;> omega)
  try simp only [Function.update_idem, Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Nat.reduceAdd, C_ne_E, C_ne_K, C_ne_X, C_ne_CNT, C_ne_BUD, E_ne_C, E_ne_K, E_ne_X, E_ne_CNT, E_ne_BUD, K_ne_C, K_ne_E, K_ne_X, K_ne_CNT, K_ne_BUD, X_ne_C, X_ne_E, X_ne_K, X_ne_CNT, X_ne_BUD, CNT_ne_C, CNT_ne_E, CNT_ne_K, CNT_ne_X, CNT_ne_BUD, BUD_ne_C, BUD_ne_E, BUD_ne_K, BUD_ne_X, BUD_ne_CNT, overwrite_zero, overwrite_cons_succ, overwrite_cons_one_add, overwrite_append_nil', overwrite_append', List.cons_append, List.nil_append, List.append_nil, List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_append, List.length_nil, List.length_singleton, length_S, length_S_ofNat, Nat.add_zero, Nat.zero_add, List.drop_left', Nat.add_sub_cancel, Data.size_nil, Data.size_cons, Data.size_ofNat, S_cons, S_nil, ctrlRepr_var, ctrlRepr_nil, ctrlRepr_cons, ctrlRepr_elim, ctrlRepr_let, ctrlRepr_loop, ctrlRepr_const, ctrlRepr_ret] at hd₁₂
  obtain ⟨c₁₃, hr₁₃, hd₁₃⟩ := D_eraseRight rfl (by decide) hd₁₂ (by simp <;> omega)
    (by simp only [Function.update_self, List.drop_left']; exact drop_env_ne_fr env _)
  try simp only [Function.update_idem, Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Nat.reduceAdd, C_ne_E, C_ne_K, C_ne_X, C_ne_CNT, C_ne_BUD, E_ne_C, E_ne_K, E_ne_X, E_ne_CNT, E_ne_BUD, K_ne_C, K_ne_E, K_ne_X, K_ne_CNT, K_ne_BUD, X_ne_C, X_ne_E, X_ne_K, X_ne_CNT, X_ne_BUD, CNT_ne_C, CNT_ne_E, CNT_ne_K, CNT_ne_X, CNT_ne_BUD, BUD_ne_C, BUD_ne_E, BUD_ne_K, BUD_ne_X, BUD_ne_CNT, overwrite_zero, overwrite_cons_succ, overwrite_cons_one_add, overwrite_append_nil', overwrite_append', List.cons_append, List.nil_append, List.append_nil, List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_append, List.length_nil, List.length_singleton, length_S, length_S_ofNat, Nat.add_zero, Nat.zero_add, List.drop_left', Nat.add_sub_cancel, Data.size_nil, Data.size_cons, Data.size_ofNat, S_cons, S_nil, ctrlRepr_var, ctrlRepr_nil, ctrlRepr_cons, ctrlRepr_elim, ctrlRepr_let, ctrlRepr_loop, ctrlRepr_const, ctrlRepr_ret] at hr₁₃ hd₁₃
  simp only [List.take_left'] at hd₁₃
  obtain ⟨n₁₄, hn₁₄, c₁₄, hr₁₄, hd₁₄⟩ := D_popEnv rfl (by decide) hd₁₃ (env' := env') (by simp)
  try simp only [Function.update_idem, Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Nat.reduceAdd, C_ne_E, C_ne_K, C_ne_X, C_ne_CNT, C_ne_BUD, E_ne_C, E_ne_K, E_ne_X, E_ne_CNT, E_ne_BUD, K_ne_C, K_ne_E, K_ne_X, K_ne_CNT, K_ne_BUD, X_ne_C, X_ne_E, X_ne_K, X_ne_CNT, X_ne_BUD, CNT_ne_C, CNT_ne_E, CNT_ne_K, CNT_ne_X, CNT_ne_BUD, BUD_ne_C, BUD_ne_E, BUD_ne_K, BUD_ne_X, BUD_ne_CNT, overwrite_zero, overwrite_cons_succ, overwrite_cons_one_add, overwrite_append_nil', overwrite_append', List.cons_append, List.nil_append, List.append_nil, List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_append, List.length_nil, List.length_singleton, length_S, length_S_ofNat, Nat.add_zero, Nat.zero_add, List.drop_left', Nat.add_sub_cancel, Data.size_nil, Data.size_cons, Data.size_ofNat, S_cons, S_nil, ctrlRepr_var, ctrlRepr_nil, ctrlRepr_cons, ctrlRepr_elim, ctrlRepr_let, ctrlRepr_loop, ctrlRepr_const, ctrlRepr_ret] at hd₁₄
  obtain ⟨c₁₅, hr₁₅, hd₁₅⟩ := D_rewind rfl (by decide) hd₁₄ (by simp <;> omega)
  try simp only [Function.update_idem, Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Nat.reduceAdd, C_ne_E, C_ne_K, C_ne_X, C_ne_CNT, C_ne_BUD, E_ne_C, E_ne_K, E_ne_X, E_ne_CNT, E_ne_BUD, K_ne_C, K_ne_E, K_ne_X, K_ne_CNT, K_ne_BUD, X_ne_C, X_ne_E, X_ne_K, X_ne_CNT, X_ne_BUD, CNT_ne_C, CNT_ne_E, CNT_ne_K, CNT_ne_X, CNT_ne_BUD, BUD_ne_C, BUD_ne_E, BUD_ne_K, BUD_ne_X, BUD_ne_CNT, overwrite_zero, overwrite_cons_succ, overwrite_cons_one_add, overwrite_append_nil', overwrite_append', List.cons_append, List.nil_append, List.append_nil, List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_append, List.length_nil, List.length_singleton, length_S, length_S_ofNat, Nat.add_zero, Nat.zero_add, List.drop_left', Nat.add_sub_cancel, Data.size_nil, Data.size_cons, Data.size_ofNat, S_cons, S_nil, ctrlRepr_var, ctrlRepr_nil, ctrlRepr_cons, ctrlRepr_elim, ctrlRepr_let, ctrlRepr_loop, ctrlRepr_const, ctrlRepr_ret] at hr₁₅ hd₁₅
  obtain ⟨n₁₆, hn₁₆, c₁₆, hr₁₆, hd₁₆⟩ := D_copyTree rfl (by decide) (by decide) (by decide) (by decide)
    hd₁₅ (by simp <;> omega) (v := v') (l₁ := []) (l₂ := (ds X).l.drop v'.size) (by simp <;> omega)
    (by simp <;> omega) (by simp <;> omega)
  try simp only [Function.update_idem, Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Nat.reduceAdd, C_ne_E, C_ne_K, C_ne_X, C_ne_CNT, C_ne_BUD, E_ne_C, E_ne_K, E_ne_X, E_ne_CNT, E_ne_BUD, K_ne_C, K_ne_E, K_ne_X, K_ne_CNT, K_ne_BUD, X_ne_C, X_ne_E, X_ne_K, X_ne_CNT, X_ne_BUD, CNT_ne_C, CNT_ne_E, CNT_ne_K, CNT_ne_X, CNT_ne_BUD, BUD_ne_C, BUD_ne_E, BUD_ne_K, BUD_ne_X, BUD_ne_CNT, overwrite_zero, overwrite_cons_succ, overwrite_cons_one_add, overwrite_append_nil', overwrite_append', List.cons_append, List.nil_append, List.append_nil, List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_append, List.length_nil, List.length_singleton, length_S, length_S_ofNat, Nat.add_zero, Nat.zero_add, List.drop_left', Nat.add_sub_cancel, Data.size_nil, Data.size_cons, Data.size_ofNat, S_cons, S_nil, ctrlRepr_var, ctrlRepr_nil, ctrlRepr_cons, ctrlRepr_elim, ctrlRepr_let, ctrlRepr_loop, ctrlRepr_const, ctrlRepr_ret] at hd₁₆
  obtain ⟨c₁₇, hr₁₇, hd₁₇⟩ := D_write rfl (by decide) hd₁₆ (by simp <;> omega)
  try simp only [Function.update_idem, Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Nat.reduceAdd, C_ne_E, C_ne_K, C_ne_X, C_ne_CNT, C_ne_BUD, E_ne_C, E_ne_K, E_ne_X, E_ne_CNT, E_ne_BUD, K_ne_C, K_ne_E, K_ne_X, K_ne_CNT, K_ne_BUD, X_ne_C, X_ne_E, X_ne_K, X_ne_CNT, X_ne_BUD, CNT_ne_C, CNT_ne_E, CNT_ne_K, CNT_ne_X, CNT_ne_BUD, BUD_ne_C, BUD_ne_E, BUD_ne_K, BUD_ne_X, BUD_ne_CNT, overwrite_zero, overwrite_cons_succ, overwrite_cons_one_add, overwrite_append_nil', overwrite_append', List.cons_append, List.nil_append, List.append_nil, List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_append, List.length_nil, List.length_singleton, length_S, length_S_ofNat, Nat.add_zero, Nat.zero_add, List.drop_left', Nat.add_sub_cancel, Data.size_nil, Data.size_cons, Data.size_ofNat, S_cons, S_nil, ctrlRepr_var, ctrlRepr_nil, ctrlRepr_cons, ctrlRepr_elim, ctrlRepr_let, ctrlRepr_loop, ctrlRepr_const, ctrlRepr_ret] at hd₁₇
  obtain ⟨c₁₈, hr₁₈, hd₁₈⟩ := D_move_right rfl (by decide) hd₁₇
  try simp only [Function.update_idem, Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Nat.reduceAdd, C_ne_E, C_ne_K, C_ne_X, C_ne_CNT, C_ne_BUD, E_ne_C, E_ne_K, E_ne_X, E_ne_CNT, E_ne_BUD, K_ne_C, K_ne_E, K_ne_X, K_ne_CNT, K_ne_BUD, X_ne_C, X_ne_E, X_ne_K, X_ne_CNT, X_ne_BUD, CNT_ne_C, CNT_ne_E, CNT_ne_K, CNT_ne_X, CNT_ne_BUD, BUD_ne_C, BUD_ne_E, BUD_ne_K, BUD_ne_X, BUD_ne_CNT, overwrite_zero, overwrite_cons_succ, overwrite_cons_one_add, overwrite_append_nil', overwrite_append', List.cons_append, List.nil_append, List.append_nil, List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_append, List.length_nil, List.length_singleton, length_S, length_S_ofNat, Nat.add_zero, Nat.zero_add, List.drop_left', Nat.add_sub_cancel, Data.size_nil, Data.size_cons, Data.size_ofNat, S_cons, S_nil, ctrlRepr_var, ctrlRepr_nil, ctrlRepr_cons, ctrlRepr_elim, ctrlRepr_let, ctrlRepr_loop, ctrlRepr_const, ctrlRepr_ret] at hd₁₈
  obtain ⟨c₁₉, hr₁₉, hd₁₉⟩ := D_popBack rfl (by decide) hd₁₈
    (l₁ := kontRepr k ++ [.one, .one] ++ S b.toData ++ [.en]) (w := envRepr env') (a := .fr)
    (by simp [List.append_assoc]) (by simp <;> omega) (mem_envRepr_ne_en env')
    (Or.inr ⟨kontRepr k ++ [.one, .one] ++ S b.toData, by simp⟩)
  try simp only [Function.update_idem, Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Nat.reduceAdd, C_ne_E, C_ne_K, C_ne_X, C_ne_CNT, C_ne_BUD, E_ne_C, E_ne_K, E_ne_X, E_ne_CNT, E_ne_BUD, K_ne_C, K_ne_E, K_ne_X, K_ne_CNT, K_ne_BUD, X_ne_C, X_ne_E, X_ne_K, X_ne_CNT, X_ne_BUD, CNT_ne_C, CNT_ne_E, CNT_ne_K, CNT_ne_X, CNT_ne_BUD, BUD_ne_C, BUD_ne_E, BUD_ne_K, BUD_ne_X, BUD_ne_CNT, overwrite_zero, overwrite_cons_succ, overwrite_cons_one_add, overwrite_append_nil', overwrite_append', List.cons_append, List.nil_append, List.append_nil, List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_append, List.length_nil, List.length_singleton, length_S, length_S_ofNat, Nat.add_zero, Nat.zero_add, List.drop_left', Nat.add_sub_cancel, Data.size_nil, Data.size_cons, Data.size_ofNat, S_cons, S_nil, ctrlRepr_var, ctrlRepr_nil, ctrlRepr_cons, ctrlRepr_elim, ctrlRepr_let, ctrlRepr_loop, ctrlRepr_const, ctrlRepr_ret] at hd₁₉
  obtain ⟨c₂₀, hr₂₀, hd₂₀⟩ := D_rewind rfl (by decide) hd₁₉ (by simp <;> omega)
  try simp only [Function.update_idem, Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Nat.reduceAdd, C_ne_E, C_ne_K, C_ne_X, C_ne_CNT, C_ne_BUD, E_ne_C, E_ne_K, E_ne_X, E_ne_CNT, E_ne_BUD, K_ne_C, K_ne_E, K_ne_X, K_ne_CNT, K_ne_BUD, X_ne_C, X_ne_E, X_ne_K, X_ne_CNT, X_ne_BUD, CNT_ne_C, CNT_ne_E, CNT_ne_K, CNT_ne_X, CNT_ne_BUD, BUD_ne_C, BUD_ne_E, BUD_ne_K, BUD_ne_X, BUD_ne_CNT, overwrite_zero, overwrite_cons_succ, overwrite_cons_one_add, overwrite_append_nil', overwrite_append', List.cons_append, List.nil_append, List.append_nil, List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_append, List.length_nil, List.length_singleton, length_S, length_S_ofNat, Nat.add_zero, Nat.zero_add, List.drop_left', Nat.add_sub_cancel, Data.size_nil, Data.size_cons, Data.size_ofNat, S_cons, S_nil, ctrlRepr_var, ctrlRepr_nil, ctrlRepr_cons, ctrlRepr_elim, ctrlRepr_let, ctrlRepr_loop, ctrlRepr_const, ctrlRepr_ret] at hr₂₀ hd₂₀
  obtain ⟨c₂₁, hr₂₁, hd₂₁⟩ := D_copyUntil rfl (by decide) (by decide) hd₂₀ (l₁ := [])
    (w := envRepr env'.tail ++ S v' ++ [.sep]) (l₂ := []) (by simp [List.append_assoc])
    (by simp <;> omega) (fun _ _ => Option.some_ne_none _) rfl (by simp <;> omega)
  try simp only [Function.update_idem, Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Nat.reduceAdd, C_ne_E, C_ne_K, C_ne_X, C_ne_CNT, C_ne_BUD, E_ne_C, E_ne_K, E_ne_X, E_ne_CNT, E_ne_BUD, K_ne_C, K_ne_E, K_ne_X, K_ne_CNT, K_ne_BUD, X_ne_C, X_ne_E, X_ne_K, X_ne_CNT, X_ne_BUD, CNT_ne_C, CNT_ne_E, CNT_ne_K, CNT_ne_X, CNT_ne_BUD, BUD_ne_C, BUD_ne_E, BUD_ne_K, BUD_ne_X, BUD_ne_CNT, overwrite_zero, overwrite_cons_succ, overwrite_cons_one_add, overwrite_append_nil', overwrite_append', List.cons_append, List.nil_append, List.append_nil, List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_append, List.length_nil, List.length_singleton, length_S, length_S_ofNat, Nat.add_zero, Nat.zero_add, List.drop_left', Nat.add_sub_cancel, Data.size_nil, Data.size_cons, Data.size_ofNat, S_cons, S_nil, ctrlRepr_var, ctrlRepr_nil, ctrlRepr_cons, ctrlRepr_elim, ctrlRepr_let, ctrlRepr_loop, ctrlRepr_const, ctrlRepr_ret] at hd₂₁
  obtain ⟨c₂₂, hr₂₂, hd₂₂⟩ := D_write rfl (by decide) hd₂₁ (by simp <;> omega)
  try simp only [Function.update_idem, Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Nat.reduceAdd, C_ne_E, C_ne_K, C_ne_X, C_ne_CNT, C_ne_BUD, E_ne_C, E_ne_K, E_ne_X, E_ne_CNT, E_ne_BUD, K_ne_C, K_ne_E, K_ne_X, K_ne_CNT, K_ne_BUD, X_ne_C, X_ne_E, X_ne_K, X_ne_CNT, X_ne_BUD, CNT_ne_C, CNT_ne_E, CNT_ne_K, CNT_ne_X, CNT_ne_BUD, BUD_ne_C, BUD_ne_E, BUD_ne_K, BUD_ne_X, BUD_ne_CNT, overwrite_zero, overwrite_cons_succ, overwrite_cons_one_add, overwrite_append_nil', overwrite_append', List.cons_append, List.nil_append, List.append_nil, List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_append, List.length_nil, List.length_singleton, length_S, length_S_ofNat, Nat.add_zero, Nat.zero_add, List.drop_left', Nat.add_sub_cancel, Data.size_nil, Data.size_cons, Data.size_ofNat, S_cons, S_nil, ctrlRepr_var, ctrlRepr_nil, ctrlRepr_cons, ctrlRepr_elim, ctrlRepr_let, ctrlRepr_loop, ctrlRepr_const, ctrlRepr_ret] at hd₂₂
  obtain ⟨c₂₃, hr₂₃, hd₂₃⟩ := D_move_left rfl (by decide) hd₂₂ (by simp <;> omega)
  try simp only [Function.update_idem, Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Nat.reduceAdd, C_ne_E, C_ne_K, C_ne_X, C_ne_CNT, C_ne_BUD, E_ne_C, E_ne_K, E_ne_X, E_ne_CNT, E_ne_BUD, K_ne_C, K_ne_E, K_ne_X, K_ne_CNT, K_ne_BUD, X_ne_C, X_ne_E, X_ne_K, X_ne_CNT, X_ne_BUD, CNT_ne_C, CNT_ne_E, CNT_ne_K, CNT_ne_X, CNT_ne_BUD, BUD_ne_C, BUD_ne_E, BUD_ne_K, BUD_ne_X, BUD_ne_CNT, overwrite_zero, overwrite_cons_succ, overwrite_cons_one_add, overwrite_append_nil', overwrite_append', List.cons_append, List.nil_append, List.append_nil, List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_append, List.length_nil, List.length_singleton, length_S, length_S_ofNat, Nat.add_zero, Nat.zero_add, List.drop_left', Nat.add_sub_cancel, Data.size_nil, Data.size_cons, Data.size_ofNat, S_cons, S_nil, ctrlRepr_var, ctrlRepr_nil, ctrlRepr_cons, ctrlRepr_elim, ctrlRepr_let, ctrlRepr_loop, ctrlRepr_const, ctrlRepr_ret] at hd₂₃
  obtain ⟨c₂₄, hr₂₄, hd₂₄⟩ := D_leftToMarker rfl (by decide) hd₂₃ (l₁ := kontRepr k)
    (w := .one :: .one :: (S b.toData ++ [.en] ++ envRepr (v' :: env'.tail))) (l₂ := [.fr])
    (by simp [List.append_assoc]) (by simp <;> omega)
    (by simpa [frameBody_loop1] using frameBody_ne_fr (.loop1 b (v' :: env'.tail)))
    (kontRepr_nil_or_fr k)
  try simp only [Function.update_idem, Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Nat.reduceAdd, C_ne_E, C_ne_K, C_ne_X, C_ne_CNT, C_ne_BUD, E_ne_C, E_ne_K, E_ne_X, E_ne_CNT, E_ne_BUD, K_ne_C, K_ne_E, K_ne_X, K_ne_CNT, K_ne_BUD, X_ne_C, X_ne_E, X_ne_K, X_ne_CNT, X_ne_BUD, CNT_ne_C, CNT_ne_E, CNT_ne_K, CNT_ne_X, CNT_ne_BUD, BUD_ne_C, BUD_ne_E, BUD_ne_K, BUD_ne_X, BUD_ne_CNT, overwrite_zero, overwrite_cons_succ, overwrite_cons_one_add, overwrite_append_nil', overwrite_append', List.cons_append, List.nil_append, List.append_nil, List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_append, List.length_nil, List.length_singleton, length_S, length_S_ofNat, Nat.add_zero, Nat.zero_add, List.drop_left', Nat.add_sub_cancel, Data.size_nil, Data.size_cons, Data.size_ofNat, S_cons, S_nil, ctrlRepr_var, ctrlRepr_nil, ctrlRepr_cons, ctrlRepr_elim, ctrlRepr_let, ctrlRepr_loop, ctrlRepr_const, ctrlRepr_ret] at hd₂₄
  obtain ⟨c₂₅, hr₂₅, hd₂₅⟩ := D_move_right rfl (by decide) hd₂₄
  try simp only [Function.update_idem, Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Nat.reduceAdd, C_ne_E, C_ne_K, C_ne_X, C_ne_CNT, C_ne_BUD, E_ne_C, E_ne_K, E_ne_X, E_ne_CNT, E_ne_BUD, K_ne_C, K_ne_E, K_ne_X, K_ne_CNT, K_ne_BUD, X_ne_C, X_ne_E, X_ne_K, X_ne_CNT, X_ne_BUD, CNT_ne_C, CNT_ne_E, CNT_ne_K, CNT_ne_X, CNT_ne_BUD, BUD_ne_C, BUD_ne_E, BUD_ne_K, BUD_ne_X, BUD_ne_CNT, overwrite_zero, overwrite_cons_succ, overwrite_cons_one_add, overwrite_append_nil', overwrite_append', List.cons_append, List.nil_append, List.append_nil, List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_append, List.length_nil, List.length_singleton, length_S, length_S_ofNat, Nat.add_zero, Nat.zero_add, List.drop_left', Nat.add_sub_cancel, Data.size_nil, Data.size_cons, Data.size_ofNat, S_cons, S_nil, ctrlRepr_var, ctrlRepr_nil, ctrlRepr_cons, ctrlRepr_elim, ctrlRepr_let, ctrlRepr_loop, ctrlRepr_const, ctrlRepr_ret] at hd₂₅
  obtain ⟨c₂₆, hr₂₆, hd₂₆⟩ := D_move_right rfl (by decide) hd₂₅
  try simp only [Function.update_idem, Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Nat.reduceAdd, C_ne_E, C_ne_K, C_ne_X, C_ne_CNT, C_ne_BUD, E_ne_C, E_ne_K, E_ne_X, E_ne_CNT, E_ne_BUD, K_ne_C, K_ne_E, K_ne_X, K_ne_CNT, K_ne_BUD, X_ne_C, X_ne_E, X_ne_K, X_ne_CNT, X_ne_BUD, CNT_ne_C, CNT_ne_E, CNT_ne_K, CNT_ne_X, CNT_ne_BUD, BUD_ne_C, BUD_ne_E, BUD_ne_K, BUD_ne_X, BUD_ne_CNT, overwrite_zero, overwrite_cons_succ, overwrite_cons_one_add, overwrite_append_nil', overwrite_append', List.cons_append, List.nil_append, List.append_nil, List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_append, List.length_nil, List.length_singleton, length_S, length_S_ofNat, Nat.add_zero, Nat.zero_add, List.drop_left', Nat.add_sub_cancel, Data.size_nil, Data.size_cons, Data.size_ofNat, S_cons, S_nil, ctrlRepr_var, ctrlRepr_nil, ctrlRepr_cons, ctrlRepr_elim, ctrlRepr_let, ctrlRepr_loop, ctrlRepr_const, ctrlRepr_ret] at hd₂₆
  obtain ⟨c₂₇, hr₂₇, hd₂₇⟩ := D_rewind rfl (by decide) hd₂₆ (by simp <;> omega)
  try simp only [Function.update_idem, Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Nat.reduceAdd, C_ne_E, C_ne_K, C_ne_X, C_ne_CNT, C_ne_BUD, E_ne_C, E_ne_K, E_ne_X, E_ne_CNT, E_ne_BUD, K_ne_C, K_ne_E, K_ne_X, K_ne_CNT, K_ne_BUD, X_ne_C, X_ne_E, X_ne_K, X_ne_CNT, X_ne_BUD, CNT_ne_C, CNT_ne_E, CNT_ne_K, CNT_ne_X, CNT_ne_BUD, BUD_ne_C, BUD_ne_E, BUD_ne_K, BUD_ne_X, BUD_ne_CNT, overwrite_zero, overwrite_cons_succ, overwrite_cons_one_add, overwrite_append_nil', overwrite_append', List.cons_append, List.nil_append, List.append_nil, List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_append, List.length_nil, List.length_singleton, length_S, length_S_ofNat, Nat.add_zero, Nat.zero_add, List.drop_left', Nat.add_sub_cancel, Data.size_nil, Data.size_cons, Data.size_ofNat, S_cons, S_nil, ctrlRepr_var, ctrlRepr_nil, ctrlRepr_cons, ctrlRepr_elim, ctrlRepr_let, ctrlRepr_loop, ctrlRepr_const, ctrlRepr_ret] at hr₂₇ hd₂₇
  obtain ⟨n₂₈, hn₂₈, c₂₈, hr₂₈, hd₂₈⟩ := D_copyTree rfl (by decide) (by decide) (by decide) (by decide)
    hd₂₇ (by simp <;> omega) (v := b.toData) (l₁ := kontRepr k ++ [.one, .one])
    (l₂ := [.en] ++ (envRepr env'.tail ++ S v' ++ [.sep]) ++ [.fr]) (by simp [List.append_assoc])
    (by simp <;> omega) (by simp <;> omega)
  try simp only [Function.update_idem, Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Nat.reduceAdd, C_ne_E, C_ne_K, C_ne_X, C_ne_CNT, C_ne_BUD, E_ne_C, E_ne_K, E_ne_X, E_ne_CNT, E_ne_BUD, K_ne_C, K_ne_E, K_ne_X, K_ne_CNT, K_ne_BUD, X_ne_C, X_ne_E, X_ne_K, X_ne_CNT, X_ne_BUD, CNT_ne_C, CNT_ne_E, CNT_ne_K, CNT_ne_X, CNT_ne_BUD, BUD_ne_C, BUD_ne_E, BUD_ne_K, BUD_ne_X, BUD_ne_CNT, overwrite_zero, overwrite_cons_succ, overwrite_cons_one_add, overwrite_append_nil', overwrite_append', List.cons_append, List.nil_append, List.append_nil, List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_append, List.length_nil, List.length_singleton, length_S, length_S_ofNat, Nat.add_zero, Nat.zero_add, List.drop_left', Nat.add_sub_cancel, Data.size_nil, Data.size_cons, Data.size_ofNat, S_cons, S_nil, ctrlRepr_var, ctrlRepr_nil, ctrlRepr_cons, ctrlRepr_elim, ctrlRepr_let, ctrlRepr_loop, ctrlRepr_const, ctrlRepr_ret] at hd₂₈
  obtain ⟨c₂₉, hr₂₉, hd₂₉⟩ := D_rewind rfl (by decide) hd₂₈ (by simp <;> omega)
  try simp only [Function.update_idem, Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Nat.reduceAdd, C_ne_E, C_ne_K, C_ne_X, C_ne_CNT, C_ne_BUD, E_ne_C, E_ne_K, E_ne_X, E_ne_CNT, E_ne_BUD, K_ne_C, K_ne_E, K_ne_X, K_ne_CNT, K_ne_BUD, X_ne_C, X_ne_E, X_ne_K, X_ne_CNT, X_ne_BUD, CNT_ne_C, CNT_ne_E, CNT_ne_K, CNT_ne_X, CNT_ne_BUD, BUD_ne_C, BUD_ne_E, BUD_ne_K, BUD_ne_X, BUD_ne_CNT, overwrite_zero, overwrite_cons_succ, overwrite_cons_one_add, overwrite_append_nil', overwrite_append', List.cons_append, List.nil_append, List.append_nil, List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_append, List.length_nil, List.length_singleton, length_S, length_S_ofNat, Nat.add_zero, Nat.zero_add, List.drop_left', Nat.add_sub_cancel, Data.size_nil, Data.size_cons, Data.size_ofNat, S_cons, S_nil, ctrlRepr_var, ctrlRepr_nil, ctrlRepr_cons, ctrlRepr_elim, ctrlRepr_let, ctrlRepr_loop, ctrlRepr_const, ctrlRepr_ret] at hr₂₉ hd₂₉
  obtain ⟨c₃₀, hr₃₀, hd₃₀⟩ := D_write rfl (by decide) hd₂₉ (by simp <;> omega)
  try simp only [Function.update_idem, Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Nat.reduceAdd, C_ne_E, C_ne_K, C_ne_X, C_ne_CNT, C_ne_BUD, E_ne_C, E_ne_K, E_ne_X, E_ne_CNT, E_ne_BUD, K_ne_C, K_ne_E, K_ne_X, K_ne_CNT, K_ne_BUD, X_ne_C, X_ne_E, X_ne_K, X_ne_CNT, X_ne_BUD, CNT_ne_C, CNT_ne_E, CNT_ne_K, CNT_ne_X, CNT_ne_BUD, BUD_ne_C, BUD_ne_E, BUD_ne_K, BUD_ne_X, BUD_ne_CNT, overwrite_zero, overwrite_cons_succ, overwrite_cons_one_add, overwrite_append_nil', overwrite_append', List.cons_append, List.nil_append, List.append_nil, List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_append, List.length_nil, List.length_singleton, length_S, length_S_ofNat, Nat.add_zero, Nat.zero_add, List.drop_left', Nat.add_sub_cancel, Data.size_nil, Data.size_cons, Data.size_ofNat, S_cons, S_nil, ctrlRepr_var, ctrlRepr_nil, ctrlRepr_cons, ctrlRepr_elim, ctrlRepr_let, ctrlRepr_loop, ctrlRepr_const, ctrlRepr_ret] at hd₃₀
  obtain ⟨c₃₁, hr₃₁, hd₃₁⟩ := D_rewind rfl (by decide) hd₃₀ (by simp <;> omega)
  try simp only [Function.update_idem, Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Nat.reduceAdd, C_ne_E, C_ne_K, C_ne_X, C_ne_CNT, C_ne_BUD, E_ne_C, E_ne_K, E_ne_X, E_ne_CNT, E_ne_BUD, K_ne_C, K_ne_E, K_ne_X, K_ne_CNT, K_ne_BUD, X_ne_C, X_ne_E, X_ne_K, X_ne_CNT, X_ne_BUD, CNT_ne_C, CNT_ne_E, CNT_ne_K, CNT_ne_X, CNT_ne_BUD, BUD_ne_C, BUD_ne_E, BUD_ne_K, BUD_ne_X, BUD_ne_CNT, overwrite_zero, overwrite_cons_succ, overwrite_cons_one_add, overwrite_append_nil', overwrite_append', List.cons_append, List.nil_append, List.append_nil, List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_append, List.length_nil, List.length_singleton, length_S, length_S_ofNat, Nat.add_zero, Nat.zero_add, List.drop_left', Nat.add_sub_cancel, Data.size_nil, Data.size_cons, Data.size_ofNat, S_cons, S_nil, ctrlRepr_var, ctrlRepr_nil, ctrlRepr_cons, ctrlRepr_elim, ctrlRepr_let, ctrlRepr_loop, ctrlRepr_const, ctrlRepr_ret] at hr₃₁ hd₃₁
  obtain ⟨n₃₂, hn₃₂, c₃₂, hr₃₂, hd₃₂⟩ := D_copyTree rfl (by decide) (by decide) (by decide) (by decide)
    hd₃₁ (by simp <;> omega) (v := b.toData) (l₁ := [])
    (l₂ := (S v' ++ (ds X).l.drop v'.size).drop b.toData.size) (by simp <;> omega) (by simp <;> omega)
    (by simp <;> omega)
  try simp only [Function.update_idem, Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Nat.reduceAdd, C_ne_E, C_ne_K, C_ne_X, C_ne_CNT, C_ne_BUD, E_ne_C, E_ne_K, E_ne_X, E_ne_CNT, E_ne_BUD, K_ne_C, K_ne_E, K_ne_X, K_ne_CNT, K_ne_BUD, X_ne_C, X_ne_E, X_ne_K, X_ne_CNT, X_ne_BUD, CNT_ne_C, CNT_ne_E, CNT_ne_K, CNT_ne_X, CNT_ne_BUD, BUD_ne_C, BUD_ne_E, BUD_ne_K, BUD_ne_X, BUD_ne_CNT, overwrite_zero, overwrite_cons_succ, overwrite_cons_one_add, overwrite_append_nil', overwrite_append', List.cons_append, List.nil_append, List.append_nil, List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_append, List.length_nil, List.length_singleton, length_S, length_S_ofNat, Nat.add_zero, Nat.zero_add, List.drop_left', Nat.add_sub_cancel, Data.size_nil, Data.size_cons, Data.size_ofNat, S_cons, S_nil, ctrlRepr_var, ctrlRepr_nil, ctrlRepr_cons, ctrlRepr_elim, ctrlRepr_let, ctrlRepr_loop, ctrlRepr_const, ctrlRepr_ret] at hd₃₂
  obtain ⟨c₃₃, hr₃₃, hd₃₃⟩ := D_toEnd rfl (by decide) hd₃₂ (by simp <;> omega)
  try simp only [Function.update_idem, Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Nat.reduceAdd, C_ne_E, C_ne_K, C_ne_X, C_ne_CNT, C_ne_BUD, E_ne_C, E_ne_K, E_ne_X, E_ne_CNT, E_ne_BUD, K_ne_C, K_ne_E, K_ne_X, K_ne_CNT, K_ne_BUD, X_ne_C, X_ne_E, X_ne_K, X_ne_CNT, X_ne_BUD, CNT_ne_C, CNT_ne_E, CNT_ne_K, CNT_ne_X, CNT_ne_BUD, BUD_ne_C, BUD_ne_E, BUD_ne_K, BUD_ne_X, BUD_ne_CNT, overwrite_zero, overwrite_cons_succ, overwrite_cons_one_add, overwrite_append_nil', overwrite_append', List.cons_append, List.nil_append, List.append_nil, List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_append, List.length_nil, List.length_singleton, length_S, length_S_ofNat, Nat.add_zero, Nat.zero_add, List.drop_left', Nat.add_sub_cancel, Data.size_nil, Data.size_cons, Data.size_ofNat, S_cons, S_nil, ctrlRepr_var, ctrlRepr_nil, ctrlRepr_cons, ctrlRepr_elim, ctrlRepr_let, ctrlRepr_loop, ctrlRepr_const, ctrlRepr_ret] at hr₃₃ hd₃₃
  have htail : (envRepr env'.tail).length ≤ (envRepr env').length := by
    cases env' <;> simp
  have hR := hr₁.trans hr₂
  have hR := hR.trans hr₃
  have hR := hR.trans hr₄
  have hR := hR.trans hr₅
  have hR := hR.trans hr₆
  have hR := hR.trans hr₇
  have hR := hR.trans hr₈
  have hR := hR.trans hr₉
  have hR := hR.trans hr₁₀
  have hR := hR.trans hr₁₁
  have hR := hR.trans hr₁₂
  have hR := hR.trans hr₁₃
  have hR := hR.trans hr₁₄
  have hR := hR.trans hr₁₅
  have hR := hR.trans hr₁₆
  have hR := hR.trans hr₁₇
  have hR := hR.trans hr₁₈
  have hR := hR.trans hr₁₉
  have hR := hR.trans hr₂₀
  have hR := hR.trans hr₂₁
  have hR := hR.trans hr₂₂
  have hR := hR.trans hr₂₃
  have hR := hR.trans hr₂₄
  have hR := hR.trans hr₂₅
  have hR := hR.trans hr₂₆
  have hR := hR.trans hr₂₇
  have hR := hR.trans hr₂₈
  have hR := hR.trans hr₂₉
  have hR := hR.trans hr₃₀
  have hR := hR.trans hr₃₁
  have hR := hR.trans hr₃₂
  have hR := hR.trans hr₃₃
  refine ⟨_, ?_, c₃₃, _, hR.cast_out (by simp), hd₃₃, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [caseBound, sz, ctrlRepr_ret, kontRepr_cons', frameBody_loop1, List.length_cons,
      List.length_append, length_S, List.length_singleton, List.length_nil, List.length_drop,
      Data.size_cons, Data.size_nil, S_cons, S_nil, envRepr_cons]
    omega
  · simp [ctrlRepr] <;> omega
  · simp [List.append_assoc] <;> omega
  · simp [kontRepr_cons, frameRepr, List.append_assoc] <;> omega
  · simp [hX]
  · simp [hX]
  · simp [hX]
  · (try simp only [Function.update_idem, Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Nat.reduceAdd, C_ne_E, C_ne_K, C_ne_X, C_ne_CNT, C_ne_BUD, E_ne_C, E_ne_K, E_ne_X, E_ne_CNT, E_ne_BUD, K_ne_C, K_ne_E, K_ne_X, K_ne_CNT, K_ne_BUD, X_ne_C, X_ne_E, X_ne_K, X_ne_CNT, X_ne_BUD, CNT_ne_C, CNT_ne_E, CNT_ne_K, CNT_ne_X, CNT_ne_BUD, BUD_ne_C, BUD_ne_E, BUD_ne_K, BUD_ne_X, BUD_ne_CNT, overwrite_zero, overwrite_cons_succ, overwrite_cons_one_add, overwrite_append_nil', overwrite_append', List.cons_append, List.nil_append, List.append_nil, List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_append, List.length_nil, List.length_singleton, length_S, length_S_ofNat, Nat.add_zero, Nat.zero_add, List.drop_left', Nat.add_sub_cancel, Data.size_nil, Data.size_cons, Data.size_ofNat, S_cons, S_nil, ctrlRepr_var, ctrlRepr_nil, ctrlRepr_cons, ctrlRepr_elim, ctrlRepr_let, ctrlRepr_loop, ctrlRepr_const, ctrlRepr_ret])
    simp only [sz, ctrlRepr_ret, kontRepr_cons', frameBody_loop1, List.length_cons, List.length_append,
      length_S, List.length_singleton, List.length_drop, List.length_nil, Data.size_cons, Data.size_nil,
      S_cons, S_nil]
    omega

/-! ## The final check -/

/-- The control and the tape `C` alone (the stack head may sit before the tape). -/
def CDesc (c : Cfg input) (q : Option Ctl) (s : TapeSt) : Prop :=
  c.state = q ∧ TapeIs (c.workTapes C) (c.workTapePos C) s

theorem F_move_right {k : ProgId} {pc : Fin maxPc} {c : Cfg input} {l : List Sym} {p : ℕ}
    (hins : instrAt k pc = .move C true) (hpc : pc.val + 1 < maxPc) (h : CDesc c (at_ k pc) ⟨l, p⟩) :
    ∃ c', Reach c 1 c' [] ∧ CDesc c' (next_ k pc hpc) ⟨l, p + 1⟩ := by
  obtain ⟨c', hr, hs, hu, htape, hpos⟩ := exec_move hins hpc c h.1
  exact ⟨c', hr, hs, h.2.of_same htape (by rw [hpos, h.2.pos_eq]; simp)⟩

theorem F_branch_taken {k : ProgId} {pc : Fin maxPc} {c : Cfg input} {l : List Sym} {p : ℕ}
    {s : Option Sym} {target : ProgId} (hins : instrAt k pc = .branch C s target)
    (h : CDesc c (at_ k pc) ⟨l, p⟩) (hs : l[p]? = s) :
    ∃ c', Reach c 1 c' [] ∧ CDesc c' (at_ target ⟨0, by decide⟩) ⟨l, p⟩ := by
  obtain ⟨c', hr, hst, hu, hall⟩ := exec_branch_taken hins c h.1 (by rw [h.2.read_pos]; exact hs)
  exact ⟨c', hr, hst, h.2.of_same (hall C).1 ((hall C).2.trans h.2.pos_eq)⟩

theorem F_branch_not {k : ProgId} {pc : Fin maxPc} {c : Cfg input} {l : List Sym} {p : ℕ}
    {s : Option Sym} {target : ProgId} (hins : instrAt k pc = .branch C s target)
    (hpc : pc.val + 1 < maxPc) (h : CDesc c (at_ k pc) ⟨l, p⟩) (hs : l[p]? ≠ s) :
    ∃ c', Reach c 1 c' [] ∧ CDesc c' (next_ k pc hpc) ⟨l, p⟩ := by
  obtain ⟨c', hr, hst, hu, hall⟩ := exec_branch_not hins hpc c h.1 (by rw [h.2.read_pos]; exact hs)
  exact ⟨c', hr, hst, h.2.of_same (hall C).1 ((hall C).2.trans h.2.pos_eq)⟩

theorem F_emit {k : ProgId} {pc : Fin maxPc} {c : Cfg input} {l : List Sym} {p : ℕ} {s : Sym}
    (hins : instrAt k pc = .emit s) (hpc : pc.val + 1 < maxPc) (h : CDesc c (at_ k pc) ⟨l, p⟩) :
    ∃ c', Reach c 1 c' [s] ∧ CDesc c' (next_ k pc hpc) ⟨l, p⟩ := by
  obtain ⟨c', hr, hst, hu, hall⟩ := exec_emit hins hpc c h.1
  exact ⟨c', hr, hst, h.2.of_same (hall C).1 ((hall C).2.trans h.2.pos_eq)⟩

theorem F_halt {k : ProgId} {pc : Fin maxPc} {c : Cfg input} {s : TapeSt}
    (hins : instrAt k pc = .halt) (h : CDesc c (at_ k pc) s) :
    ∃ c', Reach c 1 c' [] ∧ c'.state = none :=
  have := exec_halt hins c h.1
  ⟨_, ⟨rfl, this.2⟩, this.1⟩

/-- `U` accepts from `c` within `n` silent steps followed by the output `1`. -/
def AcceptsFrom (c : Cfg input) (n : ℕ) : Prop := ∃ c', Reach c n c' [.one] ∧ c'.state = none

/-- The final check on `ret v` with an empty stack: accept iff `v = encode true`. -/
theorem final_run {c : Cfg input} {ds : WT → TapeSt} (hd : Desc c (at_ .dispatch 0) ds)
    {v : Data} {env : Env} {r : ℕ}
    (hr : RepOf ds ⟨.ret v, env, []⟩ r (ctrlRepr (.ret v)).length (kontRepr []).length) :
    (v = Data.ofBool true → ∃ n ≤ v.size + 16, AcceptsFrom c n) ∧
    (v ≠ Data.ofBool true → HaltsIn c (v.size + 16)) := by
  obtain ⟨g, hds⟩ := hr.eq
  rw [hds] at hd
  try simp only [Function.update_idem, Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Nat.reduceAdd, C_ne_E, C_ne_K, C_ne_X, C_ne_CNT, C_ne_BUD, E_ne_C, E_ne_K, E_ne_X, E_ne_CNT, E_ne_BUD, K_ne_C, K_ne_E, K_ne_X, K_ne_CNT, K_ne_BUD, X_ne_C, X_ne_E, X_ne_K, X_ne_CNT, X_ne_BUD, CNT_ne_C, CNT_ne_E, CNT_ne_K, CNT_ne_X, CNT_ne_BUD, BUD_ne_C, BUD_ne_E, BUD_ne_K, BUD_ne_X, BUD_ne_CNT, overwrite_zero, overwrite_cons_succ, overwrite_cons_one_add, overwrite_append_nil', overwrite_append', List.cons_append, List.nil_append, List.append_nil, List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_append, List.length_nil, List.length_singleton, length_S, length_S_ofNat, Nat.add_zero, Nat.zero_add, List.drop_left', Nat.add_sub_cancel, Data.size_nil, Data.size_cons, Data.size_ofNat, S_cons, S_nil, ctrlRepr_var, ctrlRepr_nil, ctrlRepr_cons, ctrlRepr_elim, ctrlRepr_let, ctrlRepr_loop, ctrlRepr_const, ctrlRepr_ret] at hd
  obtain ⟨c₁, hr₁, hd₁⟩ := D_rewind rfl (by decide) hd (by simp <;> omega)
  try simp only [Function.update_idem, Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Nat.reduceAdd, C_ne_E, C_ne_K, C_ne_X, C_ne_CNT, C_ne_BUD, E_ne_C, E_ne_K, E_ne_X, E_ne_CNT, E_ne_BUD, K_ne_C, K_ne_E, K_ne_X, K_ne_CNT, K_ne_BUD, X_ne_C, X_ne_E, X_ne_K, X_ne_CNT, X_ne_BUD, CNT_ne_C, CNT_ne_E, CNT_ne_K, CNT_ne_X, CNT_ne_BUD, BUD_ne_C, BUD_ne_E, BUD_ne_K, BUD_ne_X, BUD_ne_CNT, overwrite_zero, overwrite_cons_succ, overwrite_cons_one_add, overwrite_append_nil', overwrite_append', List.cons_append, List.nil_append, List.append_nil, List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_append, List.length_nil, List.length_singleton, length_S, length_S_ofNat, Nat.add_zero, Nat.zero_add, List.drop_left', Nat.add_sub_cancel, Data.size_nil, Data.size_cons, Data.size_ofNat, S_cons, S_nil, ctrlRepr_var, ctrlRepr_nil, ctrlRepr_cons, ctrlRepr_elim, ctrlRepr_let, ctrlRepr_loop, ctrlRepr_const, ctrlRepr_ret] at hr₁ hd₁
  obtain ⟨c₂, hr₂, hd₂⟩ := D_branch_not rfl (by decide) hd₁ (by simp)
  obtain ⟨c₃, hr₃, hd₃⟩ := D_move_right rfl (by decide) hd₂
  try simp only [Function.update_idem, Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Nat.reduceAdd, C_ne_E, C_ne_K, C_ne_X, C_ne_CNT, C_ne_BUD, E_ne_C, E_ne_K, E_ne_X, E_ne_CNT, E_ne_BUD, K_ne_C, K_ne_E, K_ne_X, K_ne_CNT, K_ne_BUD, X_ne_C, X_ne_E, X_ne_K, X_ne_CNT, X_ne_BUD, CNT_ne_C, CNT_ne_E, CNT_ne_K, CNT_ne_X, CNT_ne_BUD, BUD_ne_C, BUD_ne_E, BUD_ne_K, BUD_ne_X, BUD_ne_CNT, overwrite_zero, overwrite_cons_succ, overwrite_cons_one_add, overwrite_append_nil', overwrite_append', List.cons_append, List.nil_append, List.append_nil, List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_append, List.length_nil, List.length_singleton, length_S, length_S_ofNat, Nat.add_zero, Nat.zero_add, List.drop_left', Nat.add_sub_cancel, Data.size_nil, Data.size_cons, Data.size_ofNat, S_cons, S_nil, ctrlRepr_var, ctrlRepr_nil, ctrlRepr_cons, ctrlRepr_elim, ctrlRepr_let, ctrlRepr_loop, ctrlRepr_const, ctrlRepr_ret] at hd₃
  -- the stack is empty: the head of `K` moves before the tape and the branch to `final` is taken
  obtain ⟨c₄, hr₄, hs₄, hu₄, hK₄, hKp₄⟩ := exec_move (t := K) (dir := false) rfl (by decide) c₃ hd₃.state
  have hread : c₄.workTapes K (c₄.workTapePos K) = none := by
    rw [hK₄, hKp₄, hd₃.pos K]
    exact (hd₃.tape K).before _ (by simp)
  obtain ⟨c₅, hr₅, hs₅, hu₅, hall₅⟩ := exec_branch_taken (t := K) (s := none) (target := .final) rfl c₄
    hs₄ hread
  have hC₅ : CDesc c₅ (at_ .final 0) ⟨.one :: (S v ++ g), 1⟩ := by
    refine ⟨hs₅, ?_⟩
    have := hd₃.tape C
    simp only [Function.update_self] at this
    exact this.of_same ((hall₅ C).1.trans (hu₄.tapes (d := C) (by decide)))
      (((hall₅ C).2.trans (hu₄.pos (d := C) (by decide))).trans (by rw [hd₃.pos C]; rfl))
  have hR := hr₁.trans hr₂
  have hR := hR.trans hr₃
  have hR := hR.trans hr₄
  have hR := hR.trans hr₅
  have hR : Reach c _ c₅ [] := hR.cast_out (by simp)
  -- the final program reads the bits of `v`
  cases v with
  | nil =>
    refine ⟨fun h => by simp [Data.ofBool] at h, fun _ => ?_⟩
    obtain ⟨c₆, hr₆, hd₆⟩ := F_branch_not rfl (by decide) hC₅ (by simp)
    obtain ⟨c₇, hr₇, hs₇⟩ := F_halt rfl hd₆
    exact (HaltsIn.of_reach ((hR.trans hr₆).trans hr₇ |>.cast_out (by simp)) hs₇).mono (by simp)
  | cons a b =>
    obtain ⟨c₆, hr₆, hd₆⟩ := F_branch_taken rfl hC₅ (by simp [S_cons])
    obtain ⟨c₇, hr₇, hd₇⟩ := F_move_right rfl (by decide) hd₆
    cases a with
    | cons a₁ a₂ =>
      refine ⟨fun h => by simp [Data.ofBool] at h, fun _ => ?_⟩
      obtain ⟨c₈, hr₈, hd₈⟩ := F_branch_not rfl (by decide) hd₇ (by simp [S_cons])
      obtain ⟨c₉, hr₉, hs₉⟩ := F_halt rfl hd₈
      exact (HaltsIn.of_reach ((((hR.trans hr₆).trans hr₇).trans hr₈).trans hr₉ |>.cast_out (by simp))
        hs₉).mono (by simp [Data.size_cons] <;> omega)
    | nil =>
      obtain ⟨c₈, hr₈, hd₈⟩ := F_branch_taken rfl hd₇ (by simp [S_cons])
      obtain ⟨c₉, hr₉, hd₉⟩ := F_move_right rfl (by decide) hd₈
      cases b with
      | cons b₁ b₂ =>
        refine ⟨fun h => by simp [Data.ofBool] at h, fun _ => ?_⟩
        obtain ⟨c₁₀, hr₁₀, hd₁₀⟩ := F_branch_not rfl (by decide) hd₉ (by simp [S_cons])
        obtain ⟨c₁₁, hr₁₁, hs₁₁⟩ := F_halt rfl hd₁₀
        exact (HaltsIn.of_reach ((((((hR.trans hr₆).trans hr₇).trans hr₈).trans hr₉).trans hr₁₀).trans
          hr₁₁ |>.cast_out (by simp)) hs₁₁).mono (by simp [Data.size_cons] <;> omega)
      | nil =>
        refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
        obtain ⟨c₁₀, hr₁₀, hd₁₀⟩ := F_branch_taken rfl hd₉ (by simp [S_cons])
        obtain ⟨c₁₁, hr₁₁, hd₁₁⟩ := F_emit rfl (by decide) hd₁₀
        obtain ⟨c₁₂, hr₁₂, hs₁₂⟩ := F_halt rfl hd₁₁
        refine ⟨_, ?_, c₁₂, ((((((hR.trans hr₆).trans hr₇).trans hr₈).trans hr₉).trans
          hr₁₀).trans hr₁₁).trans hr₁₂ |>.cast_out (by simp), hs₁₂⟩
        simp [Data.size_cons] <;> omega

/-! ## The step -/

/-- The bound on the steps of `U` simulating one step of the machine from a representation with
a scratch tape of length `xl`. -/
def stepBound (m : Machine.Cfg) (xl : ℕ) : ℕ := caseBound m xl + sz m + 30

theorem PreTo.after_dispatch {c c₁ : Cfg input} {n₁ B₁ : ℕ} (hr₁ : Reach c n₁ c₁ []) (h1 : 1 ≤ n₁)
    (hn₁ : n₁ ≤ B₁) {B q m' r pC pK xl} (h : PreTo c₁ B q m' r pC pK xl) :
    PreTo1 c (B₁ + B) q m' r pC pK xl := by
  obtain ⟨n, hn, c', ds', hr, hd, hrep, hxl⟩ := h
  exact ⟨n₁ + n, by omega, by omega, c', ds', (hr₁.trans hr).cast_out (by simp), hd, hrep, hxl⟩

/-- **One step of the machine**, when the budget covers its cost: from the dispatcher
representing `m`, `U` reaches the dispatcher representing `step m` with the cost charged. -/
theorem step_run {c : Cfg input} {ds : WT → TapeSt} (hd : Desc c (at_ .dispatch 0) ds)
    {m : Machine.Cfg} {r : ℕ}
    (hr : RepOf ds m r (ctrlRepr m.ctrl).length (kontRepr m.kont).length)
    (hnf : ∀ v, m.ctrl = .ret v → m.kont ≠ []) (hcost : stepCost m ≤ r) :
    RunTo c (stepBound m (ds X).l.length) (Machine.step m) (r - stepCost m) ((ds X).l.length + sz m) := by
  obtain ⟨ctrl, env, k⟩ := m
  cases ctrl with
  | ev p =>
    obtain ⟨n₁, hn₁₀, hn₁, c₁, ds₁, hr₁, hd₁, hrep₁, hxl₁⟩ := dispatch_ev hd hr
    have hmono : caseBound ⟨.ev p, env, k⟩ (ds₁ X).l.length ≤ caseBound ⟨.ev p, env, k⟩ (ds X).l.length := by
      simp only [caseBound]; omega
    cases p with
    | var i =>
      simp only [stepCost] at hcost ⊢
      simp only [Machine.step]
      rw [show r = r - ((Env.get env i).size + 1) + ((Env.get env i).size + 1) by omega] at hrep₁
      refine (PreTo.after_dispatch hr₁ hn₁₀ hn₁ (case_evVar hd₁ hrep₁)).mono ?_ ?_
      · simp only [stepBound, sz]; omega
      · simp only [sz]; omega
    | nil =>
      simp only [stepCost] at hcost ⊢
      simp only [Machine.step]
      rw [show r = r - 1 + 1 by omega] at hrep₁
      refine (PreTo.after_dispatch hr₁ hn₁₀ hn₁ (case_evNil hd₁ hrep₁)).mono ?_ ?_
      · simp only [stepBound, sz]; omega
      · simp only [sz]; omega
    | const d =>
      simp only [stepCost] at hcost ⊢
      simp only [Machine.step]
      rw [show r = r - d.size + d.size by omega] at hrep₁
      refine (PreTo.after_dispatch hr₁ hn₁₀ hn₁ (case_evConst hd₁ hrep₁)).mono ?_ ?_
      · simp only [stepBound, sz]; omega
      · simp only [sz]; omega
    | cons h t =>
      simp only [stepCost] at hcost ⊢
      simp only [Machine.step]
      rw [show r = r - 1 + 1 by omega] at hrep₁
      refine (PreTo.after_dispatch hr₁ hn₁₀ hn₁ ((case_evCons hd₁ hrep₁).charge_jump rfl (by decide) rfl)).mono ?_ ?_
      · simp only [stepBound, sz]; omega
      · simp only [sz]; omega
    | elim i n cc =>
      simp only [stepCost] at hcost ⊢
      simp only [Machine.step]
      rw [show r = r - 1 + 1 by omega] at hrep₁
      rcases hv : Env.get env i with _ | ⟨a, b⟩
      · refine (PreTo.after_dispatch hr₁ hn₁₀ hn₁ ((case_evElim_nil hd₁ hrep₁ hv).charge_jump rfl (by decide) rfl)).mono ?_ ?_
        · simp only [stepBound, sz]; omega
        · simp only [sz]; omega
      · refine (PreTo.after_dispatch hr₁ hn₁₀ hn₁ ((case_evElim_cons hd₁ hrep₁ hv).charge_jump rfl (by decide) rfl)).mono ?_ ?_
        · simp only [stepBound, sz]; omega
        · simp only [sz]; omega
    | let_ e b =>
      simp only [stepCost] at hcost ⊢
      simp only [Machine.step]
      rw [show r = r - 1 + 1 by omega] at hrep₁
      refine (PreTo.after_dispatch hr₁ hn₁₀ hn₁ ((case_evLet hd₁ hrep₁).charge_jump rfl (by decide) rfl)).mono ?_ ?_
      · simp only [stepBound, sz]; omega
      · simp only [sz]; omega
    | loop b =>
      simp only [stepCost] at hcost ⊢
      simp only [Machine.step]
      refine (PreTo.after_dispatch hr₁ hn₁₀ hn₁ (case_evLoop hd₁ hrep₁)).mono ?_ ?_
      · simp only [stepBound, sz]; omega
      · simp only [sz]; omega
  | ret v =>
    cases k with
    | nil => exact absurd rfl (hnf v rfl)
    | cons f k =>
      obtain ⟨n₁, hn₁₀, hn₁, c₁, ds₁, hr₁, hd₁, hrep₁, hxl₁⟩ := dispatch_ret hd hr
      have hmono : caseBound ⟨.ret v, env, f :: k⟩ (ds₁ X).l.length ≤
          caseBound ⟨.ret v, env, f :: k⟩ (ds X).l.length := by
        simp only [caseBound]; omega
      have hfb : (frameBody f).length ≤ (kontRepr (f :: k)).length := by
        rw [kontRepr_cons', List.length_append, List.length_append]; omega
      cases f with
      | cons1 t env' =>
        simp only [stepCost, Nat.sub_zero] at hcost ⊢
        simp only [Machine.step]
        refine (PreTo.after_dispatch hr₁ hn₁₀ hn₁ (case_retCons1 hd₁ hrep₁)).mono ?_ ?_
        · simp only [stepBound, sz, ctrlRepr_ret, List.length_cons, length_S] at hfb ⊢; omega
        · simp only [sz]; omega
      | cons2 a =>
        simp only [stepCost, Nat.sub_zero] at hcost ⊢
        simp only [Machine.step]
        refine (PreTo.after_dispatch hr₁ hn₁₀ hn₁ (case_retCons2 hd₁ hrep₁)).mono ?_ ?_
        · simp only [stepBound, sz, ctrlRepr_ret, List.length_cons, length_S] at hfb ⊢; omega
        · simp only [sz]; omega
      | let1 b env' =>
        simp only [stepCost, Nat.sub_zero] at hcost ⊢
        simp only [Machine.step]
        refine (PreTo.after_dispatch hr₁ hn₁₀ hn₁ (case_retLet1 hd₁ hrep₁)).mono ?_ ?_
        · simp only [stepBound, sz, ctrlRepr_ret, List.length_cons, length_S] at hfb ⊢; omega
        · simp only [sz]; omega
      | loop1 b env' =>
        simp only [stepCost] at hcost ⊢
        simp only [Machine.step]
        rw [show r = r - 1 + 1 by omega] at hrep₁
        rcases v with _ | ⟨_ | ⟨y, z⟩, v'⟩
        · refine (PreTo.after_dispatch hr₁ hn₁₀ hn₁ ((case_retLoopNil hd₁ hrep₁).charge_jump rfl (by decide) rfl)).mono ?_ ?_
          · simp only [stepBound, sz, ctrlRepr_ret, List.length_cons, length_S] at hfb ⊢; omega
          · simp only [sz]; omega
        · refine (PreTo.after_dispatch hr₁ hn₁₀ hn₁ ((case_retLoopStop hd₁ hrep₁).charge_jump rfl (by decide) rfl)).mono ?_ ?_
          · simp only [stepBound, sz, ctrlRepr_ret, List.length_cons, length_S] at hfb ⊢; omega
          · simp only [sz]; omega
        · refine (PreTo.after_dispatch hr₁ hn₁₀ hn₁ ((case_retLoopCont hd₁ hrep₁).charge_jump rfl (by decide) rfl)).mono ?_ ?_
          · simp only [stepBound, sz, ctrlRepr_ret, List.length_cons, length_S] at hfb ⊢; omega
          · simp only [sz]; omega

/-- **One step of the machine**, when the budget is short: `U` halts silently. -/
theorem step_fail {c : Cfg input} {ds : WT → TapeSt} (hd : Desc c (at_ .dispatch 0) ds)
    {m : Machine.Cfg} {r : ℕ}
    (hr : RepOf ds m r (ctrlRepr m.ctrl).length (kontRepr m.kont).length)
    (hnf : ∀ v, m.ctrl = .ret v → m.kont ≠ []) (hcost : r < stepCost m) :
    HaltsIn c (stepBound m (ds X).l.length) := by
  obtain ⟨ctrl, env, k⟩ := m
  cases ctrl with
  | ev p =>
    obtain ⟨n₁, hn₁₀, hn₁, c₁, ds₁, hr₁, hd₁, hrep₁, hxl₁⟩ := dispatch_ev hd hr
    have hmono : caseBound ⟨.ev p, env, k⟩ (ds₁ X).l.length ≤ caseBound ⟨.ev p, env, k⟩ (ds X).l.length := by
      simp only [caseBound]; omega
    cases p with
    | var i =>
      simp only [stepCost] at hcost
      refine (HaltsIn.after hr₁ (case_evVar_fail hd₁ hrep₁ hcost)).mono ?_
      simp only [stepBound, sz]; omega
    | nil =>
      simp only [stepCost] at hcost
      obtain rfl : r = 0 := by omega
      refine (HaltsIn.after hr₁ (case_evNil_fail hd₁ hrep₁)).mono ?_
      simp only [stepBound, sz]; omega
    | const d =>
      simp only [stepCost] at hcost
      refine (HaltsIn.after hr₁ (case_evConst_fail hd₁ hrep₁ hcost)).mono ?_
      simp only [stepBound, sz]; omega
    | cons h t =>
      simp only [stepCost] at hcost
      obtain rfl : r = 0 := by omega
      refine (HaltsIn.after hr₁ ((case_evCons hd₁ hrep₁).charge_fail rfl)).mono ?_
      simp only [stepBound, sz]; omega
    | elim i n cc =>
      simp only [stepCost] at hcost
      obtain rfl : r = 0 := by omega
      rcases hv : Env.get env i with _ | ⟨a, b⟩
      · refine (HaltsIn.after hr₁ ((case_evElim_nil hd₁ hrep₁ hv).charge_fail rfl)).mono ?_
        simp only [stepBound, sz]; omega
      · refine (HaltsIn.after hr₁ ((case_evElim_cons hd₁ hrep₁ hv).charge_fail rfl)).mono ?_
        simp only [stepBound, sz]; omega
    | let_ e b =>
      simp only [stepCost] at hcost
      obtain rfl : r = 0 := by omega
      refine (HaltsIn.after hr₁ ((case_evLet hd₁ hrep₁).charge_fail rfl)).mono ?_
      simp only [stepBound, sz]; omega
    | loop b => simp [stepCost] at hcost
  | ret v =>
    cases k with
    | nil => exact absurd rfl (hnf v rfl)
    | cons f k =>
      obtain ⟨n₁, hn₁₀, hn₁, c₁, ds₁, hr₁, hd₁, hrep₁, hxl₁⟩ := dispatch_ret hd hr
      have hmono : caseBound ⟨.ret v, env, f :: k⟩ (ds₁ X).l.length ≤
          caseBound ⟨.ret v, env, f :: k⟩ (ds X).l.length := by
        simp only [caseBound]; omega
      have hfb : (frameBody f).length ≤ (kontRepr (f :: k)).length := by
        rw [kontRepr_cons', List.length_append, List.length_append]; omega
      cases f with
      | cons1 t env' => simp [stepCost] at hcost
      | cons2 a => simp [stepCost] at hcost
      | let1 b env' => simp [stepCost] at hcost
      | loop1 b env' =>
        simp only [stepCost] at hcost
        obtain rfl : r = 0 := by omega
        rcases v with _ | ⟨_ | ⟨y, z⟩, v'⟩
        · refine (HaltsIn.after hr₁ ((case_retLoopNil hd₁ hrep₁).charge_fail rfl)).mono ?_
          simp only [stepBound, sz, ctrlRepr_ret, List.length_cons, length_S] at hfb ⊢; omega
        · refine (HaltsIn.after hr₁ ((case_retLoopStop hd₁ hrep₁).charge_fail rfl)).mono ?_
          simp only [stepBound, sz, ctrlRepr_ret, List.length_cons, length_S] at hfb ⊢; omega
        · refine (HaltsIn.after hr₁ ((case_retLoopCont hd₁ hrep₁).charge_fail rfl)).mono ?_
          simp only [stepBound, sz, ctrlRepr_ret, List.length_cons, length_S] at hfb ⊢; omega

end MIPRE.TM.Interp

end



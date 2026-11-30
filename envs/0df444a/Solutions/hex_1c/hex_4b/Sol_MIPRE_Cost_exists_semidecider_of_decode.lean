-- Prove2me | solution 1 for MIPRE.Cost.exists_semidecider_of_decode
-- status  : ACCEPTED   (prove)
-- author  : @thomasvidick
-- created : 2026-10-15T20:42:03.683575+00:00
-- url     : https://prove2.me/submissions/1c26031c-6ac6-47f4-a5ec-8ec52ad59d61

/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/
/- Generated for Prove2Me from vidick/MIPRE-formalization@70cbf1c, MIPRE/Foundations/Halting/Semidecide.lean (solution of MIPRE.Cost.exists_semidecider_of_decode);
   produced mechanically by prove2me/tools/gen.py, never edited by hand. -/

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Computability.Partrec
import Mathlib.Computability.PartrecBasis
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.RE
import Mathlib.Computability.TuringMachine.Config
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Size
import Mathlib.Logic.Denumerable
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_07.hex_8f.Def_MIPRE_Foundations_Cost_Basic
import Definitions.hex_30.hex_5e.Def_MIPRE_Foundations_Cost_Basic_B
import Definitions.hex_3c.hex_5c.Def_MIPRE_Foundations_Cost_Encoding
import Definitions.hex_90.hex_3c.Def_MIPRE_Foundations_Cost_Encoding_B
import Definitions.hex_f2.hex_7d.Def_MIPRE_Foundations_Cost_PolyTime
import Definitions.hex_cf.hex_16.Def_MIPRE_Foundations_Cost_Closure
import Definitions.hex_de.hex_62.Def_MIPRE_Foundations_Cost_Toolkit
import Definitions.hex_e2.hex_30.Def_MIPRE_Foundations_Cost_Toolkit_B
import Definitions.hex_4c.hex_18.Def_MIPRE_Foundations_Cost_Machine
import Definitions.hex_6c.hex_63.Def_MIPRE_Foundations_Cost_Machine_B
import Definitions.hex_c8.hex_6e.Def_MIPRE_Foundations_Cost_Loops
import Definitions.hex_f4.hex_e2.Def_MIPRE_Foundations_Cost_Loops_B
import Definitions.hex_b8.hex_3f.Def_MIPRE_Foundations_Cost_Codable
import Definitions.hex_c0.hex_90.Def_MIPRE_Foundations_Cost_Codable_B
import Definitions.hex_92.hex_62.Def_MIPRE_Foundations_Cost_MachineData
import Definitions.hex_54.hex_96.Def_MIPRE_Foundations_Cost_MachineData_B
import Definitions.hex_e3.hex_d4.Def_MIPRE_Foundations_Cost_Interpreter
import Definitions.hex_19.hex_05.Def_MIPRE_Foundations_Cost_Interpreter_B
import Definitions.hex_6d.hex_a3.Def_MIPRE_Foundations_Cost_Unary
import Definitions.hex_34.hex_54.Def_MIPRE_Foundations_Cost_MachineBound
import Definitions.hex_2a.hex_fd.Def_MIPRE_Foundations_Cost_MachineBound_B
import Definitions.hex_b6.hex_7e.Def_MIPRE_Foundations_Cost_Universal
import Definitions.hex_65.hex_89.Def_MIPRE_Foundations_Cost_Universal_B
import Definitions.hex_a9.hex_d0.Def_MIPRE_Foundations_Cost_Kleene
import Definitions.hex_03.hex_d1.Def_MIPRE_Foundations_Cost_Kleene_B
import Definitions.hex_12.hex_52.Def_MIPRE_Foundations_Cost_FromPartrec
import Definitions.hex_4a.hex_af.Def_MIPRE_Foundations_Cost_FromPartrec_B
import Definitions.hex_e9.hex_c9.Def_MIPRE_Foundations_Cost_Partrec
import Definitions.hex_46.hex_3e.Def_MIPRE_Foundations_Cost_Partrec_B
import Definitions.hex_f6.hex_12.Def_MIPRE_Foundations_Cost_Semidecide
import Definitions.hex_ed.hex_3c.Def_MIPRE_Foundations_Halting_Descriptions
import Definitions.hex_87.hex_02.Def_MIPRE_Foundations_Cost_Numeric
import Definitions.hex_c1.hex_87.Def_MIPRE_Foundations_Cost_Numeric_B
import Definitions.hex_7c.hex_54.Def_MIPRE_Foundations_Halting_Lists
import Definitions.hex_80.hex_33.Def_MIPRE_Foundations_Halting_Serial
import Theorems.hex_49.hex_db.Thm_MIPRE_Cost_Eval_deterministic
import Theorems.hex_09.hex_18.Thm_MIPRE_Cost_Eval_of_append_of_wellScoped

/-! The uploaded declaration as `solution` (a root name declared inside the source's
namespace, so that names resolve as they do in the source). -/
namespace MIPRE.Cost
theorem _root_.solution {α : Type*} [SizedEncoding α] [Primcodable α] [Inhabited α]
    (hdec : Primrec fun d : Data => (decode d : Option α))
    {p : α → Prop} (hp : REPred p) :
    ∃ S : Prog, S.WellScoped 1 ∧ ∀ a : α, Halts S (encode a) ↔ p a := by
  -- the predicate on bit strings: parse the string, decode it, fall back on `default`
  have hg : Computable fun y : BitStr => ((decode (Data.parse y) : Option α)).getD default :=
    (Primrec.option_getD.comp (hdec.comp Data.primrec_parse) (Primrec.const default)).to_comp
  have hre : REPred fun y : BitStr => p (((decode (Data.parse y) : Option α)).getD default) :=
    Partrec.comp hp hg
  obtain ⟨S', hws, hS'⟩ := exists_semidecider hre
  refine ⟨.let_ Prog.serProg S', ⟨Prog.serProg_wellScoped, hws.mono (by omega) _⟩, fun a => ?_⟩
  obtain ⟨s, -, hpre⟩ := Prog.serProg_runs (encode a)
  have hq : ((decode (Data.parse ((encode a : Data).toBitsPost)) : Option α)).getD default = a := by
    rw [Data.parse_toBitsPost, SizedEncoding.decode_encode]
    rfl
  have key : Halts (.let_ Prog.serProg S') (encode a) ↔
      Halts S' (encode ((encode a : Data).toBitsPost)) := by
    constructor
    · rintro ⟨r, t, h⟩
      cases h with
      | let_ h₁ h₂ =>
        obtain ⟨rfl, -⟩ := h₁.deterministic hpre
        exact ⟨r, _, Eval.of_append_of_wellScoped (env := [_]) (extra := [_]) h₂ hws⟩
    · rintro ⟨r, t, h⟩
      exact ⟨r, _, Eval.let_ hpre (Eval.append_of_wellScoped h hws _)⟩
  rw [key, hS', hq]
end MIPRE.Cost

-- Prove2me | Definitions.hex_73.hex_f7.Def_MIPRE_Foundations_Introspection_DynamicParser
-- name    : MIPRE_Foundations_Introspection_DynamicParser
-- status  : Definition
-- author  : @thomasvidick
-- created : 2026-10-17T02:08:19.985702+00:00
-- url     : https://prove2.me/theorems/73f74936-616d-437b-9a88-6ba69251913c
-- title:
--   Definitions of DynamicParser: Uniform introspection tuple parsing with binary bounds One fixed program reads its register length and original-answer…
-- statement:
--   The definitions of the module `MIPRE.Foundations.Introspection.DynamicParser` of the MIP\* = RE formalization (commit `70cbf1c` of vidick/MIPRE-formalization). Uniform introspection tuple parsing with binary bounds. One fixed program reads its register length and original-answer cutoff in binary. All format and cutoff specifications are exactly those of the fixed parser, but no parameter value is embedded as a unary program constant.
--
--   **Definitions** (5): `MIPRE.Introspection.DynamicParser.fieldOffset`; `MIPRE.Introspection.DynamicParser.pairCheck` (Introspect/Sample validation, uniformly in the binary bounds `Q` and `R`.); `MIPRE.Introspection.DynamicParser.pairParts` (Candidate pair fields, using the runtime binary register dimension.); `MIPRE.Introspection.DynamicParser.tripleCheck` (Read or Hide validation, with all numeric parameters supplied in binary.); `MIPRE.Introspection.DynamicParser.tripleParts`.
--
--   **Embedded lemmas** (4): the small results the bodies of these definitions need (proof fields, `simp` rules, decidability and finiteness instances), proved inside the bundle so that it imports no unproved statement: `fieldOffset_apply`, `pairParts_apply`, `tripleParts_apply`, `decide_and_if`.
--
--   **Formalization Note** The bundle is the module `MIPRE.Foundations.Introspection.DynamicParser` (`MIPRE/Foundations/Introspection/DynamicParser.lean`) with every declaration not listed removed, imports rewritten to the bundles of the module's import closure; the declarations keep their names, statements and bodies; the source module is split over 42 imported bundle(s).
-- source:
--   https://github.com/vidick/MIPRE-formalization/blob/70cbf1c52e3d5e1dff1162fdf952c9a9f4bd99ed/MIPRE/Foundations/Introspection/DynamicParser.lean

/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/- Generated for Prove2Me from vidick/MIPRE-formalization@70cbf1c, MIPRE/Foundations/Introspection/DynamicParser.lean (definition bundle: declarations the uploaded statements rest on);
   produced mechanically by prove2me/tools/gen.py, never edited by hand. -/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Size
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Pi
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_28.hex_94.Def_MIPRE_Foundations_Games
import Definitions.hex_32.hex_a9.Def_MIPRE_Foundations_CL_Register
import Definitions.hex_c8.hex_b3.Def_MIPRE_Foundations_CL_Basic
import Definitions.hex_30.hex_5e.Def_MIPRE_Foundations_Cost_Basic_B
import Definitions.hex_90.hex_3c.Def_MIPRE_Foundations_Cost_Encoding_B
import Definitions.hex_30.hex_8e.Def_MIPRE_Foundations_SAT_Circuit
import Definitions.hex_f2.hex_7d.Def_MIPRE_Foundations_Cost_PolyTime
import Definitions.hex_1e.hex_5a.Def_MIPRE_Foundations_CL_Closure_B
import Definitions.hex_58.hex_e3.Def_MIPRE_Foundations_CL_Sampler
import Definitions.hex_cf.hex_16.Def_MIPRE_Foundations_Cost_Closure
import Definitions.hex_f4.hex_e2.Def_MIPRE_Foundations_Cost_Loops_B
import Definitions.hex_a4.hex_df.Def_MIPRE_Foundations_Cost_Fold
import Definitions.hex_6d.hex_a3.Def_MIPRE_Foundations_Cost_Unary
import Definitions.hex_c1.hex_87.Def_MIPRE_Foundations_Cost_Numeric_B
import Definitions.hex_17.hex_e9.Def_MIPRE_Foundations_GameTransport
import Definitions.hex_96.hex_6d.Def_MIPRE_Foundations_GameAdapt
import Definitions.hex_c5.hex_1a.Def_MIPRE_Foundations_CL_Embedding
import Definitions.hex_90.hex_fb.Def_MIPRE_Foundations_CL_Graph
import Definitions.hex_a2.hex_07.Def_MIPRE_Foundations_CL_Detyping
import Definitions.hex_a5.hex_6d.Def_MIPRE_Foundations_CL_DetypingLaw
import Definitions.hex_18.hex_17.Def_MIPRE_Foundations_SampledGame
import Definitions.hex_05.hex_e0.Def_MIPRE_Foundations_CL_DetypingGame
import Definitions.hex_c1.hex_5a.Def_MIPRE_Foundations_Cost_Binary
import Definitions.hex_90.hex_72.Def_MIPRE_Foundations_SAT_Formula
import Definitions.hex_f5.hex_ea.Def_MIPRE_Foundations_SAT_FmlLib
import Definitions.hex_bd.hex_d3.Def_MIPRE_Foundations_SAT_Flatten
import Definitions.hex_a4.hex_e6.Def_MIPRE_Foundations_Cost_Reader
import Definitions.hex_9f.hex_d1.Def_MIPRE_Foundations_SAT_FmlProg
import Definitions.hex_19.hex_30.Def_MIPRE_Foundations_SAT_ArrayProg
import Definitions.hex_80.hex_ef.Def_MIPRE_Foundations_Cost_BinaryArithmetic
import Definitions.hex_ff.hex_b2.Def_MIPRE_Foundations_Cost_BinaryCompare
import Definitions.hex_7d.hex_88.Def_MIPRE_Foundations_Cost_TreeBits
import Definitions.hex_83.hex_82.Def_MIPRE_Foundations_CL_DetypingProgFinite
import Definitions.hex_aa.hex_18.Def_MIPRE_Foundations_CL_DetypingProgParse
import Definitions.hex_47.hex_48.Def_MIPRE_Foundations_CL_DetypingQueries
import Definitions.hex_66.hex_b7.Def_MIPRE_Foundations_CL_DetypingProgBits
import Definitions.hex_7d.hex_85.Def_MIPRE_Foundations_CL_DetypingProgCall
import Definitions.hex_23.hex_73.Def_MIPRE_Foundations_CL_DetypingProgRoute
import Definitions.hex_6a.hex_53.Def_MIPRE_Foundations_CL_DetypingDeciderRoute
import Definitions.hex_28.hex_a4.Def_MIPRE_Foundations_Introspection_ParserBits
import Definitions.hex_dd.hex_7b.Def_MIPRE_Foundations_Introspection_ParserAnswers
import Definitions.hex_30.hex_bf.Def_MIPRE_Foundations_Introspection_DynamicParserSlice
import Theorems.hex_d7.hex_a8.Thm_MIPRE_Cost_encode_injective

/-! # Uniform introspection tuple parsing with binary bounds

One fixed program reads its register length and original-answer cutoff in
binary. All format and cutoff specifications are exactly those of the fixed
parser, but no parameter value is embedded as a unary program constant.
-/

noncomputable section

namespace MIPRE.Introspection.DynamicParser

open Cost Cost.PolyTimeFun CL.Detyping.Program
open CL.Detyping.DeciderProgram (lengthNat lengthNat_apply)

def fieldOffset : PolyTimeFun ℕ ℕ := inc.comp (inc.comp (ap₂ natBit (const false) (PolyTimeFun.id ℕ)))

@[simp] theorem fieldOffset_apply (Q : ℕ) : fieldOffset Q = 2 * Q + 2 := by
  simp [fieldOffset, Nat.bit_val]

/-- Candidate pair fields, using the runtime binary register dimension. -/
def pairParts : PolyTimeFun (BitStr × ℕ) (BitStr × BitStr) :=
  let off := fieldOffset.comp snd
  (AnswerParser.payloadProg.comp (ap₂ takeBits fst off)).pair
    (AnswerParser.payloadProg.comp (ap₂ dropBits fst off))

@[simp] theorem pairParts_apply (bs : BitStr) (Q : ℕ) :
    pairParts (bs, Q) = AnswerParser.pairParts Q bs := by
  simp [pairParts, AnswerParser.pairParts]

def tripleParts : PolyTimeFun (BitStr × ℕ) (BitStr × BitStr × BitStr) :=
  (fst.comp pairParts).pair (pairParts.comp
    ((ap₂ dropBits fst (fieldOffset.comp snd)).pair snd))

@[simp] theorem tripleParts_apply (bs : BitStr) (Q : ℕ) :
    tripleParts (bs, Q) = AnswerParser.tripleParts Q bs := by
  simp [tripleParts, AnswerParser.tripleParts, AnswerParser.pairParts]

theorem decide_and_if (p q : Prop) [Decidable p] [Decidable q] :
    (if p then decide q else false) = decide (p ∧ q) := by
  by_cases h : p <;> simp [h]

/-- Introspect/Sample validation, uniformly in the binary bounds `Q` and `R`. -/
def pairCheck : PolyTimeFun (BitStr × ℕ × ℕ) Bool :=
  let q : PolyTimeFun (BitStr × ℕ × ℕ) ℕ := fst.comp snd
  let r := snd.comp snd
  let parts := pairParts.comp (fst.pair q)
  ite (ap₂ treeEq (encoded.comp fst) (encoded.comp (AnswerParser.pairBitsProg.comp parts)))
    (ite (ap₂ SAT.ArrayProg.eqNat (lengthNat.comp (fst.comp parts)) q)
      (ap₂ leNat (lengthNat.comp (snd.comp parts)) r) (const false)) (const false)

/-- Read or Hide validation, with all numeric parameters supplied in binary. -/
def tripleCheck (exactLast : Bool) : PolyTimeFun (BitStr × ℕ × ℕ) Bool :=
  let q : PolyTimeFun (BitStr × ℕ × ℕ) ℕ := fst.comp snd
  let r := snd.comp snd
  let parts := tripleParts.comp (fst.pair q)
  let finalLength := lengthNat.comp (snd.comp (snd.comp parts))
  let lastCheck := if exactLast then ap₂ SAT.ArrayProg.eqNat finalLength r else ap₂ leNat finalLength r
  ite (ap₂ treeEq (encoded.comp fst) (encoded.comp (AnswerParser.tripleBitsProg.comp parts)))
    (ite (ap₂ SAT.ArrayProg.eqNat (lengthNat.comp (fst.comp parts)) q)
      (ite (ap₂ SAT.ArrayProg.eqNat (lengthNat.comp (fst.comp (snd.comp parts))) q)
        lastCheck (const false)) (const false)) (const false)

end MIPRE.Introspection.DynamicParser

end



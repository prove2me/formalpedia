-- Prove2me | Definitions.hex_ee.hex_65.Def_MIPRE_Foundations_Introspection_ParserGuard
-- name    : MIPRE_Foundations_Introspection_ParserGuard
-- status  : Definition
-- author  : @thomasvidick
-- created : 2026-10-17T02:27:38.544794+00:00
-- url     : https://prove2.me/theorems/ee65039a-69f4-4a51-a499-753be830a0b7
-- title:
--   Definitions of ParserGuard: Reject malformed introspection answers before a source call The input is `encode (n, answerA, answerB)`
-- statement:
--   The definitions of the module `MIPRE.Foundations.Introspection.ParserGuard` of the MIP\* = RE formalization (commit `70cbf1c` of vidick/MIPRE-formalization). Reject malformed introspection answers before a source call. The input is `encode (n, answerA, answerB)`. On two valid Introspect answers the source receives `encode (n, yA, yB, aA, aB)`. The supplied index is retained, so this wrapper can precede the exponential-index clock adapter. This module does not implement the register projection from `Q` coordinates to a source question space, or the other auxiliary edge tests.
--
--   **Definitions** (5): `MIPRE.Introspection.AnswerParser.callArgument`; `MIPRE.Introspection.AnswerParser.callArgumentProg`; `MIPRE.Introspection.AnswerParser.guardIndex`; `MIPRE.Introspection.AnswerParser.guardLeft`; `MIPRE.Introspection.AnswerParser.guardRight`.
--
--   **Embedded lemmas** (2): the small results the bodies of these definitions need (proof fields, `simp` rules, decidability and finiteness instances), proved inside the bundle so that it imports no unproved statement: `callArgumentProg_apply`, `guardIndex_cons`.
--
--   **Formalization Note** The bundle is the module `MIPRE.Foundations.Introspection.ParserGuard` (`MIPRE/Foundations/Introspection/ParserGuard.lean`) with every declaration not listed removed, imports rewritten to the bundles of the module's import closure; the declarations keep their names, statements and bodies; the source module is split over 47 imported bundle(s).
-- source:
--   https://github.com/vidick/MIPRE-formalization/blob/70cbf1c52e3d5e1dff1162fdf952c9a9f4bd99ed/MIPRE/Foundations/Introspection/ParserGuard.lean

/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/- Generated for Prove2Me from vidick/MIPRE-formalization@70cbf1c, MIPRE/Foundations/Introspection/ParserGuard.lean (definition bundle: declarations the uploaded statements rest on);
   produced mechanically by prove2me/tools/gen.py, never edited by hand. -/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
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
import Definitions.hex_1f.hex_25.Def_MIPRE_Foundations_Verifier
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
import Definitions.hex_a2.hex_39.Def_MIPRE_Foundations_CL_TypedSampler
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
import Definitions.hex_0f.hex_bc.Def_MIPRE_Foundations_Cost_Growth
import Definitions.hex_26.hex_5a.Def_MIPRE_Foundations_CL_DetypingProgQueries
import Definitions.hex_37.hex_30.Def_MIPRE_Foundations_CL_DetypingProgSampler
import Definitions.hex_fb.hex_40.Def_MIPRE_Foundations_CL_DetypingProgCost
import Definitions.hex_6a.hex_53.Def_MIPRE_Foundations_CL_DetypingDeciderRoute
import Definitions.hex_28.hex_a4.Def_MIPRE_Foundations_Introspection_ParserBits
import Definitions.hex_dd.hex_7b.Def_MIPRE_Foundations_Introspection_ParserAnswers
import Theorems.hex_51.hex_a5.Thm_MIPRE_CL_Detyping_Program_readNat_encode

/-! # Reject malformed introspection answers before a source call

The input is `encode (n, answerA, answerB)`. On two valid Introspect answers
the source receives `encode (n, yA, yB, aA, aB)`. The supplied index is retained,
so this wrapper can precede the exponential-index clock adapter. This module
does not implement the register projection from `Q` coordinates to a source
question space, or the other auxiliary edge tests.
-/

noncomputable section

namespace MIPRE.Introspection.AnswerParser

open Cost Cost.PolyTimeFun CL.Detyping.Program

def guardIndex : PolyTimeFun Data ℕ := readNat.comp treeHead
def guardLeft : PolyTimeFun Data BitStr := readBits.comp (treeHead.comp treeTail)
def guardRight : PolyTimeFun Data BitStr := readBits.comp (treeTail.comp treeTail)

def callArgument (Q : ℕ) (x : Data) : Data :=
  let a := pairParts Q (guardLeft x)
  let b := pairParts Q (guardRight x)
  encode (guardIndex x, a.1, b.1, a.2, b.2)

def callArgumentProg (Q : ℕ) : PolyTimeFun Data Data :=
  let a := (pairPartsProg Q).comp guardLeft
  let b := (pairPartsProg Q).comp guardRight
  encoded.comp (guardIndex.pair ((fst.comp a).pair
    ((fst.comp b).pair ((snd.comp a).pair (snd.comp b)))))

@[simp] theorem callArgumentProg_apply (Q : ℕ) (x : Data) :
    callArgumentProg Q x = callArgument Q x := by
  simp [callArgumentProg, callArgument]

@[simp] theorem guardIndex_cons (n : ℕ) (d : Data) :
    guardIndex (.cons (encode n) d) = n := by simp [guardIndex, readNat_encode]

end MIPRE.Introspection.AnswerParser

end



-- Prove2me | Definitions.hex_c1.hex_59.Def_MIPRE_Foundations_Introspection_SamplerProgram
-- name    : MIPRE_Foundations_Introspection_SamplerProgram
-- status  : Definition
-- author  : @thomasvidick
-- created : 2026-10-17T02:28:36.586177+00:00
-- url     : https://prove2.me/theorems/c159bfdb-921a-45f5-8a27-55e6209f65a4
-- title:
--   Definitions of SamplerProgram: The executable typed introspection sampler router Dimension queries and Pauli queries call the supplied sampler once
-- statement:
--   The definitions of the module `MIPRE.Foundations.Introspection.SamplerProgram` of the MIP\* = RE formalization (commit `70cbf1c` of vidick/MIPRE-formalization). The executable typed introspection sampler router. Dimension queries and Pauli queries call the supplied sampler once. Auxiliary queries write the zero vector or the appropriate factor indicator, using the length of the supplied vector. This total router needs no decoding of the ambient dimension and does not depend on the number of hiding types.
--
--   **Definitions** (6): `MIPRE.Introspection.SamplerProgram.aux`; `MIPRE.Introspection.SamplerProgram.auxResult`; `MIPRE.Introspection.SamplerProgram.post`; `MIPRE.Introspection.SamplerProgram.prog`; `MIPRE.Introspection.SamplerProgram.route`; `MIPRE.Introspection.SamplerProgram.routeResult`.
--
--   **Formalization Note** The bundle is the module `MIPRE.Foundations.Introspection.SamplerProgram` (`MIPRE/Foundations/Introspection/SamplerProgram.lean`) with every declaration not listed removed, imports rewritten to the bundles of the module's import closure; the declarations keep their names, statements and bodies; the source module is split over 46 imported bundle(s).
-- source:
--   https://github.com/vidick/MIPRE-formalization/blob/70cbf1c52e3d5e1dff1162fdf952c9a9f4bd99ed/MIPRE/Foundations/Introspection/SamplerProgram.lean

/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/- Generated for Prove2Me from vidick/MIPRE-formalization@70cbf1c, MIPRE/Foundations/Introspection/SamplerProgram.lean (definition bundle: declarations the uploaded statements rest on);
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
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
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
import Mathlib.Tactic.DeriveFintype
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
import Definitions.hex_9a.hex_ac.Def_MIPRE_Foundations_Introspection_Types
import Definitions.hex_24.hex_34.Def_MIPRE_Foundations_Introspection_TypeGraph
import Definitions.hex_1b.hex_eb.Def_MIPRE_Foundations_Introspection_TypedPresentation
import Theorems.hex_a4.hex_e7.Thm_MIPRE_CL_Detyping_Program_parse_query
import Theorems.hex_3a.hex_7b.Thm_MIPRE_Cost_Prog_routeOneCall_closed
import Theorems.hex_47.hex_e5.Thm_MIPRE_Cost_Prog_routeOneCall_direct
import Theorems.hex_08.hex_ef.Thm_MIPRE_Cost_Prog_routeOneCall_halts
import Theorems.hex_35.hex_d8.Thm_MIPRE_Cost_Prog_routeOneCall_indirect

/-! # The executable typed introspection sampler router

Dimension queries and Pauli queries call the supplied sampler once. Auxiliary
queries write the zero vector or the appropriate factor indicator, using the
length of the supplied vector. This total router needs no decoding of the
ambient dimension and does not depend on the number of hiding types.
-/

noncomputable section

namespace MIPRE.Introspection.SamplerProgram

open Cost Cost.PolyTimeFun CL CL.Detyping.Program

def auxResult (p : Parsed) : BitStr :=
  if p.2.1 = 2 then pad false p.2.2.2.2.2
  else if p.2.1 = 3 then pad (decide (p.2.2.2.1 = 1)) p.2.2.2.2.1
  else pad false p.2.2.2.2.1

def aux : PolyTimeFun Parsed BitStr :=
  ite (ap₂ SAT.ArrayProg.eqNat pKind (const 2)) ((map (const false)).comp pY)
    (ite (ap₂ SAT.ArrayProg.eqNat pKind (const 3))
      (ite (ap₂ SAT.ArrayProg.eqNat pLevel (const 1))
        ((map (const true)).comp pU) ((map (const false)).comp pU))
      ((map (const false)).comp pU))

def routeResult (x : Data) : Bool × Data :=
  let n := treeHead x
  let q := treeTail x
  if rawTruth q then
    if rawTruth (treeHead (treeHead q)) then
      directResult (auxResult (parse (.cons n (treeTail q))))
    else callResult (.cons n (.cons (treeTail (treeHead q)) (treeTail q))) .nil
  else callResult (.cons n .nil) .nil

def route : PolyTimeFun Data (Bool × Data) :=
  let n := treeHead
  let q := treeTail
  let typ := treeHead.comp q
  let body := treeTail.comp q
  let call := fun a : PolyTimeFun Data Data =>
    (const true).pair (ap₂ treePair a (const Data.nil))
  ite (rawTruthProg.comp q)
    (ite (rawTruthProg.comp (treeHead.comp typ))
      ((const false).pair (encoded.comp (aux.comp (parse.comp (ap₂ treePair n body)))))
      (call (ap₂ treePair n (ap₂ treePair (treeTail.comp typ) body))))
    (call (ap₂ treePair n (const Data.nil)))

def post : PolyTimeFun (Data × Data) Data := snd

def prog {P : Type*} [SizedEncoding P] (S : TypedSampler 3 P) : Prog :=
  Prog.routeOneCall route S.prog post

end MIPRE.Introspection.SamplerProgram



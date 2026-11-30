-- Prove2me | Definitions.hex_eb.hex_2c.Def_MIPRE_Background_AnswerReduction_AnswerFormat
-- name    : MIPRE_Background_AnswerReduction_AnswerFormat
-- status  : Definition
-- author  : @thomasvidick
-- created : 2026-10-17T00:59:55.819031+00:00
-- url     : https://prove2.me/theorems/eb2c28ef-4724-43d1-9ad2-d573452921be
-- title:
--   Definitions of AnswerFormat: The answers of the answer-reduced verifier, as bit strings Part of piece AR-3c of `planning/answer-reduction.md`: Table…
-- statement:
--   The definitions of the module `MIPRE.Background.AnswerReduction.AnswerFormat` of the MIP\* = RE formalization (commit `70cbf1c` of vidick/MIPRE-formalization). The answers of the answer-reduced verifier, as bit strings. Part of piece AR-3c of `planning/answer-reduction.md`: Table `tpcp` of `ld_compiler.tex`, the answer formats of the eighteen PCP types, as bit strings. An answer is a tuple of field elements of a length the type prescribes (`cnt`): one value, or the `d + 1` or `md + 1` coefficients of one polynomial, for the first five copies; `m' + 6` values, or `m' + 6` polynomials' coefficients, for the sixth. It is written as the list of the elements' `k`-bit representations, serialized as the postorder bits of its encoding (`enc`), the format…
--
--   **Definitions** (5): `MIPRE.AnswerReduction.cnt` (The number of field elements in an answer of the PCP type `t` (Table `tpcp`).); `MIPRE.AnswerReduction.elems` (The field elements of an answer, in order: the values, or the coefficients of each polynomial in turn.); `MIPRE.AnswerReduction.enc` (**The honest encoding** of an answer: its elements' `k`-bit blocks, serialized.); `MIPRE.AnswerReduction.ofElems` (An answer of the type `t` from a list of field elements.); `MIPRE.AnswerReduction.parse` (**The bounded parse** of an answer of the type `t`: a serialized list of `cnt t` blocks of `k` bits.).
--
--   **Formalization Note** The bundle is the module `MIPRE.Background.AnswerReduction.AnswerFormat` (`MIPRE/Background/AnswerReduction/AnswerFormat.lean`) with every declaration not listed removed, imports rewritten to the bundles of the module's import closure; the declarations keep their names, statements and bodies; the source module is split over 58 imported bundle(s).
-- source:
--   https://github.com/vidick/MIPRE-formalization/blob/70cbf1c52e3d5e1dff1162fdf952c9a9f4bd99ed/MIPRE/Background/AnswerReduction/AnswerFormat.lean; blueprint def:ar-typed-game

/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/
/- Generated for Prove2Me from vidick/MIPRE-formalization@70cbf1c, MIPRE/Background/AnswerReduction/AnswerFormat.lean (definition bundle: declarations the uploaded statements rest on);
   produced mechanically by prove2me/tools/gen.py, never edited by hand. -/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Computability.Primrec.List
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Size
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Pi
import Mathlib.Logic.Denumerable
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Definitions.hex_28.hex_94.Def_MIPRE_Foundations_Games
import Definitions.hex_d4.hex_db.Def_MIPRE_Foundations_Distances
import Definitions.hex_d9.hex_5d.Def_MIPRE_Background_LIDT_Game
import Definitions.hex_32.hex_a9.Def_MIPRE_Foundations_CL_Register
import Definitions.hex_92.hex_c1.Def_MIPRE_Foundations_CL_Canonical
import Definitions.hex_a4.hex_49.Def_MIPRE_Background_LIDT_CLGame
import Definitions.hex_c8.hex_b3.Def_MIPRE_Foundations_CL_Basic
import Definitions.hex_3c.hex_dd.Def_MIPRE_Background_LIDT_Presentation
import Definitions.hex_30.hex_5e.Def_MIPRE_Foundations_Cost_Basic_B
import Definitions.hex_90.hex_3c.Def_MIPRE_Foundations_Cost_Encoding_B
import Definitions.hex_30.hex_8e.Def_MIPRE_Foundations_SAT_Circuit
import Definitions.hex_fb.hex_7b.Def_MIPRE_Foundations_SAT_Cnf
import Definitions.hex_f2.hex_7d.Def_MIPRE_Foundations_Cost_PolyTime
import Definitions.hex_c9.hex_2f.Def_MIPRE_Foundations_CL_Closure
import Definitions.hex_1e.hex_5a.Def_MIPRE_Foundations_CL_Closure_B
import Definitions.hex_58.hex_e3.Def_MIPRE_Foundations_CL_Sampler
import Definitions.hex_1f.hex_25.Def_MIPRE_Foundations_Verifier
import Definitions.hex_d7.hex_f7.Def_MIPRE_Foundations_SAT_Succinct
import Definitions.hex_f2.hex_0c.Def_MIPRE_Foundations_SAT_Decoupled
import Definitions.hex_cf.hex_16.Def_MIPRE_Foundations_Cost_Closure
import Definitions.hex_f4.hex_e2.Def_MIPRE_Foundations_Cost_Loops_B
import Definitions.hex_a4.hex_df.Def_MIPRE_Foundations_Cost_Fold
import Definitions.hex_6d.hex_a3.Def_MIPRE_Foundations_Cost_Unary
import Definitions.hex_c1.hex_87.Def_MIPRE_Foundations_Cost_Numeric_B
import Definitions.hex_c7.hex_51.Def_MIPRE_Foundations_LowDegree_Encoding
import Definitions.hex_6e.hex_f4.Def_MIPRE_Foundations_SAT_Pcp
import Definitions.hex_f4.hex_e7.Def_MIPRE_Background_AnswerReduction_PcpPresentation
import Definitions.hex_74.hex_07.Def_MIPRE_Foundations_OracularGame
import Definitions.hex_f9.hex_b8.Def_MIPRE_Background_AnswerReduction_Predicate
import Definitions.hex_44.hex_8e.Def_MIPRE_Foundations_Closeness
import Definitions.hex_dd.hex_51.Def_MIPRE_Foundations_PerfectStrategy
import Definitions.hex_17.hex_e9.Def_MIPRE_Foundations_GameTransport
import Definitions.hex_b8.hex_1a.Def_MIPRE_Foundations_GameDouble
import Definitions.hex_b0.hex_9e.Def_MIPRE_Foundations_OracularSound
import Definitions.hex_08.hex_11.Def_MIPRE_Foundations_OpBound
import Definitions.hex_66.hex_0b.Def_MIPRE_Foundations_StateDistance
import Definitions.hex_22.hex_57.Def_MIPRE_Foundations_POVMValue
import Definitions.hex_88.hex_14.Def_MIPRE_Foundations_CrossConsistency
import Definitions.hex_11.hex_4a.Def_MIPRE_Foundations_PVM
import Definitions.hex_39.hex_6c.Def_MIPRE_Foundations_Commutation
import Definitions.hex_98.hex_26.Def_MIPRE_Foundations_Dilation
import Definitions.hex_65.hex_e6.Def_MIPRE_Foundations_LowDegree_SchwartzZippel
import Definitions.hex_d3.hex_02.Def_MIPRE_Foundations_Sandwich
import Definitions.hex_0d.hex_25.Def_MIPRE_Foundations_POVMMix
import Definitions.hex_96.hex_6d.Def_MIPRE_Foundations_GameAdapt
import Definitions.hex_98.hex_c7.Def_MIPRE_Foundations_RegisterReindex
import Definitions.hex_74.hex_eb.Def_MIPRE_Foundations_OracularTensor
import Definitions.hex_69.hex_95.Def_MIPRE_Foundations_OracularComplete
import Definitions.hex_c5.hex_1a.Def_MIPRE_Foundations_CL_Embedding
import Definitions.hex_90.hex_fb.Def_MIPRE_Foundations_CL_Graph
import Definitions.hex_a2.hex_07.Def_MIPRE_Foundations_CL_Detyping
import Definitions.hex_a5.hex_6d.Def_MIPRE_Foundations_CL_DetypingLaw
import Definitions.hex_18.hex_17.Def_MIPRE_Foundations_SampledGame
import Definitions.hex_05.hex_e0.Def_MIPRE_Foundations_CL_DetypingGame
import Definitions.hex_20.hex_08.Def_MIPRE_Foundations_GapCompression
import Definitions.hex_c0.hex_90.Def_MIPRE_Foundations_Cost_Codable_B
import Definitions.hex_ed.hex_3c.Def_MIPRE_Foundations_Halting_Descriptions
import Definitions.hex_73.hex_94.Def_MIPRE_Foundations_OracularTyped

/-!
# The answers of the answer-reduced verifier, as bit strings

Part of piece AR-3c of `planning/answer-reduction.md`: Table `tpcp` of `ld_compiler.tex`, the
answer formats of the eighteen PCP types, as bit strings.

An answer is a tuple of field elements of a length the type prescribes (`cnt`): one value, or the
`d + 1` or `md + 1` coefficients of one polynomial, for the first five copies; `m' + 6` values, or
`m' + 6` polynomials' coefficients, for the sixth. It is written as the list of the elements'
`k`-bit representations, serialized as the postorder bits of its encoding (`enc`), the format the
oracularized verifier already uses for its answer pairs (`pairEnc`). Reading an answer back
(`parse`) requires the list to decode, every block to have `k` bits and the count to be the
type's; a failed parse is rejected by the typed predicate, which is the format preamble of
`fig:decider-pcp` with its length bounds.

`parse_enc` is the round trip for an answer of the right format, and `length_enc_le` the bound
on the length of an honest answer: what completeness needs.
-/

noncomputable section

namespace MIPRE.AnswerReduction

open Finset MIPRE.LIDT MIPRE.LIDT.CL SAT Pcp Cost

variable {P : PcpParams} {k : ℕ} (E : BinField k)

/-! ## The number of field elements of an answer -/

variable (P) in
/-- The number of field elements in an answer of the PCP type `t` (Table `tpcp`). -/
def cnt (t : PcpTy) : ℕ :=
  if (t.1 : ℕ) < 5 then
    match t.2 with
    | .point => 1
    | .aline => dPcp + 1
    | .dline => P.m * dPcp + 1
  else
    match t.2 with
    | .point => P.m' + 6
    | .aline => (P.m' + 6) * (dPcp + 1)
    | .dline => (P.m' + 6) * (P.m' * dPcp + 1)

/-- The field elements of an answer, in order: the values, or the coefficients of each
polynomial in turn. -/
def elems : Ans P E.carrier → List E.carrier
  | .inl (.values a) => [a 0]
  | .inl (.apolys f) => List.ofFn (f 0)
  | .inl (.dpolys f) => List.ofFn (f 0)
  | .inr (.values a) => List.ofFn a
  | .inr (.apolys f) => List.ofFn fun r => f (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2
  | .inr (.dpolys f) => List.ofFn fun r => f (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2

/-- An answer of the type `t` from a list of field elements. -/
def ofElems (t : PcpTy) (l : List E.carrier) : Ans P E.carrier :=
  if (t.1 : ℕ) < 5 then
    .inl <| match t.2 with
      | .point => .values fun _ => l.getD 0 0
      | .aline => .apolys fun _ j => l.getD j 0
      | .dline => .dpolys fun _ j => l.getD j 0
  else
    .inr <| match t.2 with
      | .point => .values fun c => l.getD c 0
      | .aline => .apolys fun c j => l.getD (finProdFinEquiv (c, j)) 0
      | .dline => .dpolys fun c j => l.getD (finProdFinEquiv (c, j)) 0

/-! ## Bit strings -/

/-- **The honest encoding** of an answer: its elements' `k`-bit blocks, serialized. -/
def enc (a : Ans P E.carrier) : BitStr :=
  (encode ((elems E a).map E.toBits) : Data).toBitsPost

/-- **The bounded parse** of an answer of the type `t`: a serialized list of `cnt t` blocks of
`k` bits. -/
def parse (t : PcpTy) (s : BitStr) : Option (Ans P E.carrier) :=
  match (decode (Data.parse s) : Option (List BitStr)) with
  | some bs =>
    if bs.length = cnt P t ∧ ∀ b ∈ bs, b.length = k then some (ofElems E t (bs.map E.ofBits))
    else none
  | none => none

end MIPRE.AnswerReduction

end



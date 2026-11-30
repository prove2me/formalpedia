-- Prove2me | Definitions.hex_14.hex_7f.Def_MIPRE_Foundations_Introspection_Sampler
-- name    : MIPRE_Foundations_Introspection_Sampler
-- status  : Definition
-- author  : @thomasvidick
-- created : 2026-10-17T03:25:22.378509+00:00
-- url     : https://prove2.me/theorems/147f2dd4-9f0a-406b-a9d8-cc5d39c494e9
-- title:
--   Definitions of Sampler: The actual typed introspection sampler An executable three-level Pauli sampler extends to the complete introspection…
-- statement:
--   The definitions of the module `MIPRE.Foundations.Introspection.Sampler` of the MIP\* = RE formalization (commit `70cbf1c` of vidick/MIPRE-formalization). The actual typed introspection sampler. An executable three-level Pauli sampler extends to the complete introspection type set. Pauli presentations are retained, and every auxiliary type uses the zero presentation with a full first factor. The program satisfies every query clause and halts on arbitrary encoded inputs.
--
--   **Definitions** (2): `MIPRE.Introspection.detypedSampler` (The executable five-level introspection sampler after graph detyping.); `MIPRE.Introspection.typedSampler` (The typed introspection sampler, constructed from the executable Pauli sampler.).
--
--   **Embedded lemmas** (3): the small results the bodies of these definitions need (proof fields, `simp` rules, decidability and finiteness instances), proved inside the bundle so that it imports no unproved statement: `indicatorBits_empty`, `indicatorBits_univ`, `pad_length`.
--
--   **Formalization Note** The bundle is the module `MIPRE.Foundations.Introspection.Sampler` (`MIPRE/Foundations/Introspection/Sampler.lean`) with every declaration not listed removed, imports rewritten to the bundles of the module's import closure; the declarations keep their names, statements and bodies; the source module is split over 47 imported bundle(s).
-- source:
--   https://github.com/vidick/MIPRE-formalization/blob/70cbf1c52e3d5e1dff1162fdf952c9a9f4bd99ed/MIPRE/Foundations/Introspection/Sampler.lean; blueprint lem:intro-executable-sampler

/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/- Generated for Prove2Me from vidick/MIPRE-formalization@70cbf1c, MIPRE/Foundations/Introspection/Sampler.lean (definition bundle: declarations the uploaded statements rest on);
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
import Definitions.hex_c1.hex_59.Def_MIPRE_Foundations_Introspection_SamplerProgram
import Theorems.hex_28.hex_dc.Thm_MIPRE_CL_Detyping_toBits_zero
import Theorems.hex_fa.hex_21.Thm_MIPRE_Introspection_SamplerProgram_prog_closed
import Theorems.hex_9f.hex_23.Thm_MIPRE_Introspection_SamplerProgram_prog_halts
import Theorems.hex_06.hex_fd.Thm_MIPRE_Introspection_SamplerProgram_prog_run_call
import Theorems.hex_7d.hex_92.Thm_MIPRE_Introspection_SamplerProgram_prog_run_direct
import Theorems.hex_73.hex_93.Thm_MIPRE_Introspection_SamplerProgram_route_aux
import Theorems.hex_c6.hex_fb.Thm_MIPRE_Introspection_SamplerProgram_route_dimension
import Theorems.hex_51.hex_eb.Thm_MIPRE_Introspection_SamplerProgram_route_pauli
import Theorems.hex_93.hex_f8.Thm_MIPRE_Introspection_TypedPresentation_factor_aux
import Theorems.hex_89.hex_54.Thm_MIPRE_Introspection_TypedPresentation_family_exactlyOn
import Theorems.hex_88.hex_d4.Thm_MIPRE_Introspection_TypedPresentation_linear_aux
import Theorems.hex_8d.hex_af.Thm_MIPRE_Introspection_TypedPresentation_marginal_aux

/-! # The actual typed introspection sampler

An executable three-level Pauli sampler extends to the complete introspection
type set. Pauli presentations are retained, and every auxiliary type uses the
zero presentation with a full first factor. The program satisfies every query
clause and halts on arbitrary encoded inputs.
-/

noncomputable section

namespace MIPRE.Introspection

open Cost CL CL.Detyping CL.Detyping.Program SamplerProgram

theorem pad_length (b : Bool) {l : BitStr} {s : ℕ} (h : l.length = s) :
    pad b l = List.replicate s b := by simp [pad, List.map_const', h]

theorem indicatorBits_univ (s : ℕ) :
    indicatorBits (Finset.univ : Finset (Fin s)) = List.replicate s true := by
  simp [indicatorBits]

theorem indicatorBits_empty (s : ℕ) :
    indicatorBits (∅ : Finset (Fin s)) = List.replicate s false := by
  simp [indicatorBits]

variable {P : Type*} [SizedEncoding P]

/-- The typed introspection sampler, constructed from the executable Pauli sampler. -/
def typedSampler (ℓ : ℕ) (S : TypedSampler 3 P) : TypedSampler 3 (QuestionType P ℓ) where
  prog := SamplerProgram.prog S
  closed := prog_closed S
  dim := S.dim
  cl n w := TypedPresentation.family (S.cl n w)
  cl_exactlyOn n w := TypedPresentation.family_exactlyOn _ (S.cl_exactlyOn n w)
  runs_dimension n := by
    obtain ⟨time, hr⟩ := S.runs_dimension n
    exact prog_run_call S _ _ _ time (route_dimension (P := QuestionType P ℓ) n) hr
  runs_marginal n w t j z hj hj' hz := by
    cases t with
    | inl p =>
      obtain ⟨time, hr⟩ := S.runs_marginal n w p j z hj hj' hz
      exact prog_run_call S _ _ _ time (route_pauli ℓ n p (.marginal w j z)) hr
    | inr t =>
      rcases t with ⟨t, role⟩
      rw [TypedPresentation.marginal_aux, toBits_zero]
      apply prog_run_direct S
      rw [route_aux]
      simp only [auxResult, Sampler.Query.toTuple, show ¬(1 : ℕ) = 2 by omega,
        show ¬(1 : ℕ) = 3 by omega, ↓reduceIte, pad_length false hz]
  runs_linear n w t j u y hj hj' hu hy := by
    cases t with
    | inl p =>
      obtain ⟨time, hr⟩ := S.runs_linear n w p j u y hj hj' hu hy
      exact prog_run_call S _ _ _ time (route_pauli ℓ n p (.linear w j u y)) hr
    | inr t =>
      rcases t with ⟨t, role⟩
      rw [TypedPresentation.linear_aux]
      simp only [LinearMap.zero_apply, toBits_zero]
      apply prog_run_direct S
      rw [route_aux]
      simp only [auxResult, Sampler.Query.toTuple, ↓reduceIte, pad_length false hy]
  runs_factor n w t j u hj hj' hu := by
    have huLen : u.length = S.dim n := by
      obtain ⟨x, rfl⟩ := hu
      exact length_toBits _
    cases t with
    | inl p =>
      obtain ⟨time, hr⟩ := S.runs_factor n w p j u hj hj' hu
      exact prog_run_call S _ _ _ time (route_pauli ℓ n p (.factor w j u)) hr
    | inr t =>
      rcases t with ⟨t, role⟩
      rw [TypedPresentation.factor_aux]
      by_cases hj1 : j = 1
      · have hz : j - 1 = 0 := by omega
        simp only [hz, ↓reduceIte, indicatorBits_univ]
        apply prog_run_direct S
        rw [route_aux]
        simp only [auxResult, Sampler.Query.toTuple, show ¬(3 : ℕ) = 2 by omega,
          ↓reduceIte, hj1, decide_true, pad_length true huLen]
      · have hz : j - 1 ≠ 0 := by omega
        simp only [hz, ↓reduceIte, indicatorBits_empty]
        apply prog_run_direct S
        rw [route_aux]
        simp only [auxResult, Sampler.Query.toTuple, show ¬(3 : ℕ) = 2 by omega,
          ↓reduceIte, hj1, decide_false, pad_length false huLen]
  halts := prog_halts S

section Detyped

variable [Fintype P] [DecidableEq P]

/-- The executable five-level introspection sampler after graph detyping. -/
def detypedSampler (E : P → P → Bool) (X Z : P) (ℓ : ℕ) (S : TypedSampler 3 P) : CL.Sampler 5 :=
  Detyping.sampler (TypeGraph.Adj E X Z) (typedSampler ℓ S) (by decide)

end Detyped

end MIPRE.Introspection



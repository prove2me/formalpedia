-- Prove2me | Definitions.hex_a5.hex_a2.Def_MIPRE_Foundations_SAT_PcpFormat
-- name    : MIPRE_Foundations_SAT_PcpFormat
-- status  : Definition
-- author  : @thomasvidick
-- created : 2026-10-17T01:57:27.312985+00:00
-- url     : https://prove2.me/theorems/a5a2a19f-4019-4c9d-b5de-851e23e5a5d8
-- title:
--   Definitions of PcpFormat: Executable specification and view checks for the classical PCP
-- statement:
--   The definitions of the module `MIPRE.Foundations.SAT.PcpFormat` of the MIP\* = RE formalization (commit `70cbf1c` of vidick/MIPRE-formalization). # Executable specification and view checks for the classical PCP
--
--   **Definitions** (6): `MIPRE.SAT.allBoolProg` (Test all supplied bits without interpreting their number as a binary magnitude.); `MIPRE.SAT.validBool` (The five finite conditions making a decider specification valid.); `MIPRE.SAT.validProg` (Uniform specification checking, including the actual encoded program size.); `MIPRE.SAT.viewFormatProg` (Check both coordinate-list lengths and every field coefficient width.); `MIPRE.SAT.widthsProg` (Check a list of coefficient widths against a binary-specified field degree.); `_private.MIPRE.Foundations.SAT.PcpFormat.0.MIPRE.SAT.andProg`.
--
--   **Embedded lemmas** (5): the small results the bodies of these definitions need (proof fields, `simp` rules, decidability and finiteness instances), proved inside the bundle so that it imports no unproved statement: `allBoolProg_apply`, `validProg_apply`, `widthsProg_apply`, `esize_bool_le`, `fold_and`.
--
--   **Formalization Note** The bundle is the module `MIPRE.Foundations.SAT.PcpFormat` (`MIPRE/Foundations/SAT/PcpFormat.lean`) with every declaration not listed removed, imports rewritten to the bundles of the module's import closure; the declarations keep their names, statements and bodies; the source module is split over 31 imported bundle(s).
-- source:
--   https://github.com/vidick/MIPRE-formalization/blob/70cbf1c52e3d5e1dff1162fdf952c9a9f4bd99ed/MIPRE/Foundations/SAT/PcpFormat.lean

/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/- Generated for Prove2Me from vidick/MIPRE-formalization@70cbf1c, MIPRE/Foundations/SAT/PcpFormat.lean (definition bundle: declarations the uploaded statements rest on);
   produced mechanically by prove2me/tools/gen.py, never edited by hand. -/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Size
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_28.hex_94.Def_MIPRE_Foundations_Games
import Definitions.hex_32.hex_a9.Def_MIPRE_Foundations_CL_Register
import Definitions.hex_c8.hex_b3.Def_MIPRE_Foundations_CL_Basic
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
import Definitions.hex_c1.hex_5a.Def_MIPRE_Foundations_Cost_Binary
import Definitions.hex_90.hex_72.Def_MIPRE_Foundations_SAT_Formula
import Definitions.hex_f5.hex_ea.Def_MIPRE_Foundations_SAT_FmlLib
import Definitions.hex_bd.hex_d3.Def_MIPRE_Foundations_SAT_Flatten
import Definitions.hex_a4.hex_e6.Def_MIPRE_Foundations_Cost_Reader
import Definitions.hex_9f.hex_d1.Def_MIPRE_Foundations_SAT_FmlProg
import Definitions.hex_19.hex_30.Def_MIPRE_Foundations_SAT_ArrayProg
import Definitions.hex_80.hex_ef.Def_MIPRE_Foundations_Cost_BinaryArithmetic
import Definitions.hex_ff.hex_b2.Def_MIPRE_Foundations_Cost_BinaryCompare
import Definitions.hex_4c.hex_88.Def_MIPRE_Foundations_Cost_SizeProgram

/-! # Executable specification and view checks for the classical PCP -/

namespace MIPRE.SAT

open Cost Cost.PolyTimeFun Polynomial

noncomputable def andProg : PolyTimeFun (Bool × Bool) Bool :=
  congr (ite fst snd (const false)) (fun p => p.1 && p.2)
    (by rintro ⟨a, b⟩; cases a <;> rfl)

theorem fold_and (l : List Bool) (a : Bool) :
    l.foldl (fun b c => b && c) a = (a && l.all id) := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih => simp only [List.foldl_cons, ih, List.all_cons, id_eq, Bool.and_assoc]

theorem esize_bool_le (b : Bool) : esize b ≤ 3 := by cases b <;> decide

/-- Test all supplied bits without interpreting their number as a binary magnitude. -/
noncomputable def allBoolProg : PolyTimeFun (List Bool) Bool :=
  let scan := foldlAdd andProg 3 (by
    intro s a
    have hb := esize_bool_le (andProg (s, a))
    simp only [Polynomial.eval_ofNat]
    omega)
  congr (scan.comp ((PolyTimeFun.id _).pair (const true))) (fun l => l.all id) (by
    intro l
    change l.foldl (fun a b => a && b) true = _
    rw [fold_and]
    rfl)

@[simp] theorem allBoolProg_apply (l : List Bool) : allBoolProg l = l.all id := rfl

/-- Check a list of coefficient widths against a binary-specified field degree. -/
noncomputable def widthsProg : PolyTimeFun (ℕ × List BitStr) Bool :=
  let item : PolyTimeFun (BitStr × ℕ) Bool :=
    ArrayProg.eqNat.comp ((unaryToBin.comp (length.comp fst)).pair snd)
  congr (allBoolProg.comp ((mapWith item).comp (snd.pair fst)))
    (fun p => p.2.all (fun b => decide (b.length = p.1))) (by intro p; simp [item])

@[simp] theorem widthsProg_apply (p : ℕ × List BitStr) :
    widthsProg p = p.2.all (fun b => decide (b.length = p.1)) := rfl

/-- The five finite conditions making a decider specification valid. -/
def validBool (p : DescInput) : Bool :=
  decide (p.1.2.2.2.1 ≤ p.1.2.2.1) &&
  decide (2 * Nat.size p.1.2.1 ≤ p.1.2.2.1) &&
  decide (esize p.1.1 ≤ p.1.2.2.2.2) &&
  decide (p.2.1.length ≤ p.1.2.2.2.1) && decide (p.2.2.length ≤ p.1.2.2.2.1)

/-- Uniform specification checking, including the actual encoded program size. -/
noncomputable def validProg : PolyTimeFun DescInput Bool :=
  let pars : PolyTimeFun DescInput (ℕ × ℕ × ℕ × ℕ) := snd.comp fst
  let n := fst.comp pars
  let T := fst.comp (snd.comp pars)
  let Q := fst.comp (snd.comp (snd.comp pars))
  let σ := snd.comp (snd.comp (snd.comp pars))
  let bits : PolyTimeFun ℕ BitStr := ofEncodeEq Nat.bits (fun _ => rfl)
  let logBits := length.comp (bits.comp n)
  let logn := unaryToBin.comp (append.comp (logBits.pair logBits))
  let progSize := unaryToBin.comp ((encodedSizeU Prog).comp (fst.comp fst))
  let lx := unaryToBin.comp (length.comp (fst.comp snd))
  let ly := unaryToBin.comp (length.comp (snd.comp snd))
  let c₁ := leNat.comp (Q.pair T)
  let c₂ := leNat.comp (logn.pair T)
  let c₃ := leNat.comp (progSize.pair σ)
  let c₄ := leNat.comp (lx.pair Q)
  let c₅ := leNat.comp (ly.pair Q)
  congr (ap₂ andProg (ap₂ andProg (ap₂ andProg (ap₂ andProg c₁ c₂) c₃) c₄) c₅)
    validBool (by intro p; simp [andProg, c₁, c₂, c₃, c₄, c₅, pars, n, T, Q, σ,
      logn, logBits, bits, progSize, lx, ly, validBool, two_mul, Nat.size_eq_bits_len])

@[simp] theorem validProg_apply (p : DescInput) : validProg p = validBool p := rfl

/-- Check both coordinate-list lengths and every field coefficient width.
The first input pair supplies the binary degree and outer dimension. -/
noncomputable def viewFormatProg :
    PolyTimeFun ((ℕ × ℕ) × List BitStr × List BitStr) Bool :=
  let k : PolyTimeFun ((ℕ × ℕ) × List BitStr × List BitStr) ℕ := fst.comp fst
  let m := snd.comp fst
  let z := fst.comp snd
  let ev := snd.comp snd
  let lz := unaryToBin.comp (length.comp z)
  let lev := unaryToBin.comp (length.comp ev)
  let expect := addUnary.comp (m.pair (const (unary 6)))
  let lengths := ap₂ andProg (ArrayProg.eqNat.comp (lz.pair m))
    (ArrayProg.eqNat.comp (lev.pair expect))
  ap₂ andProg (ap₂ andProg lengths (widthsProg.comp (k.pair z))) (widthsProg.comp (k.pair ev))

end MIPRE.SAT



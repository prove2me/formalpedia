-- Prove2me | Definitions.hex_e0.hex_91.Def_MIPRE_TM_CookLevin_Assemble
-- name    : MIPRE_TM_CookLevin_Assemble
-- status  : Definition
-- author  : @thomasvidick
-- created : 2026-10-17T02:33:12.144234+00:00
-- url     : https://prove2.me/theorems/e091ce03-9e77-4086-ac6f-6256cffa2719
-- title:
--   Definitions of Assemble: Assembling the succinct Cook–Levin theorem `MIPRE.SAT.succinctCookLevin` inhabits `SuccinctCookLevin`, which is…
-- statement:
--   The definitions of the module `MIPRE.TM.CookLevin.Assemble` of the MIP\* = RE formalization (commit `70cbf1c` of vidick/MIPRE-formalization). Assembling the succinct Cook–Levin theorem. `MIPRE.SAT.succinctCookLevin` inhabits `SuccinctCookLevin`, which is blueprint `thm:succinct-sat`. Everything mathematical is already proved; what is left is to discharge, from the validity hypotheses, the side conditions the describer's theorems carry at `e = eOf T σ`, and to name the two parameter functions. * `T ≤ Sof (eOf T σ)`, `T + 3 < 2 ^ W (eOf T σ)` and `FixedLen`: the five fixed tapes are shorter than the tableau, since `|𝒟| ≤ σ < 2 ^ ⌈log σ⌉` and `2 ⌈log n⌉ ≤ T`, `|x|, |y| ≤ Q ≤ T`, and `eOf` has `5 ⌈log T⌉ + 5 ⌈log σ⌉ + 24` in the…
--
--   **Definitions** (12): `MIPRE.TM.CookLevin.Desc.LOf` (The parameter the gate bound is a polynomial in.); `MIPRE.TM.CookLevin.Desc.mParam` (The variable-count exponent `m(T, σ)`.); `MIPRE.TM.CookLevin.Desc.rParam` (The bit lengths of the parameters: the exponent of the gate bound is a multiple of this, which is why the bound is computable without any…); `MIPRE.TM.CookLevin.Desc.rProg` (`rParam`, in unary.); `MIPRE.TM.CookLevin.Desc.roundA` (The coefficient sum of a polynomial bound.); `MIPRE.TM.CookLevin.Desc.roundC` (The additive constant of the rounded bound.); `MIPRE.TM.CookLevin.Desc.roundK` (The degree of a polynomial bound.); `MIPRE.TM.CookLevin.Desc.roundPoly` (The polynomial the rounded bound stays inside.); `MIPRE.TM.CookLevin.Desc.roundUp` (**A polynomial bound, rounded up to a power of two** whose exponent is a multiple of the bit lengths of the parameters.); `MIPRE.TM.CookLevin.Desc.roundUpProg` (**A rounded bound, as a program**: a power of two whose exponent is unary, so no arithmetic on numbers is needed.); `MIPRE.TM.CookLevin.Desc.sizeN` (`Nat.size`.); `MIPRE.TM.CookLevin.Desc.toPInp` (`((𝒟, n, T, Q, σ), x, y)` reordered to `((T, σ), (𝒟, n), (x, y))`.).
--
--   **Embedded lemmas** (3): the small results the bodies of these definitions need (proof fields, `simp` rules, decidability and finiteness instances), proved inside the bundle so that it imports no unproved statement: `length_rProg`, `sizeN_apply`, `toPInp_apply`.
--
--   **Formalization Note** The bundle is the module `MIPRE.TM.CookLevin.Assemble` (`MIPRE/TM/CookLevin/Assemble.lean`) with every declaration not listed removed, imports rewritten to the bundles of the module's import closure; the declarations keep their names, statements and bodies; the source module is split over 67 imported bundle(s).
-- source:
--   https://github.com/vidick/MIPRE-formalization/blob/70cbf1c52e3d5e1dff1162fdf952c9a9f4bd99ed/MIPRE/TM/CookLevin/Assemble.lean

/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/
/- Generated for Prove2Me from vidick/MIPRE-formalization@70cbf1c, MIPRE/TM/CookLevin/Assemble.lean (definition bundle: declarations the uploaded statements rest on);
   produced mechanically by prove2me/tools/gen.py, never edited by hand. -/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Matrix.Order
import Mathlib.Computability.Language
import Mathlib.Computability.Primrec.List
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Size
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Sign.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Pi
import Mathlib.Logic.Denumerable
import Mathlib.Logic.Function.Iterate
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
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
import Definitions.hex_cf.hex_16.Def_MIPRE_Foundations_Cost_Closure
import Definitions.hex_f4.hex_e2.Def_MIPRE_Foundations_Cost_Loops_B
import Definitions.hex_a4.hex_df.Def_MIPRE_Foundations_Cost_Fold
import Definitions.hex_6d.hex_a3.Def_MIPRE_Foundations_Cost_Unary
import Definitions.hex_c1.hex_87.Def_MIPRE_Foundations_Cost_Numeric_B
import Definitions.hex_c0.hex_90.Def_MIPRE_Foundations_Cost_Codable_B
import Definitions.hex_c1.hex_5a.Def_MIPRE_Foundations_Cost_Binary
import Definitions.hex_90.hex_72.Def_MIPRE_Foundations_SAT_Formula
import Definitions.hex_f5.hex_ea.Def_MIPRE_Foundations_SAT_FmlLib
import Definitions.hex_bd.hex_d3.Def_MIPRE_Foundations_SAT_Flatten
import Definitions.hex_a4.hex_e6.Def_MIPRE_Foundations_Cost_Reader
import Definitions.hex_9f.hex_d1.Def_MIPRE_Foundations_SAT_FmlProg
import Definitions.hex_7d.hex_88.Def_MIPRE_Foundations_Cost_TreeBits
import Definitions.hex_6c.hex_63.Def_MIPRE_Foundations_Cost_Machine_B
import Definitions.hex_54.hex_96.Def_MIPRE_Foundations_Cost_MachineData_B
import Definitions.hex_2a.hex_fd.Def_MIPRE_Foundations_Cost_MachineBound_B
import Definitions.hex_0f.hex_bc.Def_MIPRE_Foundations_Cost_Growth
import Definitions.hex_0c.hex_e6.Def_MIPRE_Cslib_Foundations_Data_RelatesInSteps
import Definitions.hex_7d.hex_23.Def_MIPRE_Cslib_Computability_Machines_Turing_MultiTape_Deterministic
import Definitions.hex_30.hex_06.Def_MIPRE_TM_MultiInput_Deterministic
import Definitions.hex_ea.hex_26.Def_MIPRE_TM_CookLevin_Local
import Definitions.hex_21.hex_e1.Def_MIPRE_Foundations_SAT_Tseitin
import Definitions.hex_24.hex_4a.Def_MIPRE_TM_CookLevin_Tableau
import Definitions.hex_ce.hex_39.Def_MIPRE_TM_Interp_Instr
import Definitions.hex_da.hex_04.Def_MIPRE_TM_Interp_Machine
import Definitions.hex_31.hex_4c.Def_MIPRE_TM_CookLevin_Layout
import Definitions.hex_37.hex_8e.Def_MIPRE_TM_CookLevin_FieldFml
import Definitions.hex_8b.hex_c7.Def_MIPRE_TM_CookLevin_Kinds
import Definitions.hex_17.hex_56.Def_MIPRE_TM_CookLevin_Families
import Definitions.hex_e7.hex_e7.Def_MIPRE_TM_CookLevin_Window
import Definitions.hex_3f.hex_59.Def_MIPRE_TM_CookLevin_FamilyFml
import Definitions.hex_09.hex_a8.Def_MIPRE_TM_Interp_Tape
import Definitions.hex_ef.hex_93.Def_MIPRE_TM_Interp_Reach
import Definitions.hex_b8.hex_9a.Def_MIPRE_TM_Interp_Routines
import Definitions.hex_17.hex_7c.Def_MIPRE_TM_Interp_Repr
import Definitions.hex_6a.hex_ba.Def_MIPRE_TM_Interp_CopyTree
import Definitions.hex_c5.hex_55.Def_MIPRE_TM_Interp_GetEnv
import Definitions.hex_64.hex_6d.Def_MIPRE_TM_Interp_Desc
import Definitions.hex_15.hex_83.Def_MIPRE_TM_Interp_Step
import Definitions.hex_fd.hex_a2.Def_MIPRE_TM_Interp_InputRoutines
import Definitions.hex_b4.hex_e3.Def_MIPRE_TM_Interp_Run
import Definitions.hex_03.hex_61.Def_MIPRE_Foundations_SAT_Table
import Definitions.hex_85.hex_ba.Def_MIPRE_TM_CookLevin_Params
import Definitions.hex_e5.hex_53.Def_MIPRE_TM_CookLevin_AnsEnd
import Definitions.hex_6f.hex_50.Def_MIPRE_TM_CookLevin_Index
import Definitions.hex_f6.hex_3c.Def_MIPRE_TM_CookLevin_Describer
import Definitions.hex_57.hex_97.Def_MIPRE_TM_CookLevin_LayoutProg
import Definitions.hex_8e.hex_5b.Def_MIPRE_TM_CookLevin_FieldProg
import Definitions.hex_ef.hex_fb.Def_MIPRE_TM_CookLevin_FamilyProg
import Definitions.hex_2d.hex_7b.Def_MIPRE_TM_CookLevin_DescProg
import Definitions.hex_ab.hex_fd.Def_MIPRE_TM_CookLevin_Semantics
import Definitions.hex_5d.hex_26.Def_MIPRE_TM_CookLevin_Correct
import Definitions.hex_21.hex_5e.Def_MIPRE_TM_CookLevin_Sound
import Definitions.hex_81.hex_b4.Def_MIPRE_TM_CookLevin_Sat

/-!
# Assembling the succinct Cook–Levin theorem

`MIPRE.SAT.succinctCookLevin` inhabits `SuccinctCookLevin`, which is blueprint
`thm:succinct-sat`. Everything mathematical is already proved; what is left is to discharge,
from the validity hypotheses, the side conditions the describer's theorems carry at
`e = eOf T σ`, and to name the two parameter functions.

* `T ≤ Sof (eOf T σ)`, `T + 3 < 2 ^ W (eOf T σ)` and `FixedLen`: the five fixed tapes are
  shorter than the tableau, since `|𝒟| ≤ σ < 2 ^ ⌈log σ⌉` and `2 ⌈log n⌉ ≤ T`, `|x|, |y| ≤ Q
  ≤ T`, and `eOf` has `5 ⌈log T⌉ + 5 ⌈log σ⌉ + 24` in the exponent.
* `4 T ≤ 2 ^ m`: an answer index is below `2 ^ flagOff`, and `flagOff < m`.
* The gate bound: the time bound of the program, evaluated at a linear majorant of the size of
  its input. To make it *computable from the parameters in time polynomial in their bit
  lengths* (item 5) it is rounded up to a power of two, `s = 2 ^ (k · r + c)` with
  `r = ⌈log ⌈log n⌉⌉ + ⌈log ⌈log T⌉⌉ + ⌈log Q⌉ + ⌈log σ⌉`: that needs no arithmetic on
  numbers, only `pow2P` on a unary exponent, and it is squeezed between the true gate count
  and a polynomial in `⌈log n⌉ + ⌈log T⌉ + Q + σ` (`planning/succinct-cook-levin.md`, S4).
-/

namespace MIPRE.TM.CookLevin.Desc

open Interp SAT Cost Cost.PolyTimeFun

/-! ## Sizes of encodings -/

/-! ## The tableau is long enough -/

/-! ## The describer in the order the structure asks for -/

/-- `((𝒟, n, T, Q, σ), x, y)` reordered to `((T, σ), (𝒟, n), (x, y))`. -/
noncomputable def toPInp : PolyTimeFun DescInput PInp :=
  let pR : PolyTimeFun DescInput (Prog × ℕ × ℕ × ℕ × ℕ) := fst
  let DR : PolyTimeFun DescInput Prog := ap₁ fst pR
  let nR : PolyTimeFun DescInput ℕ := ap₁ fst (ap₁ snd pR)
  let TR : PolyTimeFun DescInput ℕ := ap₁ fst (ap₁ snd (ap₁ snd pR))
  let σR : PolyTimeFun DescInput ℕ := ap₁ snd (ap₁ snd (ap₁ snd (ap₁ snd pR)))
  (TR.pair σR).pair ((DR.pair nR).pair ((ap₁ fst snd).pair (ap₁ snd snd)))

@[simp] theorem toPInp_apply (inp : DescInput) :
    toPInp inp = ((inp.1.2.2.1, inp.1.2.2.2.2), (inp.1.1, inp.1.2.1), inp.2.1, inp.2.2) := rfl

/-! ## The size of the describer's input -/

/-- The parameter the gate bound is a polynomial in. -/
def LOf (n T Q σ : ℕ) : ℕ := Nat.size n + Nat.size T + Q + σ

/-! ## The two parameter functions -/

/-- The variable-count exponent `m(T, σ)`. -/
noncomputable def mParam (T σ : ℕ) : ℕ := mOf (eOf T σ) Gc

/-- The bit lengths of the parameters: the exponent of the gate bound is a multiple of this,
which is why the bound is computable without any arithmetic on numbers. -/
def rParam (n T Q σ : ℕ) : ℕ :=
  Nat.size (Nat.size n) + Nat.size (Nat.size T) + Nat.size Q + Nat.size σ

/-! ### Rounding a polynomial bound up to a power of two

Item 5 asks for the gate bound to be computable in time polynomial in the *bit lengths* of
the parameters, while item 3 lets it grow polynomially in `Q` and `σ` themselves. So the
bound is a number of about `log Q + log σ` bits that depends polynomially on `Q`, and
computing it looks as though it needs binary multiplication, which the ambient model does not
have. `roundUp P` is the way out: a power of two whose exponent is a multiple of `rParam`, so
that the exponent is unary and the value is `pow2P` on it. It is squeezed between `P` and a
polynomial, which is `le_roundUp` and `roundUp_le`. -/

/-- The degree of a polynomial bound. -/
noncomputable def roundK (P : Polynomial ℕ) : ℕ := P.natDegree

/-- The coefficient sum of a polynomial bound. -/
noncomputable def roundA (P : Polynomial ℕ) : ℕ :=
  ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i

/-- The additive constant of the rounded bound. -/
noncomputable def roundC (P : Polynomial ℕ) : ℕ := Nat.size (roundA P * 5 ^ roundK P)

/-- **A polynomial bound, rounded up to a power of two** whose exponent is a multiple of the
bit lengths of the parameters. -/
noncomputable def roundUp (P : Polynomial ℕ) (n T Q σ : ℕ) : ℕ :=
  2 ^ (roundK P * rParam n T Q σ + roundC P)

/-- The polynomial the rounded bound stays inside. -/
noncomputable def roundPoly (P : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C (2 ^ roundC P) *
    (Polynomial.C 2 * Polynomial.X + Polynomial.C 1) ^ (4 * roundK P)

/-! ### The gate bound of the describer -/

/-! ## The parameters as programs (item 5) -/

/-- `Nat.size`. -/
noncomputable def sizeN : PolyTimeFun ℕ ℕ := ap₁ unaryToBin sizeU

@[simp] theorem sizeN_apply (k : ℕ) : sizeN k = Nat.size k := by
  rw [sizeN, ap₁_apply, unaryToBin_apply, length_sizeU]

/-- `rParam`, in unary. -/
noncomputable def rProg : PolyTimeFun (ℕ × ℕ × ℕ × ℕ) Unary :=
  ap₂ addU (ap₂ addU (ap₂ addU (ap₁ sizeU (ap₁ sizeN fst)) (ap₁ sizeU (ap₁ sizeN (ap₁ fst snd))))
    (ap₁ sizeU (ap₁ fst (ap₁ snd snd)))) (ap₁ sizeU (ap₁ snd (ap₁ snd snd)))

@[simp] theorem length_rProg (p : ℕ × ℕ × ℕ × ℕ) :
    (rProg p).length = rParam p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  simp [rProg, rParam]
  omega

/-- **A rounded bound, as a program**: a power of two whose exponent is unary, so no
arithmetic on numbers is needed. -/
noncomputable def roundUpProg (P : Polynomial ℕ) : PolyTimeFun (ℕ × ℕ × ℕ × ℕ) ℕ :=
  ap₁ pow2P (ap₂ addU (ap₁ (nsmulU (roundK P)) rProg) (const (unary (roundC P))))

end MIPRE.TM.CookLevin.Desc

namespace MIPRE.SAT

open Cost TM.CookLevin.Desc

end MIPRE.SAT



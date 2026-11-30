-- Prove2me | Definitions.hex_67.hex_d8.Def_MIPRE_Foundations_SAT_PcpFieldTests
-- name    : MIPRE_Foundations_SAT_PcpFieldTests
-- status  : Definition
-- author  : @thomasvidick
-- created : 2026-10-17T02:04:55.057985+00:00
-- url     : https://prove2.me/theorems/67d8e5ab-4622-4622-b4b7-55a0f526a2fc
-- title:
--   Definitions of PcpFieldTests: Executable field arithmetic for the two PCP tests The literal list contains pairs of claimed answer values and sign…
-- statement:
--   The definitions of the module `MIPRE.Foundations.SAT.PcpFieldTests` of the MIP\* = RE formalization (commit `70cbf1c` of vidick/MIPRE-formalization). Executable field arithmetic for the two PCP tests. The literal list contains pairs of claimed answer values and sign coordinates. The certificate list contains pairs of claimed certificate values and point coordinates. The surrounding verifier supplies their prescribed lengths.
--
--   **Definitions** (12): `MIPRE.SAT.PcpFieldTests.CorrectPairs`; `MIPRE.SAT.PcpFieldTests.TestInput` (Modulus, circuit value, claimed main certificate, literals, and zero terms.); `MIPRE.SAT.PcpFieldTests.certificateTerm`; `MIPRE.SAT.PcpFieldTests.certificateTermProg`; `MIPRE.SAT.PcpFieldTests.certificateValue`; `MIPRE.SAT.PcpFieldTests.certificateValueProg`; `MIPRE.SAT.PcpFieldTests.checks`; `MIPRE.SAT.PcpFieldTests.checksProg` (Both raw coefficient-vector equality tests, as one uniform ambient program.); `MIPRE.SAT.PcpFieldTests.formulaValue`; `MIPRE.SAT.PcpFieldTests.formulaValueProg`; `MIPRE.SAT.PcpFieldTests.literalProduct`; `MIPRE.SAT.PcpFieldTests.literalProductProg`.
--
--   **Embedded lemmas** (5): the small results the bodies of these definitions need (proof fields, `simp` rules, decidability and finiteness instances), proved inside the bundle so that it imports no unproved statement: `certificateTermProg_apply`, `certificateValueProg_apply`, `checksProg_apply`, `formulaValueProg_apply`, `literalProductProg_apply`.
--
--   **Formalization Note** The bundle is the module `MIPRE.Foundations.SAT.PcpFieldTests` (`MIPRE/Foundations/SAT/PcpFieldTests.lean`) with every declaration not listed removed, imports rewritten to the bundles of the module's import closure; the declarations keep their names, statements and bodies; the source module is split over 28 imported bundle(s).
-- source:
--   https://github.com/vidick/MIPRE-formalization/blob/70cbf1c52e3d5e1dff1162fdf952c9a9f4bd99ed/MIPRE/Foundations/SAT/PcpFieldTests.lean

/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/- Generated for Prove2Me from vidick/MIPRE-formalization@70cbf1c, MIPRE/Foundations/SAT/PcpFieldTests.lean (definition bundle: declarations the uploaded statements rest on);
   produced mechanically by prove2me/tools/gen.py, never edited by hand. -/
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Size
import Mathlib.Data.Set.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_30.hex_5e.Def_MIPRE_Foundations_Cost_Basic_B
import Definitions.hex_90.hex_3c.Def_MIPRE_Foundations_Cost_Encoding_B
import Definitions.hex_30.hex_8e.Def_MIPRE_Foundations_SAT_Circuit
import Definitions.hex_fb.hex_7b.Def_MIPRE_Foundations_SAT_Cnf
import Definitions.hex_f2.hex_7d.Def_MIPRE_Foundations_Cost_PolyTime
import Definitions.hex_cf.hex_16.Def_MIPRE_Foundations_Cost_Closure
import Definitions.hex_f4.hex_e2.Def_MIPRE_Foundations_Cost_Loops_B
import Definitions.hex_a4.hex_df.Def_MIPRE_Foundations_Cost_Fold
import Definitions.hex_6d.hex_a3.Def_MIPRE_Foundations_Cost_Unary
import Definitions.hex_c1.hex_87.Def_MIPRE_Foundations_Cost_Numeric_B
import Definitions.hex_c7.hex_51.Def_MIPRE_Foundations_LowDegree_Encoding
import Definitions.hex_91.hex_32.Def_MIPRE_Foundations_LowDegree_BinaryRepresentation
import Definitions.hex_c4.hex_67.Def_MIPRE_Foundations_LowDegree_BinaryPolynomial
import Definitions.hex_b7.hex_4a.Def_MIPRE_Foundations_LowDegree_BinaryConstants
import Definitions.hex_c1.hex_5a.Def_MIPRE_Foundations_Cost_Binary
import Definitions.hex_90.hex_72.Def_MIPRE_Foundations_SAT_Formula
import Definitions.hex_f5.hex_ea.Def_MIPRE_Foundations_SAT_FmlLib
import Definitions.hex_bd.hex_d3.Def_MIPRE_Foundations_SAT_Flatten
import Definitions.hex_a4.hex_e6.Def_MIPRE_Foundations_Cost_Reader
import Definitions.hex_9f.hex_d1.Def_MIPRE_Foundations_SAT_FmlProg
import Definitions.hex_19.hex_30.Def_MIPRE_Foundations_SAT_ArrayProg
import Definitions.hex_1b.hex_5d.Def_MIPRE_Foundations_LowDegree_BinaryFold
import Definitions.hex_21.hex_e1.Def_MIPRE_Foundations_SAT_Tseitin
import Definitions.hex_05.hex_cd.Def_MIPRE_Foundations_SAT_GateProg
import Definitions.hex_28.hex_11.Def_MIPRE_Foundations_SAT_InputRouting
import Definitions.hex_c1.hex_a7.Def_MIPRE_Foundations_SAT_InputRoutingProg
import Definitions.hex_22.hex_44.Def_MIPRE_Foundations_SAT_CircuitArithmetization
import Definitions.hex_0b.hex_e9.Def_MIPRE_Foundations_SAT_GateFieldEval

/-!
# Executable field arithmetic for the two PCP tests

The literal list contains pairs of claimed answer values and sign coordinates.
The certificate list contains pairs of claimed certificate values and point
coordinates. The surrounding verifier supplies their prescribed lengths.
-/

namespace MIPRE.SAT.PcpFieldTests

open Cost LowDegree LowDegree.BinaryPolynomial

def literalProduct (p : BitStr) (l : List (BitStr × BitStr)) : BitStr :=
  arithmeticFold true p (oneBits p) (l.map (fun a => xorBits a.1 a.2))

def formulaValue (p φ : BitStr) (l : List (BitStr × BitStr)) : BitStr :=
  mulReduce p φ (literalProduct p l)

def certificateTerm (p : BitStr) (a : BitStr × BitStr) : BitStr :=
  mulReduce p a.1 (mulReduce p a.2 (xorBits (oneBits p) a.2))

def certificateValue (p : BitStr) (l : List (BitStr × BitStr)) : BitStr :=
  arithmeticFold false p (zeroBits p) (l.map (certificateTerm p))

def CorrectPairs (p : BitStr) (l : List (BitStr × BitStr)) : Prop :=
  ∀ a ∈ l, a.1.length = p.length ∧ a.2.length = p.length

variable {R : Type*} [CommRing R] [CharP R 2]

section Programs

open Cost.PolyTimeFun

noncomputable def literalProductProg : PolyTimeFun (BitStr × List (BitStr × BitStr)) BitStr :=
  (arithmeticFoldProg true).comp
    (fst.pair ((oneBitsProg.comp fst).pair ((map xorBitsProg).comp snd)))

@[simp] theorem literalProductProg_apply (p : BitStr) (l : List (BitStr × BitStr)) :
    literalProductProg (p, l) = literalProduct p l := rfl

noncomputable def formulaValueProg : PolyTimeFun (BitStr × BitStr × List (BitStr × BitStr)) BitStr :=
  mulReduceProg.comp (fst.pair ((fst.comp snd).pair
    (literalProductProg.comp (fst.pair (snd.comp snd)))))

@[simp] theorem formulaValueProg_apply (p φ : BitStr) (l : List (BitStr × BitStr)) :
    formulaValueProg (p, φ, l) = formulaValue p φ l := rfl

noncomputable def certificateTermProg : PolyTimeFun ((BitStr × BitStr) × BitStr) BitStr :=
  mulReduceProg.comp (snd.pair ((fst.comp fst).pair
    (mulReduceProg.comp (snd.pair ((snd.comp fst).pair
      (xorBitsProg.comp ((oneBitsProg.comp snd).pair (snd.comp fst))))))))

@[simp] theorem certificateTermProg_apply (a : BitStr × BitStr) (p : BitStr) :
    certificateTermProg (a, p) = certificateTerm p a := rfl

noncomputable def certificateValueProg : PolyTimeFun (BitStr × List (BitStr × BitStr)) BitStr :=
  (arithmeticFoldProg false).comp (fst.pair ((zeroBitsProg.comp fst).pair
    ((mapWith certificateTermProg).comp (snd.pair fst))))

@[simp] theorem certificateValueProg_apply (p : BitStr) (l : List (BitStr × BitStr)) :
    certificateValueProg (p, l) = certificateValue p l := rfl

end Programs

/-- Modulus, circuit value, claimed main certificate, literals, and zero terms. -/
abbrev TestInput := BitStr × BitStr × BitStr × List (BitStr × BitStr) × List (BitStr × BitStr)

def checks (a : TestInput) : Bool :=
  decide (a.2.2.1 = formulaValue a.1 a.2.1 a.2.2.2.1) &&
    decide (a.2.2.1 = certificateValue a.1 a.2.2.2.2)

/-- Both raw coefficient-vector equality tests, as one uniform ambient program. -/
noncomputable def checksProg : PolyTimeFun TestInput Bool :=
  let p : PolyTimeFun TestInput BitStr := PolyTimeFun.fst
  let φ := PolyTimeFun.fst.comp PolyTimeFun.snd
  let β := PolyTimeFun.fst.comp (PolyTimeFun.snd.comp PolyTimeFun.snd)
  let lits := PolyTimeFun.fst.comp (PolyTimeFun.snd.comp (PolyTimeFun.snd.comp PolyTimeFun.snd))
  let certs := PolyTimeFun.snd.comp (PolyTimeFun.snd.comp (PolyTimeFun.snd.comp PolyTimeFun.snd))
  let f := ArrayProg.eqBits.comp (β.pair (formulaValueProg.comp (p.pair (φ.pair lits))))
  let c := ArrayProg.eqBits.comp (β.pair (certificateValueProg.comp (p.pair certs)))
  PolyTimeFun.congr (PolyTimeFun.ite f c (PolyTimeFun.const false)) checks (by
    intro a
    change (if decide (a.2.2.1 = formulaValue a.1 a.2.1 a.2.2.2.1) then
      decide (a.2.2.1 = certificateValue a.1 a.2.2.2.2) else false) =
        (decide (a.2.2.1 = formulaValue a.1 a.2.1 a.2.2.2.1) &&
          decide (a.2.2.1 = certificateValue a.1 a.2.2.2.2))
    cases decide (a.2.2.1 = formulaValue a.1 a.2.1 a.2.2.2.1) <;> rfl)

@[simp] theorem checksProg_apply (a : TestInput) : checksProg a = checks a := rfl

end MIPRE.SAT.PcpFieldTests



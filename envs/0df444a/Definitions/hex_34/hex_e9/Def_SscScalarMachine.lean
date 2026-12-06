-- Prove2me | Definitions.hex_34.hex_e9.Def_SscScalarMachine
-- name    : SscScalarMachine
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:26.906914+00:00
-- url     : https://prove2.me/theorems/34e969d9-811b-5f41-ad65-a7320fb05345
-- title:
--   Encoded ring operations on fixed program ports
-- statement:
--   The interface specifies concrete operand and result addresses and protects the settings used by a coefficient ring.

import Definitions.hex_48.hex_16.Def_SscWordProductValue
import Definitions.hex_7c.hex_21.Def_SscRingCode

namespace Ssc.D1.WordRing

open WordCode WordCode.Block WordCode.Resources

inductive Op
  | add | sub | mul
  deriving DecidableEq

def act {A : Type} (ops : RingCode A) : Op→A→A→A
  | .add => ops.add
  | .sub => ops.sub
  | .mul => ops.mul

/-- Fixed entry points and register conventions for arithmetic on encoded coefficients.
The settings, such as a monic modulus, may depend on the input. -/
structure Kernel (v : ℕ) where
  left : Fin v
  right : Fin v
  output : Fin v
  separate : left≠right
  settings : Finset (Fin v)
  leftFree : left∉settings
  rightFree : right∉settings
  code : Op→Block v
  settingsSafe (op : Op) (j : Fin v) : j∈settings → j∉(code op).writes
  time (op : Op) : Poly (code op)
  space (op : Op) : Stable (code op)

def Agrees {v} (S : Finset (Fin v)) (a b : Store v) := ∀ j∈S, a j=b j

def Implements {v A} (K : Kernel v) (params : Store v) (ops : RingCode A) (encode : A→List Bool) : Prop :=
  ∀ op a b (s : Store v), Agrees K.settings s params → s K.left=encode a → s K.right=encode b →
    (K.code op).proc.result s K.output=encode (act ops op a b)

abbrev identityPorts : WordProduct.Layout 11 := Function.Embedding.refl _
abbrev smallPorts := WordProduct.addPorts identityPorts

def basicAdd (sub : Bool) : Block 11 := series [
  assign 0 6,assign 1 7, WordArithmetic.program smallPorts sub,assign 8 4]

theorem basicAddRun (sub : Bool) (s : Store 11) (len : (s 6).length=(s 7).length) :
    (basicAdd sub).proc.result s 8=WordArithmetic.addWord sub (s 6) (s 7) := by
  let a := (assign (1:Fin 11) 7).proc.result ((assign 0 6).proc.result s)
  have left : a (WordArithmetic.sx smallPorts)=s 6 := by
    change a 0=s 6; simp (disch := decide) [a,assign,Function.update_of_ne]
  have right : a (WordArithmetic.sy smallPorts)=s 7 := by
    change a 1=s 7; simp (disch := decide) [a,assign,Function.update_of_ne]
  have val_ := WordArithmetic.addRun smallPorts sub a (by rw [left,right]; exact len)
  rw [left,right] at val_
  let result := (WordArithmetic.program smallPorts sub).proc.result a
  change result 4=_ at val_
  change (assign (8:Fin 11) 4).proc.result result 8=_
  simpa only [assign,Proc.assign_result,Function.update_self] using val_

theorem basicPoly (sub : Bool) : Poly (basicAdd sub) := poly_seq (assign_poly _ _) (poly_seq (assign_poly _ _)
  (poly_seq (WordArithmetic.polynomial _ _) (poly_seq (assign_poly _ _) poly_skip)))
theorem basicStable (sub : Bool) : Stable (basicAdd sub) := growth_seq (assign_stable _ _) (growth_seq (assign_stable _ _)
  (growth_seq (WordArithmetic.stable _ _) (growth_seq (assign_stable _ _) stable_skip)))

def residues : Kernel 11 where
  left := 6
  right := 7
  output := 8
  separate := by decide
  settings := ∅
  leftFree := by simp
  rightFree := by simp
  code := fun op => match op with
    | .add => basicAdd false
    | .sub => basicAdd true
    | .mul => WordProduct.program identityPorts
  settingsSafe := by simp
  time op := by cases op with
                | add => exact basicPoly false
                | sub => exact basicPoly true
                | mul => exact WordProduct.polynomial _
  space op := by cases op with
                 | add => exact basicStable false
                 | sub => exact basicStable true
                 | mul => exact WordProduct.stable _

end Ssc.D1.WordRing



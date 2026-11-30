-- Prove2me | Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
-- name    : APSCounting893_Main_UniformRationalFormulas
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T15:41:23.633346+00:00
-- url     : https://prove2.me/theorems/8d55adf1-3a0f-5fba-a64f-4c35085a1e28
-- title:
--   Uniform constant-free rational formulas and coefficient queries
-- statement:
--   A constant-free rational formula has input gates, the constant one, negation, reciprocal, and finite unbounded sum and product gates. Its value is a rational number, with the total inverse sending zero to zero. Its depth is the greatest number of arithmetic gates along a path.
--
--   A formula family is uniform when one ordinary polynomial-time machine, given the input word and a path of child indices, returns the node type, arity, and input address. Invalid paths have a distinct zero descriptor. Thus the description is uniform even when a gate has exponentially many children.
--
--   Rational values use integer numerators and positive natural-number denominators. The input coefficient-bit language addresses an input word, an input gate, a numerator/sign/denominator part and a bit index. The output language addresses an input word, a part and a bit index. Both formats delimit the input before the other fields.
--
--   These definitions express the bounded-depth rational arithmetic simulation used for the coefficient-access theorem. Arithmetic gates are evaluated with their ordinary rational semantics; uniformity and bit-height bounds are separate hypotheses.
-- source:
--   Andrews–Garg–Schost, Hilbert’s Nullstellensatz is in the Counting Hierarchy, Lemma 6.1 and its proof, Section 6.1, PDF pp. 44–45, https://arxiv.org/pdf/2602.17904. Word-addressed rational arithmetic interface for Agarwal–Hari–Pandey–Shukla submission #893, Theorem 6.4.

import Definitions.hex_0e.hex_67.Def_APSCounting893_Main_CoefficientLanguages
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
set_option autoImplicit false
namespace APSCounting893.Main

abbrev RationalPair := ℤ × ℕ

def RationalPair.value (p : RationalPair) : ℚ := (p.1 : ℚ) / (p.2 : ℚ)
def RationalPair.height (p : RationalPair) : ℕ := max p.1.natAbs p.2

def RationalPair.add (p q : RationalPair) : RationalPair :=
  (p.1*(q.2 : ℤ)+q.1*(p.2 : ℤ),p.2*q.2)
def RationalPair.mul (p q : RationalPair) : RationalPair := (p.1*q.1,p.2*q.2)
def RationalPair.neg (p : RationalPair) : RationalPair := (-p.1,p.2)
def RationalPair.inv (p : RationalPair) : RationalPair :=
  if p.1=0 then (0,1) else (p.1.sign*(p.2 : ℤ),p.1.natAbs)


end APSCounting893.Main
namespace APSCounting893.Main

inductive ConstantFreeRationalFormula (ι : Type) : Type where
  | input (i : ι)
  | one
  | neg (f : ConstantFreeRationalFormula ι)
  | inv (f : ConstantFreeRationalFormula ι)
  | sum (m : ℕ) (f : Fin m → ConstantFreeRationalFormula ι)
  | prod (m : ℕ) (f : Fin m → ConstantFreeRationalFormula ι)

namespace ConstantFreeRationalFormula
variable {ι : Type}

noncomputable def eval (x : ι → ℚ) : ConstantFreeRationalFormula ι → ℚ
  | .input i => x i
  | .one => 1
  | .neg f => -(eval x f)
  | .inv f => (eval x f)⁻¹
  | .sum _ fs => ∑ i,eval x (fs i)
  | .prod _ fs => ∏ i,eval x (fs i)

def depth : ConstantFreeRationalFormula ι → ℕ
  | .input _ | .one => 0
  | .neg f | .inv f => depth f+1
  | .sum _ fs | .prod _ fs => (Finset.univ.sup fun i => depth (fs i))+1

def fanIn : ConstantFreeRationalFormula ι → ℕ
  | .input _ | .one => 0
  | .neg f | .inv f => max 1 (fanIn f)
  | .sum m fs | .prod m fs => max m (Finset.univ.sup fun i => fanIn (fs i))

noncomputable def represent (x : ι → RationalPair) : ConstantFreeRationalFormula ι → RationalPair
  | .input i => x i
  | .one => (1,1)
  | .neg f => (represent x f).neg
  | .inv f => (represent x f).inv
  | .sum m fs => (List.ofFn fun i => represent x (fs i)).foldr RationalPair.add (0,1)
  | .prod m fs => (List.ofFn fun i => represent x (fs i)).foldr RationalPair.mul (1,1)

end ConstantFreeRationalFormula
end APSCounting893.Main
namespace APSCounting893.Main
namespace ConstantFreeRationalFormula

noncomputable def child {ι : Type} : ConstantFreeRationalFormula ι → ℕ → Option (ConstantFreeRationalFormula ι)
  | .input _,_ | .one,_ => none
  | .neg f,j | .inv f,j => if j=0 then some f else none
  | .sum m fs,j | .prod m fs,j => if h : j < m then some (fs ⟨j,h⟩) else none

noncomputable def atPath {ι : Type} (f : ConstantFreeRationalFormula ι) : List ℕ → Option (ConstantFreeRationalFormula ι)
  | [] => some f
  | j::js => (f.child j).bind (fun g => g.atPath js)

/-- Tag, arity, and an input address; invalid paths have tag zero. -/
noncomputable def descriptor : Option (ConstantFreeRationalFormula Word) → ℕ × (ℕ × Word)
  | none => (0,(0,[]))
  | some (.input i) => (1,(0,i))
  | some .one => (2,(0,[]))
  | some (.neg _) => (3,(1,[]))
  | some (.inv _) => (4,(1,[]))
  | some (.sum m _) => (5,(m,[]))
  | some (.prod m _) => (6,(m,[]))

end ConstantFreeRationalFormula

noncomputable def UniformRationalFormulaFamily (f : Word → ConstantFreeRationalFormula Word) : Prop :=
  ∃ describe : Word × List ℕ → ℕ × (ℕ × Word),
    Turing.MultiTapeTM.ComputableInPolyTime describe
      (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encBits (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat))
      (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encNat
        (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encBits)) ∧
    ∀ x path,describe (x,path)=ConstantFreeRationalFormula.descriptor ((f x).atPath path)

def rationalInputBitQuery (x i : Word) (part : CoefficientPart) (q : ℕ) : Word :=
  Turing.MultiTapeTM.frame x++Turing.MultiTapeTM.frame i++part.encode++encodeNat q

noncomputable def RationalInputBitLanguage (v : Word → Word → RationalPair) : Language :=
  fun w => ∃ x i part q,w=rationalInputBitQuery x i part q ∧ representationBit (v x i) part q=true

def rationalOutputBitQuery (x : Word) (part : CoefficientPart) (q : ℕ) : Word :=
  Turing.MultiTapeTM.frame x++part.encode++encodeNat q

noncomputable def RationalOutputBitLanguage (v : Word → RationalPair) : Language :=
  fun w => ∃ x part q,w=rationalOutputBitQuery x part q ∧ representationBit (v x) part q=true

end APSCounting893.Main



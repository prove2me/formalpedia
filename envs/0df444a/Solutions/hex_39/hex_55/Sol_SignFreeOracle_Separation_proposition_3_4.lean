-- Prove2me | solution 1 for SignFreeOracle.Separation.proposition_3_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:31:41.45205+00:00
-- url     : https://prove2.me/submissions/857c96c8-2734-4cb3-b2e3-add8988bba53

import Definitions.hex_23.hex_d0.Def_OAIQWRHT004
import Definitions.hex_71.hex_0e.Def_SignFreeOracle_Separation_Encoding
import Definitions.hex_0f.hex_d7.Def_SignFreeOracle_Separation_StoqMA
import Definitions.hex_35.hex_ce.Def_SignFreeOracle_Separation_Circuit
import Theorems.hex_b8.hex_4b.Thm_SignFreeOracle_OTMKit_otm_of_poly
import Definitions.hex_10.hex_b6.Def_SignFreeOracle_Separation_GPE

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace RationalHitting

namespace TimeBound

theorem growth (p : TimeBound) :
    ∃ C k : ℕ, 0<C ∧ 0<k ∧ ∀ n : ℕ, 1≤n → p.eval n≤C*n^k := by
  induction p with
  | const c =>
    refine ⟨c+1,1,by omega,by omega,?_⟩
    intro n hn
    simp only [eval,pow_one]
    nlinarith only [hn]
  | «variable» => exact ⟨1,1,by omega,by omega,by intro n _; simp [eval]⟩
  | add p q hp hq =>
    obtain ⟨C,k,hC,hk,hp⟩ := hp
    obtain ⟨D,l,hD,hl,hq⟩ := hq
    refine ⟨C+D,k+l,by omega,by omega,?_⟩
    intro n hn
    have hp' := (hp n hn).trans (Nat.mul_le_mul_left C
      (Nat.pow_le_pow_right hn (Nat.le_add_right k l)))
    have hq' := (hq n hn).trans (Nat.mul_le_mul_left D
      (Nat.pow_le_pow_right hn (Nat.le_add_left l k)))
    simpa only [eval,Nat.add_mul] using Nat.add_le_add hp' hq'
  | mul p q hp hq =>
    obtain ⟨C,k,hC,hk,hp⟩ := hp
    obtain ⟨D,l,hD,hl,hq⟩ := hq
    refine ⟨C*D,k+l,Nat.mul_pos hC hD,by omega,?_⟩
    intro n hn
    calc p.eval n*q.eval n ≤ (C*n^k)*(D*n^l) := Nat.mul_le_mul (hp n hn) (hq n hn)
         _ = (C*D)*n^(k+l) := by rw [pow_add]; ac_rfl

end TimeBound
end RationalHitting

namespace RationalHitting.StackLanguage
open Function

attribute [instance] Procedure.finite Procedure.decEq

end RationalHitting.StackLanguage

end OAI
end

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace RationalHitting.StackLanguage
open Function
namespace Feasible
variable {A B C D : Type} {ca : A → List Bool} {cb : B → List Bool}
  {cc : C → List Bool} {cd : D → List Bool} {f : A → B} {g : B → C}

theorem id (ca : A → List Bool) : Feasible ca ca _root_.id := ⟨Procedure.identity ca⟩
theorem const (ca : A → List Bool) (cb : B → List Bool) (b : B) :
    Feasible ca cb (fun _ => b) := ⟨Procedure.const ca cb b⟩
theorem comp (hg : Feasible cb cc g) (hf : Feasible ca cb f) : Feasible ca cc (g ∘ f) := by
  obtain ⟨p⟩ := hf; obtain ⟨q⟩ := hg; exact ⟨q.comp p⟩
theorem pair {f : A → B} {g : A → C} (hf : Feasible ca cb f) (hg : Feasible ca cc g) :
    Feasible ca (pairCode cb cc) (fun a => (f a,g a)) := by
  obtain ⟨p⟩ := hf; obtain ⟨q⟩ := hg; exact ⟨p.pair q⟩
theorem recode {A' B' : Type} (hf : Feasible ca cb f) (ca' : A' → List Bool)
    (cb' : B' → List Bool) (f' : A' → B') (e : A' → A)
    (hi : ∀ a,ca (e a)=ca' a) (ho : ∀ a,cb (f (e a))=cb' (f' a)) : Feasible ca' cb' f' := by
  obtain ⟨p⟩ := hf; exact ⟨p.recode ca' cb' f' e hi ho⟩
theorem of_eq {g : A → B} (hf : Feasible ca cb f) (h : ∀ a,f a=g a) : Feasible ca cb g := by
  have : f=g := funext h
  simpa only [this] using hf

theorem branch {f g : A → B} (hf : Feasible ca cb f) (hg : Feasible ca cb g) :
    Feasible (pairCode boolCode ca) cb (fun a => if a.1 then f a.2 else g a.2) := by
  obtain ⟨p⟩ := hf; obtain ⟨q⟩ := hg; exact ⟨p.branch q⟩
theorem cond {c : A → Bool} {f g : A → B} (hc : Feasible ca boolCode c)
    (hf : Feasible ca cb f) (hg : Feasible ca cb g) :
    Feasible ca cb (fun a => if c a then f a else g a) :=
  (hf.branch hg).comp (hc.pair (id ca))

theorem iterate {f : A → A} (hf : Feasible ca ca f) (Q : TimeBound)
    (hQ : ∀ (n : ℕ) (a : A) (i : ℕ), i≤n →
      (ca (f^[i] a)).length≤Q.eval ((pairCode unaryCode ca (n,a)).length+1)) :
    Feasible (pairCode unaryCode ca) ca (fun a => f^[a.1] a.2) := by
  obtain ⟨p⟩ := hf; exact ⟨p.iterate Q hQ⟩

theorem appendWord : Feasible (pairCode _root_.id _root_.id) _root_.id
    (fun a : List Bool×List Bool => a.1++a.2) := ⟨Procedure.appendWord⟩
theorem reverseWord : Feasible _root_.id _root_.id (List.reverse : List Bool → List Bool) :=
  ⟨Procedure.reverseWord⟩

end Feasible
end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function

namespace Feasible

theorem binaryAdd : Feasible (pairCode Nat.bits Nat.bits) Nat.bits (fun a => a.1+a.2) :=
  ⟨Procedure.binaryAdd⟩
theorem binaryMul : Feasible (pairCode Nat.bits Nat.bits) Nat.bits (fun a => a.1*a.2) :=
  ⟨Procedure.binaryMul⟩

theorem unaryAdd : Feasible (pairCode unaryCode unaryCode) unaryCode (fun a => a.1+a.2) := by
  exact appendWord.recode _ _ _ (fun a => (unaryCode a.1,unaryCode a.2))
    (by intro a; rfl) (by intro a; simp only [unaryCode,id_eq,List.replicate_append_replicate])

end Feasible
end RationalHitting.StackLanguage

end OAI
end

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace RationalHitting.StackLanguage
open Function

namespace Feasible
variable {A B : Type} {ca : A → List Bool} {cb : B → List Bool}

theorem listCons (ca : A → List Bool) :
    Feasible (pairCode ca (listCode ca)) (listCode ca) (fun a => a.1::a.2) :=
  (id (pairCode ca (listCode ca))).recode _ _ _ _root_.id (by intro a; rfl) (by intro a; rfl)

theorem listSingleton (ca : A → List Bool) : Feasible ca (listCode ca) (fun a => [a]) :=
  (listCons ca).comp ((id ca).pair (const ca (listCode ca) []))

theorem listAppend (ca : A → List Bool) :
    Feasible (pairCode (listCode ca) (listCode ca)) (listCode ca) (fun a => a.1++a.2) :=
  appendWord.recode _ _ _ (fun a => (listCode ca a.1,listCode ca a.2))
    (by intro a; rfl) (by intro a; exact (listCode_append ca a.1 a.2).symm)

end Feasible
end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function

namespace Feasible

theorem unarySucc : Feasible unaryCode unaryCode Nat.succ := by
  exact (unaryAdd.comp ((id unaryCode).pair (const unaryCode unaryCode 1))).of_eq
    (by intro n; rfl)

end Feasible

lemma tableStep_iterate_fields {A B : Type} (f : A × ℕ → B) (a : A × (ℕ × List B)) (j : ℕ) :
    ((tableStep f)^[j] a).1 = a.1 ∧ ((tableStep f)^[j] a).2.1 = a.2.1+j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iterate_succ_apply']
    simp [tableStep,ih.1,ih.2,Nat.add_assoc]

lemma tableStep_iterate_size {A B : Type} {ca : A → List Bool} {cb : B → List Bool}
    {f : A × ℕ → B} (p : Procedure (pairCode ca unaryCode) cb f)
    (n : ℕ) (a : A × (ℕ × List B)) (j : ℕ) (hj : j≤n) :
    (tableStateCode ca cb ((tableStep f)^[j] a)).length ≤
      (TimeBound.variable*(2*p.bound+4)).eval
        ((pairCode unaryCode (tableStateCode ca cb) (n,a)).length+1) := by
  let N := (pairCode unaryCode (tableStateCode ca cb) (n,a)).length+1
  let P := p.bound.eval N
  have hN : N = 2*n+2*(ca a.1).length+2*a.2.1+(listCode cb a.2.2).length+4 := by
    dsimp [N]
    simp only [pairCode_length,unaryCode_length,tableStateCode_length]
    omega
  have hb : ∀ j≤n, (tableStateCode ca cb ((tableStep f)^[j] a)).length ≤
      (tableStateCode ca cb a).length+j*(2*P+3) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have ih := ih (by omega)
      have hh := tableStep_iterate_fields f a j
      have hf : (cb (f (((tableStep f)^[j] a).1,((tableStep f)^[j] a).2.1))).length≤P := by
        refine (p.size _).trans (p.bound.monotone ?_)
        simp only [pairCode_length,unaryCode_length,hh.1,hh.2]
        omega
      rw [iterate_succ_apply']
      simp only [tableStateCode_length,tableStep,listCode_append,
        listCode_singleton,List.length_append,codeWord_length] at *
      linarith only [ih,hf]
  have hb' := hb j hj
  have hbase : (tableStateCode ca cb a).length≤N := by
    rw [tableStateCode_length,hN]; omega
  have hjN : j≤N := by omega
  change _ ≤ N*(2*P+4)
  linarith only [hb',hbase,Nat.mul_le_mul_right (2*P+3) hjN]

lemma tableStep_iterate_start {A B : Type} (f : A × ℕ → B) (a : A) (n : ℕ) :
    (tableStep f)^[n] (a,0,[]) = (a,n,(List.range n).map (fun i => f (a,i))) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',ih]
    simp [tableStep,List.range_succ]

namespace Feasible
variable {A B : Type} {ca : A → List Bool} {cb : B → List Bool} {f : A × ℕ → B}

theorem tableStep (hf : Feasible (pairCode ca unaryCode) cb f) :
    Feasible (tableStateCode ca cb) (tableStateCode ca cb) (StackLanguage.tableStep f) := by
  have ha := fst ca (pairCode unaryCode (listCode cb))
  have hr := snd ca (pairCode unaryCode (listCode cb))
  have hi := (fst unaryCode (listCode cb)).comp hr
  have hl := (snd unaryCode (listCode cb)).comp hr
  have hv := hf.comp (ha.pair hi)
  exact (ha.pair ((unarySucc.comp hi).pair
    ((listAppend cb).comp (hl.pair ((listSingleton cb).comp hv))))).of_eq (by intro a; rfl)

theorem tabulate (hf : Feasible (pairCode ca unaryCode) cb f) :
    Feasible (pairCode unaryCode ca) (listCode cb)
      (fun a => (List.range a.1).map (fun i => f (a.2,i))) := by
  obtain ⟨p⟩ := hf
  have ht := tableStep (show Feasible (pairCode ca unaryCode) cb f from ⟨p⟩)
  have hi := ht.iterate (TimeBound.variable*(2*p.bound+4)) (tableStep_iterate_size p)
  have ha := snd unaryCode ca
  have hn := fst unaryCode ca
  have hinit := ha.pair ((const (pairCode unaryCode ca) unaryCode 0).pair
    (const (pairCode unaryCode ca) (listCode cb) []))
  have he := hi.comp (hn.pair hinit)
  have ho := ((snd unaryCode (listCode cb)).comp (snd ca (pairCode unaryCode (listCode cb)))).comp he
  exact ho.of_eq (by intro a; simp only [comp_apply,tableStep_iterate_start])

end Feasible
end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage

export Coding (code)

namespace Poly
open Function
variable {A B C D : Type} [Coding A] [Coding B] [Coding C] [Coding D]

@[fun_prop] theorem id : Poly (fun a : A => a) := Feasible.id code
@[fun_prop] theorem const (b : B) : Poly (fun _ : A => b) := Feasible.const code code b
@[fun_prop] theorem comp {f : A → B} {g : B → C} (hg : Poly g) (hf : Poly f) :
    Poly (fun a => g (f a)) := Feasible.comp hg hf
@[fun_prop] theorem pair {f : A → B} {g : A → C} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => (f a,g a)) := Feasible.pair hf hg
@[fun_prop] theorem subtypeVal (P : A → Prop) : Poly (Subtype.val : {a // P a} → A) :=
  (Feasible.id (code : A → List Bool)).recode _ _ _ Subtype.val (by intro a; rfl) (by intro a; rfl)

theorem subtypeMk {f : A → B} {P : B → Prop} (hf : Poly f) (h : ∀ a,P (f a)) :
    Poly (fun a => (⟨f a,h a⟩ : {b // P b})) :=
  hf.recode _ _ _ _root_.id (by intro a; rfl) (by intro a; rfl)

theorem of_eq {f g : A → B} (hf : Poly f) (h : ∀ a,f a=g a) : Poly g :=
  Feasible.of_eq hf h

@[fun_prop] theorem cond {c : A → Bool} {f g : A → B} (hc : Poly c)
    (hf : Poly f) (hg : Poly g) : Poly (fun a => if c a then f a else g a) :=
  Feasible.cond hc hf hg

@[fun_prop] theorem natAdd : Poly (fun a : ℕ×ℕ => a.1+a.2) := Feasible.binaryAdd
@[fun_prop] theorem natMul : Poly (fun a : ℕ×ℕ => a.1*a.2) := Feasible.binaryMul

@[fun_prop] theorem unarySucc : Poly (fun a : Unary => Unary.mk (a.val+1)) :=
  Feasible.unarySucc.recode _ _ _ Unary.val (by intro a; rfl) (by intro a; rfl)
@[fun_prop] theorem unaryAdd : Poly (fun a : Unary×Unary => Unary.mk (a.1.val+a.2.val)) :=
  Feasible.unaryAdd.recode _ _ _ (fun a => (a.1.val,a.2.val)) (by intro a; rfl) (by intro a; rfl)

@[fun_prop] theorem listCons : Poly (fun a : A×List A => a.1::a.2) := Feasible.listCons code
@[fun_prop] theorem listSingleton : Poly (fun a : A => [a]) := Feasible.listSingleton code
@[fun_prop] theorem listAppend : Poly (fun a : List A×List A => a.1++a.2) := Feasible.listAppend code
@[fun_prop] theorem wordAppend : Poly (fun a : BitWord×BitWord => BitWord.mk (a.1.val++a.2.val)) :=
  Feasible.appendWord.recode _ _ _ (fun a => (a.1.val,a.2.val)) (by intro a; rfl) (by intro a; rfl)

theorem tabulate {f : A×Unary → B} (hf : Poly f) :
    Poly (fun a : Unary×A => (List.range a.1.val).map (fun i => f (a.2,⟨i⟩))) := by
  have h := hf.recode (pairCode (code : A→List Bool) unaryCode) code
    (fun a : A×ℕ => f (a.1,⟨a.2⟩)) (fun a => (a.1,Unary.mk a.2))
    (by intro a; rfl) (by intro a; rfl)
  exact h.tabulate.recode _ _ _ (fun a => (a.1.val,a.2)) (by intro a; rfl) (by intro a; rfl)

end Poly
end RationalHitting.StackLanguage

end OAI
end

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace RationalHitting.StackLanguage
open Function

namespace Feasible
variable {A : Type} (ca : A → List Bool)

theorem listUncons (z : A) : Feasible (listCode ca) (pairCode ca (listCode ca))
    (fun a => (a.headD z,a.tail)) := by
  refine (show Feasible _root_.id _root_.id _ from ⟨Procedure.padEmpty (codeWord (ca z))⟩).recode
    _ _ _ (listCode ca) (by intro a; rfl) ?_
  intro a
  cases a with
  | nil => simp [pairCode]
  | cons b a =>
    have hne : codeWord (ca b)++listCode ca a≠[] := by
      intro h
      have := congrArg List.length h
      simp at this
    simp [pairCode,hne]

theorem listTail (z : A) : Feasible (listCode ca) (listCode ca) List.tail :=
  (snd ca (listCode ca)).comp (listUncons ca z)

theorem listHeadD (z : A) : Feasible (listCode ca) ca (fun a => a.headD z) :=
  (fst ca (listCode ca)).comp (listUncons ca z)

end Feasible

lemma listCode_tail_le {A : Type} (ca : A → List Bool) (a : List A) :
    (listCode ca a.tail).length≤(listCode ca a).length := by
  cases a <;> simp

lemma listCode_iterate_tail_le {A : Type} (ca : A → List Bool) (a : List A) (n : ℕ) :
    (listCode ca (List.tail^[n] a)).length≤(listCode ca a).length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply']
    exact (listCode_tail_le ca _).trans ih

namespace Poly
variable {A : Type} [Coding A]

@[fun_prop] theorem listTail [Inhabited A] : Poly (List.tail : List A → List A) :=
  Feasible.listTail code default
@[fun_prop] theorem listHeadD (z : A) : Poly (fun a : List A => a.headD z) :=
  Feasible.listHeadD code z

theorem iterate {f : A → A} (hf : Poly f) (Q : TimeBound)
    (hQ : ∀ (n : ℕ) (a : A) (i : ℕ), i≤n →
      (code (f^[i] a)).length≤Q.eval ((pairCode unaryCode code (n,a)).length+1)) :
    Poly (fun a : Unary×A => f^[a.1.val] a.2) :=
  (Feasible.iterate hf Q hQ).recode _ _ _ (fun a => (a.1.val,a.2))
    (by intro a; rfl) (by intro a; rfl)

theorem listDrop [Inhabited A] : Poly (fun a : Unary×List A => a.2.drop a.1.val) := by
  have hh := (listTail (A:=A)).iterate TimeBound.variable (by
    intro n a i hi
    have h := listCode_iterate_tail_le (code : A → List Bool) a i
    simp only [TimeBound.eval_variable,pairCode_length,unaryCode_length]
    change (listCode code (List.tail^[i] a)).length≤_ at ⊢
    change _≤2*n+1+(listCode code a).length+1
    omega)
  refine hh.of_eq ?_
  intro a
  exact List.tail_iterate _ _

theorem listGetD [Inhabited A] (z : A) :
    Poly (fun a : Unary×List A => (a.2.drop a.1.val).headD z) :=
  (listHeadD z).comp listDrop

end Poly
end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function

namespace Poly

@[fun_prop] theorem listLength {A : Type} [Coding A] : Poly (fun a : List A => Unary.mk a.length) :=
  (show Feasible (listCode code) unaryCode List.length from ⟨Procedure.listLength code⟩).recode
    _ _ _ _root_.id (by intro a; rfl) (by intro a; rfl)

end Poly
end RationalHitting.StackLanguage

end OAI
end

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace RationalHitting.StackLanguage
open Function

namespace Poly

@[fun_prop] theorem natDifference : Poly (fun a : ℕ×ℕ => (a.1:ℤ)-(a.2:ℤ)) := by
  have h := Feasible.pair natLt natDifferenceAbs
  refine h.recode _ _ _ _root_.id (by intro a;rfl) ?_
  intro a
  change pairCode boolCode Nat.bits (decide (a.1<a.2),_) = intCode _
  have hsign : decide (a.1<a.2)=decide ((a.1:ℤ)-(a.2:ℤ)<0) := by
    simp only [sub_neg, Int.ofNat_lt]
  simp only [intCode,hsign, id_eq]

@[fun_prop] theorem intSign : Poly (fun a : ℤ => decide (a<0)) :=
  (Feasible.fst boolCode Nat.bits).recode _ _ _ (fun a : ℤ => (decide (a<0),a.natAbs))
    (by intro a;rfl) (by intro a;rfl)
@[fun_prop] theorem intAbs : Poly (Int.natAbs : ℤ → ℕ) :=
  (Feasible.snd boolCode Nat.bits).recode _ _ _ (fun a : ℤ => (decide (a<0),a.natAbs))
    (by intro a;rfl) (by intro a;rfl)

end Poly
end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage

lemma int_decompose (z : ℤ) : (positivePart z : ℤ)-(negativePart z : ℤ)=z := by
  by_cases h : z<0
  · simp [positivePart,negativePart,h,abs_of_neg h]
  · simp [positivePart,negativePart,h,abs_of_nonneg (by omega : 0≤z)]

namespace Poly

@[fun_prop] theorem positivePart_poly : Poly StackLanguage.positivePart := by
  unfold StackLanguage.positivePart
  fun_prop
@[fun_prop] theorem negativePart_poly : Poly StackLanguage.negativePart := by
  unfold StackLanguage.negativePart
  fun_prop

@[fun_prop] theorem natCastInt : Poly (fun a : ℕ => (a : ℤ)) := by
  have h := natDifference.comp (show Poly (fun a : ℕ => (a,0)) by fun_prop)
  exact h.of_eq (by intro a;simp)
@[fun_prop] theorem intNeg : Poly (fun a : ℤ => -a) := by
  have h := natDifference.comp (show Poly (fun a : ℤ => (negativePart a,positivePart a)) by fun_prop)
  exact h.of_eq (by intro a; have hh := int_decompose a;omega)
@[fun_prop] theorem intAdd : Poly (fun a : ℤ×ℤ => a.1+a.2) := by
  have h := natDifference.comp (show Poly (fun a : ℤ×ℤ =>
      (positivePart a.1+positivePart a.2,negativePart a.1+negativePart a.2)) by fun_prop)
  exact h.of_eq (by intro a;push_cast; have h1 := int_decompose a.1;have h2 := int_decompose a.2;omega)
@[fun_prop] theorem intMul : Poly (fun a : ℤ×ℤ => a.1*a.2) := by
  have h := natDifference.comp (show Poly (fun a : ℤ×ℤ =>
      (positivePart a.1*positivePart a.2+negativePart a.1*negativePart a.2,
      positivePart a.1*negativePart a.2+negativePart a.1*positivePart a.2)) by fun_prop)
  refine h.of_eq ?_
  intro a
  push_cast
  conv_rhs => rw [← int_decompose a.1,← int_decompose a.2]
  ring

@[fun_prop] theorem natZero : Poly (fun a : ℕ => decide (a=0)) := by
  refine (show Feasible _root_.id boolCode _ from ⟨Procedure.wordEmpty⟩).recode
    _ _ _ Nat.bits (by intro a;rfl) ?_
  intro a
  change boolCode a.bits.isEmpty = boolCode (decide (a=0))
  by_cases h : a=0
  · simp [h]
  · have hh : a.bits≠[] := by
      intro e
      have he := congrArg wordValue e
      simp only [wordValue_bits,wordValue] at he
      exact h he
    cases he : a.bits with
    | nil => exact (hh he).elim
    | cons b w => simp [show a≠0 from h]

@[fun_prop] theorem intZero : Poly (fun a : ℤ => decide (a=0)) := by
  have h := natZero.comp intAbs
  exact h.of_eq (by intro a;simp)

@[fun_prop] theorem boolNot : Poly Bool.not := by
  have h : Poly (fun a : Bool => if a then false else true) := by fun_prop
  exact h.of_eq (by intro a;cases a <;> rfl)
@[fun_prop] theorem boolAnd : Poly (fun a : Bool×Bool => a.1 && a.2) := by
  have h : Poly (fun a : Bool×Bool => if a.1 then a.2 else false) := by fun_prop
  exact h.of_eq (by intro a;cases a.1 <;> rfl)

end Poly
end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function

lemma succ_iterate (a n : ℕ) : Nat.succ^[n] a=a+n := by
  induction n with
  | zero => simp
  | succ n ih => simp [iterate_succ_apply',ih,Nat.add_assoc]

lemma bits_length_le (n : ℕ) : n.bits.length≤n := by
  rw [Nat.size_eq_bits_len]
  exact Nat.size_le.mpr (Nat.lt_two_pow_self (n:=n))

namespace Poly
@[fun_prop] theorem unaryToNat : Poly (Unary.val : Unary → ℕ) := by
  have hs : Poly Nat.succ := by
    exact (natAdd.comp (show Poly (fun a : ℕ => (a,1)) by fun_prop)).of_eq (by intro a;rfl)
  have hh := hs.iterate (2*TimeBound.variable) (by
    intro n a i hi
    simp only [succ_iterate,nat_code_length,TimeBound.eval_mul,TimeBound.eval_numeral,
      TimeBound.eval_variable,pairCode_length,unaryCode_length]
    have h := add_bits_length a i
    have h' := bits_length_le i
    omega)
  have ht := hh.comp (show Poly (fun a : Unary => (a,(0:ℕ))) by fun_prop)
  exact ht.of_eq (by intro a;simp [succ_iterate])

@[fun_prop] theorem unaryPred : Poly (fun a : Unary => Unary.mk (a.val-1)) :=
  (show Feasible unaryCode unaryCode Nat.pred from ⟨Procedure.unaryPred⟩).recode
    _ _ _ Unary.val (by intro a;rfl) (by intro a;rfl)

@[fun_prop] theorem unaryZero : Poly (fun a : Unary => decide (a.val=0)) := by
  exact natZero.comp unaryToNat

@[fun_prop] theorem unaryLt : Poly (fun a : Unary×Unary => decide (a.1.val<a.2.val)) := by
  exact natLt.comp (show Poly (fun a : Unary×Unary => (a.1.val,a.2.val)) by fun_prop)

@[fun_prop] theorem unaryLe : Poly (fun a : Unary×Unary => decide (a.1.val≤a.2.val)) := by
  have hh := boolNot.comp (unaryLt.comp (show Poly (fun a : Unary×Unary => (a.2,a.1)) by fun_prop))
  exact hh.of_eq (by
    intro a
    by_cases h : a.1.val≤a.2.val
    · simp [h,show ¬a.2.val<a.1.val by omega]
    · simp [h,show a.2.val<a.1.val by omega])

@[fun_prop] theorem unaryEq : Poly (fun a : Unary×Unary => decide (a.1.val=a.2.val)) := by
  have hh := boolAnd.comp (unaryLe.pair
    (unaryLe.comp (show Poly (fun a : Unary×Unary => (a.2,a.1)) by fun_prop)))
  exact hh.of_eq (by intro a;by_cases h : a.1.val=a.2.val <;> simp_all;omega)

lemma unaryPred_iterate (a : Unary) (n : ℕ) :
    (fun a : Unary => Unary.mk (a.val-1))^[n] a=Unary.mk (a.val-n) := by
  induction n with
  | zero => cases a;rfl
  | succ n ih => simp [iterate_succ_apply',ih,Nat.sub_sub ]

@[fun_prop] theorem unarySub : Poly (fun a : Unary×Unary => Unary.mk (a.1.val-a.2.val)) := by
  have hh := unaryPred.iterate TimeBound.variable (by
    intro n a i hi
    simp only [unaryPred_iterate,unary_code_length,TimeBound.eval_variable,pairCode_length,
      unaryCode_length]
    omega)
  have ht := hh.comp (show Poly (fun a : Unary×Unary => (a.2,a.1)) by fun_prop)
  exact ht.of_eq (by intro a;exact unaryPred_iterate _ _)

end Poly
end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function

lemma int_add_bits_le (a b : ℤ) : (a+b).natAbs.bits.length≤a.natAbs.bits.length+b.natAbs.bits.length :=
  (nat_bits_mono (Int.natAbs_add_le a b)).trans (add_bits_length a.natAbs b.natAbs)

lemma int_mul_bits_le (a b : ℤ) : (a*b).natAbs.bits.length≤a.natAbs.bits.length+b.natAbs.bits.length := by
  simpa only [Int.natAbs_mul, wordValue_bits] using product_bits_length a.natAbs.bits b.natAbs.bits

lemma powerStep_iterate (a : ℤ×ℤ) (n : ℕ) :
    (fun a : ℤ×ℤ => (a.1,a.2*a.1))^[n] a=(a.1,a.2*a.1^n) := by
  induction n with
  | zero => simp
  | succ n ih => simp [iterate_succ_apply',ih,pow_succ,mul_assoc]

lemma int_pow_bits_le (a : ℤ) (n : ℕ) : (a^n).natAbs.bits.length≤1+n*a.natAbs.bits.length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have hh := int_mul_bits_le (a^n) a
    linarith only [ih,hh]

namespace Poly

@[fun_prop] theorem intPow : Poly (fun a : ℤ×Unary => a.1^a.2.val) := by
  have hs : Poly (fun a : ℤ×ℤ => (a.1,a.2*a.1)) := by fun_prop
  have ht := hs.iterate (10*(TimeBound.variable+1)^2) (by
    intro n a i hi
    simp only [powerStep_iterate,prod_code_length,int_code_length,TimeBound.eval_mul,
      TimeBound.eval_numeral,TimeBound.eval_pow,TimeBound.eval_add,TimeBound.eval_variable,
      pairCode_length,unaryCode_length]
    have hh := int_mul_bits_le a.2 (a.1^i)
    have hp := int_pow_bits_le a.1 i
    have hin := Nat.mul_le_mul_right a.1.natAbs.bits.length hi
    nlinarith only [hh,hp,hin,Nat.zero_le (a.1.natAbs.bits.length^2),
      Nat.zero_le (a.2.natAbs.bits.length^2),Nat.zero_le (n^2)])
  have hm := (show Poly (Prod.snd : ℤ×ℤ → ℤ) from snd).comp
    (ht.comp (show Poly (fun a : ℤ×Unary => (a.2,(a.1,(1:ℤ)))) by fun_prop))
  exact hm.of_eq (by intro a;simp [powerStep_iterate])

end Poly
end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function

lemma sumStep_code_le (a : List ℤ×ℤ) : (code (sumStep a)).length≤(code a).length := by
  rcases a with ⟨l,z⟩
  cases l with
  | nil => simp [sumStep]
  | cons x l =>
    have hh := int_add_bits_le z x
    simp only [sumStep,List.tail_cons,List.headD_cons,prod_code_length,int_code_length]
    change 2*(listCode code l).length+1+(z+x).natAbs.bits.length+3≤
      2*(listCode code (x::l)).length+1+z.natAbs.bits.length+3
    simp only [listCode_cons,List.length_append,codeWord_length,int_code_length]
    omega

lemma sumStep_code_iterate_le (a : List ℤ×ℤ) (n : ℕ) :
    (code (sumStep^[n] a)).length≤(code a).length := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply']; exact (sumStep_code_le _).trans ih

lemma sumStep_iterate_length (l : List ℤ) (z : ℤ) :
    sumStep^[l.length] (l,z)=([],z+l.sum) := by
  induction l generalizing z with
  | nil => simp
  | cons x l ih =>
    rw [List.length_cons,iterate_succ_apply]
    simp only [sumStep,List.tail_cons,List.headD_cons,ih,List.sum_cons]
    simp [add_assoc]

namespace Poly
@[fun_prop] theorem listSum : Poly (List.sum : List ℤ → ℤ) := by
  have hs : Poly sumStep := by unfold sumStep; fun_prop
  have ht := hs.iterate TimeBound.variable (by
    intro n a i hi
    have hh := sumStep_code_iterate_le a i
    simp only [TimeBound.eval_variable,pairCode_length,unaryCode_length]
    omega)
  have hm := (show Poly (Prod.snd : List ℤ×ℤ → ℤ) from snd).comp
    (ht.comp (show Poly (fun a : List ℤ => (Unary.mk a.length,(a,(0:ℤ)))) by fun_prop))
  exact hm.of_eq (by intro a;simp [sumStep_iterate_length])

end Poly
end RationalHitting.StackLanguage

end OAI
end
section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace RationalHitting.StackLanguage
open Function

lemma unaryMulStep_iterate (a : Unary×Unary) (n : ℕ) :
    (fun a : Unary×Unary => (a.1,Unary.mk (a.2.val+a.1.val)))^[n] a=
      (a.1,Unary.mk (a.2.val+n*a.1.val)) := by
  induction n with
  | zero => cases a; cases ‹Unary› ; simp
  | succ n ih => simp only [iterate_succ_apply',ih];congr 2;simp [Nat.succ_mul,Nat.add_assoc]

namespace Poly
@[fun_prop] theorem unaryMul : Poly (fun a : Unary×Unary => Unary.mk (a.1.val*a.2.val)) := by
  have hs : Poly (fun a : Unary×Unary => (a.1,Unary.mk (a.2.val+a.1.val))) :=
    (show Poly (Prod.fst : Unary×Unary → Unary) from fst).pair
      (unaryAdd.comp (show Poly (fun a : Unary×Unary => (a.2,a.1)) by fun_prop))
  have ht := hs.iterate (10*(TimeBound.variable+1)^2) (by
    intro n a i hi
    simp only [unaryMulStep_iterate,prod_code_length,unary_code_length,TimeBound.eval_mul,
      TimeBound.eval_numeral,TimeBound.eval_pow,TimeBound.eval_add,TimeBound.eval_variable,
      pairCode_length,unaryCode_length]
    have hin := Nat.mul_le_mul_right a.1.val hi
    nlinarith only [hin,Nat.zero_le (a.1.val^2),Nat.zero_le (a.2.val^2),Nat.zero_le (n^2)])
  have hm := (show Poly (Prod.snd : Unary×Unary → Unary) from snd).comp
    (ht.comp (show Poly (fun a : Unary×Unary => (a.2,(a.1,(⟨0⟩:Unary)))) by fun_prop))
  exact hm.of_eq (by intro a;simp [unaryMulStep_iterate,Nat.mul_comm])

theorem unaryPow (k : ℕ) : Poly (fun a : Unary => Unary.mk (a.val^k)) := by
  induction k with
  | zero => simpa using (const (A:=Unary) (Unary.mk 1))
  | succ k ih =>
    exact (unaryMul.comp (ih.pair (show Poly (fun a : Unary => a) from id))).of_eq
      (by intro a;simp [pow_succ])

end Poly
end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function

lemma divStep_size (a : DivState) : (code (divStep a)).length≤(code a).length+3 := by
  unfold divStep
  split_ifs <;> simp only [prod_code_length,unary_code_length] <;> omega

lemma divStep_iterate_size (a : DivState) (n : ℕ) :
    (code (divStep^[n] a)).length≤(code a).length+3*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply']
    have hh:=divStep_size (divStep^[n] a)
    omega

lemma divStep_expected (d n : ℕ) :
    divStep (⟨d⟩,(⟨n/d⟩,⟨n%d⟩))=(⟨d⟩,(⟨(n+1)/d⟩,⟨(n+1)%d⟩)) := by
  by_cases hd : d=0
  · subst d;simp [divStep]
  have hp : 0<d := by omega
  have hr := Nat.mod_lt n hp
  have he := Nat.div_add_mod n d
  by_cases h : d≤n%d+1
  · have hb : n%d+1=d := by omega
    have hn : n+1=d*(n/d+1) := by linarith only [he,hb]
    have hq : (n+1)/d=n/d+1 := Nat.div_eq_of_eq_mul_right hp hn
    have hm : (n+1)%d=0 := by rw [hn,Nat.mul_mod_right]
    simp [divStep,hp,hq,hm,hb]
  · have hb : n%d+1<d := by omega
    have hq : (n+1)/d=n/d := Nat.div_eq_of_lt_le (by simpa [Nat.mul_comm] using (show d*(n/d)≤n+1 by omega)) (by linarith only [he,hb])
    have hm : (n+1)%d=n%d+1 := by
      have hh := Nat.div_add_mod (n+1) d
      rw [hq] at hh
      omega
    simp [divStep,h,hq,hm]

lemma divStep_iterate (d : Unary) (n : ℕ) :
    divStep^[n] (d,(⟨0⟩,⟨0⟩))=(d,(⟨n/d.val⟩,⟨n%d.val⟩)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply',ih]
    exact divStep_expected d.val n

namespace Poly
@[fun_prop] theorem divStep_poly : Poly divStep := by
  have hc : Poly (fun a : DivState => decide (0<a.1.val ∧ a.1.val≤a.2.2.val+1)) := by
    have hz := boolNot.comp (unaryZero.comp (show Poly (Prod.fst : DivState → Unary) from fst))
    have hle := unaryLe.comp ((show Poly (Prod.fst : DivState → Unary) from fst).pair
      (unarySucc.comp (show Poly (fun a : DivState => a.2.2) by fun_prop)))
    exact (boolAnd.comp (hz.pair hle)).of_eq (by intro a;simp [Nat.pos_iff_ne_zero])
  have hy : Poly (fun a : DivState => ((⟨a.2.1.val+1⟩:Unary),(⟨a.2.2.val+1-a.1.val⟩:Unary))) :=
    (unarySucc.comp (show Poly (fun a : DivState => a.2.1) by fun_prop)).pair
      (unarySub.comp ((unarySucc.comp (show Poly (fun a : DivState => a.2.2) by fun_prop)).pair
        (show Poly (Prod.fst : DivState → Unary) from fst)))
  have hn : Poly (fun a : DivState => (a.2.1,(⟨a.2.2.val+1⟩:Unary))) :=
    (show Poly (fun a : DivState => a.2.1) by fun_prop).pair
      (unarySucc.comp (show Poly (fun a : DivState => a.2.2) by fun_prop))
  exact ((show Poly (Prod.fst : DivState → Unary) from fst).pair (hc.cond hy hn)).of_eq
    (by intro a;simp [divStep])

@[fun_prop] theorem unaryDivMod : Poly (fun a : Unary×Unary => ((⟨a.1.val/a.2.val⟩:Unary),(⟨a.1.val%a.2.val⟩:Unary))) := by
  have hh := divStep_poly.iterate (4*TimeBound.variable) (by
    intro n a i hi
    have h:=divStep_iterate_size a i
    simp only [TimeBound.eval_mul,TimeBound.eval_numeral,TimeBound.eval_variable,pairCode_length,unaryCode_length]
    omega)
  have ho := (show Poly (Prod.snd : DivState → Unary×Unary) from snd).comp
    (hh.comp (show Poly (fun a : Unary×Unary => (a.1,(a.2,((⟨0⟩:Unary),(⟨0⟩:Unary))))) by fun_prop))
  exact ho.of_eq (by intro a;simp [divStep_iterate])

@[fun_prop] theorem unaryDiv : Poly (fun a : Unary×Unary => Unary.mk (a.1.val/a.2.val)) := fst.comp unaryDivMod
@[fun_prop] theorem unaryMod : Poly (fun a : Unary×Unary => Unary.mk (a.1.val%a.2.val)) := snd.comp unaryDivMod
end Poly
end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage

namespace Poly
@[fun_prop] theorem bitLength : Poly (fun a : BitWord => Unary.mk a.val.length) :=
  (show Feasible _root_.id unaryCode List.length from ⟨Procedure.wordLength⟩).recode
    _ _ _ BitWord.val (by intro a;rfl) (by intro a;rfl)

@[fun_prop] theorem natBitLength : Poly (fun a : ℕ => Unary.mk a.bits.length) :=
  (show Feasible _root_.id unaryCode List.length from ⟨Procedure.wordLength⟩).recode
    _ _ _ Nat.bits (by intro a;rfl) (by intro a;rfl)

@[fun_prop] theorem natSize : Poly (fun a : ℕ => Unary.mk a.size) :=
  natBitLength.of_eq (fun a => congrArg Unary.mk (Nat.size_eq_bits_len a))
end Poly
end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function

lemma doubleBelow_iterate_bound (t v k : ℕ) : (doubleBelow t)^[k] v≤ max v (2*t) := by
  induction k with
  | zero => exact le_max_left _ _
  | succ k ih =>
    rw [iterate_succ_apply']
    change (if (doubleBelow t)^[k] v≤t then (doubleBelow t)^[k] v+(doubleBelow t)^[k] v
      else (doubleBelow t)^[k] v)≤ max v (2*t)
    split_ifs with h
    · exact (show (doubleBelow t)^[k] v+(doubleBelow t)^[k] v≤2*t by omega).trans (le_max_right _ _)
    · exact ih

lemma doubleState_iterate (a : Unary×Unary) (k : ℕ) :
    doubleState^[k] a=(a.1,⟨(doubleBelow a.1.val)^[k] a.2.val⟩) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [iterate_succ_apply',ih,doubleState]

lemma doubleBelow_iterate_pow (t k : ℕ) (hk : k≤t.size) :
    (doubleBelow t)^[k] 1=2^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply',ih (by omega)]
    have h : 2^k≤t := by
      by_contra hh
      have hs := Nat.size_le.mpr (show t<2^k by omega)
      omega
    simp [doubleBelow,h,pow_succ,Nat.mul_two]

lemma nat_size_log {t : ℕ} (ht : 0<t) : t.size=Nat.log 2 t+1 := by
  have hle := Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide : 1<2) t)
  have hpow := Nat.pow_log_le_self 2 ht.ne'
  have hlo : Nat.log 2 t<t.size := by
    by_contra hh
    have h := Nat.size_le.mp (show t.size≤Nat.log 2 t by omega)
    omega
  omega

namespace Poly
@[fun_prop] theorem doubleState_poly : Poly doubleState := by
  have hc := unaryLe.comp (show Poly (fun a : Unary×Unary => (a.2,a.1)) by fun_prop)
  have hs := unaryAdd.comp (show Poly (fun a : Unary×Unary => (a.2,a.2)) by fun_prop)
  exact ((show Poly (Prod.fst : Unary×Unary → Unary) from fst).pair
    (hc.cond hs (show Poly (Prod.snd : Unary×Unary → Unary) from snd))).of_eq
      (by intro a;simp [doubleState,doubleBelow];split_ifs <;> rfl)

@[fun_prop] theorem unaryNextPower : Poly (fun a : Unary => Unary.mk (2^a.val.size)) := by
  have hh := doubleState_poly.iterate (2*TimeBound.variable) (by
    intro n a i hi
    rw [doubleState_iterate]
    have hb := doubleBelow_iterate_bound a.1.val a.2.val i
    simp only [TimeBound.eval_mul,TimeBound.eval_numeral,TimeBound.eval_variable,
      pairCode_length,unaryCode_length,prod_code_length,unary_code_length]
    omega)
  have hn := natSize.comp unaryToNat
  have hout := (show Poly (Prod.snd : Unary×Unary → Unary) from snd).comp
    (hh.comp (hn.pair (show Poly (fun a : Unary => (a,(⟨1⟩:Unary))) by fun_prop)))
  exact hout.of_eq (by intro a;simp [doubleState_iterate,doubleBelow_iterate_pow])

@[fun_prop] theorem unaryLogTwo : Poly (fun a : Unary => Unary.mk (Nat.log 2 a.val)) := by
  have hh := unaryPred.comp (natSize.comp unaryToNat)
  refine hh.of_eq ?_
  intro a
  by_cases h : a.val=0
  · simp [h]
  · simp [nat_size_log (show 0<a.val by omega)]

end Poly
end RationalHitting.StackLanguage

end OAI
end
section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace RationalHitting.StackLanguage
open Function
variable {A : Type} [Coding A]

 lemma flattenStep_code_le (a : List (List A)×List A) :
    (code (flattenStep a)).length≤(code a).length := by
  rcases a with ⟨l,r⟩
  cases l with
  | nil => simp [flattenStep]
  | cons x l =>
    simp only [flattenStep,List.tail_cons,List.headD_cons,prod_code_length]
    change 2*(listCode code l).length+1+(listCode code (r++x)).length≤
      2*(listCode code (x::l)).length+1+(listCode code r).length
    simp only [listCode_cons,listCode_append,List.length_append,codeWord_length]
    change _≤2*(2*(listCode code x).length+1+(listCode code l).length)+1+(listCode code r).length
    omega

 lemma flattenStep_iterate_code (a : List (List A)×List A) (k : ℕ) :
    (code (flattenStep^[k] a)).length≤(code a).length := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply'];exact (flattenStep_code_le _).trans ih

 lemma flattenStep_iterate {A : Type} [Coding A] (l : List (List A)) (r : List A) :
    flattenStep^[l.length] (l,r)=([],r++l.flatten) := by
  induction l generalizing r with
  | nil => simp
  | cons x l ih =>
    rw [List.length_cons,iterate_succ_apply]
    simp [flattenStep,ih,List.append_assoc]

namespace Poly
@[fun_prop] theorem listFlatten : Poly (List.flatten : List (List A) → List A) := by
  have hs : Poly (flattenStep (A:=A)) := by
    unfold flattenStep
    fun_prop
  have ht := hs.iterate TimeBound.variable (by
    intro n a i hi
    have hh := flattenStep_iterate_code a i
    simp only [TimeBound.eval_variable,pairCode_length,unaryCode_length]
    omega)
  have ho := (show Poly (Prod.snd : List (List A)×List A → List A) from snd).comp
    (ht.comp (show Poly (fun a : List (List A) => (Unary.mk a.length,(a,([] : List A)))) by fun_prop))
  exact ho.of_eq (by intro a;simp [flattenStep_iterate])

end Poly
end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function

lemma concatStep_code_le (a : List BitWord×BitWord) :
    (code (concatStep a)).length≤(code a).length := by
  rcases a with ⟨l,⟨r⟩⟩
  cases l with
  | nil => simp [concatStep]
  | cons x l =>
    simp only [concatStep,List.tail_cons,List.headD_cons,prod_code_length]
    change 2*(listCode code l).length+1+(r++x.val).length≤
      2*(listCode code (x::l)).length+1+r.length
    simp only [listCode_cons,List.length_append,codeWord_length]
    change _≤2*(2*x.val.length+1+(listCode code l).length)+1+r.length
    omega

lemma concatStep_iterate_code (a : List BitWord×BitWord) (k : ℕ) :
    (code (concatStep^[k] a)).length≤(code a).length := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply'];exact (concatStep_code_le _).trans ih

lemma concatStep_iterate (l : List BitWord) (r : List Bool) :
    concatStep^[l.length] (l,⟨r⟩)=([],⟨r++l.flatMap BitWord.val⟩) := by
  induction l generalizing r with
  | nil => simp
  | cons x l ih =>
    rw [List.length_cons,iterate_succ_apply]
    simp [concatStep,ih,List.append_assoc]

namespace Poly
@[fun_prop] theorem wordConcat : Poly (fun l : List BitWord => BitWord.mk (l.flatMap BitWord.val)) := by
  have hs : Poly concatStep := by
    have hh : Poly (fun a : List BitWord×BitWord => (a.2,a.1.headD ⟨[]⟩)) := by fun_prop
    exact (listTail.comp fst).pair (wordAppend.comp hh)
  have ht := hs.iterate TimeBound.variable (by
    intro n a i hi
    have hh := concatStep_iterate_code a i
    simp only [TimeBound.eval_variable,pairCode_length,unaryCode_length]
    omega)
  have ho := (show Poly (Prod.snd : List BitWord×BitWord → BitWord) from snd).comp
    (ht.comp (show Poly (fun a : List BitWord => (Unary.mk a.length,(a,(⟨[]⟩ : BitWord)))) by fun_prop))
  exact ho.of_eq (by intro a;simp [concatStep_iterate])
end Poly
end RationalHitting.StackLanguage

end OAI
end

section
set_option linter.all false
namespace OAI
namespace RationalHitting.StackLanguage
namespace Poly
variable {A B : Type} [Coding A] [Coding B]

theorem tabulateUp {n : A → ℕ} {f : A×Unary → B}
    (hn : Poly (fun a => Unary.mk (n a))) (hf : Poly f) :
    Poly (fun a => (List.range (n a)).map (fun i => f (a,⟨i⟩))) :=
  hf.tabulate.comp (hn.pair (show Poly (fun a : A => a) from id))

theorem flatMapUp {n : A → ℕ} {f : A×Unary → List B}
    (hn : Poly (fun a => Unary.mk (n a))) (hf : Poly f) :
    Poly (fun a => (List.range (n a)).flatMap (fun i => f (a,⟨i⟩))) :=
  (listFlatten.comp (tabulateUp hn hf)).of_eq (by intro a;rw [List.flatMap_def])

theorem wordRange {n : A → ℕ} {f : A×Unary → BitWord}
    (hn : Poly (fun a => Unary.mk (n a))) (hf : Poly f) :
    Poly (fun a => BitWord.mk ((List.range (n a)).flatMap (fun i => (f (a,⟨i⟩)).val))) :=
  (wordConcat.comp (tabulateUp hn hf)).of_eq (by intro a;simp [List.flatMap_map])
end Poly
end RationalHitting.StackLanguage
end OAI
end

set_option autoImplicit false

namespace G34
open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation

variable {N : ℕ}

def finOr (N i : ℕ) (d : Fin N) : Fin N := if h : i < N then ⟨i, h⟩ else d

def gX (d : Fin N) (t : ℕ) : StoqGate N := .x (finOr N t d)

def gCnot (d : Fin N) (c t : ℕ) : StoqGate N :=
  if h : c < N ∧ t < N ∧ c ≠ t then .cnot ⟨c, h.1⟩ ⟨t, h.2.1⟩ (by simp [Fin.ext_iff]; exact h.2.2)
  else .x d

def gToff (d : Fin N) (a b t : ℕ) : StoqGate N :=
  if h : a < N ∧ b < N ∧ t < N ∧ a ≠ b ∧ a ≠ t ∧ b ≠ t then
    .toffoli ⟨a, h.1⟩ ⟨b, h.2.1⟩ ⟨t, h.2.2.1⟩ (by simp [Fin.ext_iff]; exact h.2.2.2.1)
      (by simp [Fin.ext_iff]; exact h.2.2.2.2.1) (by simp [Fin.ext_iff]; exact h.2.2.2.2.2)
  else .x d

def gQuery (d : Fin N) (addr : List ℕ) (t : ℕ) : StoqGate N :=
  if h : (∀ a ∈ addr, a < N) ∧ t < N ∧ addr.Nodup ∧ t ∉ addr then
    .query (addr.pmap (fun a ha => (⟨a, ha⟩ : Fin N)) h.1) ⟨t, h.2.1⟩
      (List.Nodup.pmap (by intro a ha b hb hab; simpa using hab) h.2.2.1)
      (by
        intro hm
        rw [List.mem_pmap] at hm
        obtain ⟨a, ha, hat⟩ := hm
        simp only [Fin.mk.injEq] at hat
        exact h.2.2.2 (hat ▸ ha))
  else .x d

def nop (O : Oracle) : StoqGate N → (ℕ → Bool) → (ℕ → Bool)
  | .x t, f => Function.update f t.val (!f t.val)
  | .cnot c t _, f => Function.update f t.val (xor (f t.val) (f c.val))
  | .toffoli a b t _ _ _, f => Function.update f t.val (xor (f t.val) (f a.val && f b.val))
  | .query addr t _ _, f => Function.update f t.val (xor (f t.val) (O (addr.map (fun i => f i.val))))

theorem bitAt_update (z : Bits N) (t : Fin N) (v : Bool) :
    bitAt (Function.update z t v) = Function.update (bitAt z) t.val v := by
  funext i
  unfold bitAt
  by_cases hi : i < N
  · rw [dif_pos hi]
    by_cases hit : i = t.val
    · subst hit; simp
    · rw [Function.update_of_ne (by intro h; apply hit; rw [← h]),
        Function.update_of_ne hit, dif_pos hi]
  · rw [dif_neg hi, Function.update_of_ne (by omega), dif_neg hi]

theorem bitAt_fin (z : Bits N) (i : Fin N) : bitAt z i.val = z i := by
  unfold bitAt; rw [dif_pos i.2]

theorem bitAt_flip (O : Oracle) (g : StoqGate N) (z : Bits N) :
    bitAt (g.flip O z) = nop O g (bitAt z) := by
  cases g with
  | x t => simp only [StoqGate.flip, nop, bitAt_update, bitAt_fin]
  | cnot c t _ => simp only [StoqGate.flip, nop, bitAt_update, bitAt_fin]
  | toffoli a b t _ _ _ => simp only [StoqGate.flip, nop, bitAt_update, bitAt_fin]
  | query addr t _ _ =>
    simp only [StoqGate.flip, nop, bitAt_update, bitAt_fin]

theorem bitAt_foldl (O : Oracle) (L : List (StoqGate N)) (z : Bits N) :
    bitAt (L.foldl (fun st g => g.flip O st) z) = L.foldl (fun f g => nop O g f) (bitAt z) := by
  induction L generalizing z with
  | nil => rfl
  | cons g L ih => simp only [List.foldl_cons, ih, bitAt_flip]

theorem bitAt_injective : Function.Injective (bitAt : Bits N → ℕ → Bool) := by
  intro z z' h
  funext i
  rw [← bitAt_fin z i, ← bitAt_fin z' i, h]

theorem flip_flip (O : Oracle) (g : StoqGate N) (z : Bits N) : g.flip O (g.flip O z) = z := by
  apply bitAt_injective
  rw [bitAt_flip, bitAt_flip]
  cases g with
  | x t => funext i; by_cases h : i = t.val <;> simp [nop, Function.update_apply, h]
  | cnot c t hct =>
    have : c.val ≠ t.val := fun h => hct (Fin.ext h)
    funext i; by_cases h : i = t.val <;> simp [nop, Function.update_apply, h, this]
  | toffoli a b t _ hat hbt =>
    have h1 : a.val ≠ t.val := fun h => hat (Fin.ext h)
    have h2 : b.val ≠ t.val := fun h => hbt (Fin.ext h)
    funext i; by_cases h : i = t.val <;> simp [nop, Function.update_apply, h, h1, h2]
  | query addr t _ hsep =>
    have hmap : addr.map (fun i => Function.update (bitAt z) t.val
        (xor (bitAt z t.val) (O (addr.map (fun i => bitAt z i.val)))) i.val) =
        addr.map (fun i => bitAt z i.val) := by
      apply List.map_congr_left
      intro i hi
      rw [Function.update_of_ne]
      intro h; apply hsep; rw [show t = i from (Fin.ext h).symm]; exact hi
    funext i
    simp only [nop, hmap]
    by_cases h : i = t.val
    · subst h; simp
    · simp [Function.update_of_ne h]

theorem foldl_apply (O : Oracle) (L : List (StoqGate N)) (ψ : QState N) (z : Bits N) :
    L.foldl (fun st g => g.apply O st) ψ z = ψ (L.foldr (fun g z => g.flip O z) z) := by
  induction L generalizing ψ with
  | nil => rfl
  | cons g L ih => simp only [List.foldl_cons, ih, List.foldr_cons, StoqGate.apply]

theorem foldr_foldl (O : Oracle) (L : List (StoqGate N)) (y : Bits N) :
    L.foldr (fun g z => g.flip O z) (L.foldl (fun z g => g.flip O z) y) = y := by
  induction L generalizing y with
  | nil => rfl
  | cons g L ih => simp only [List.foldl_cons, List.foldr_cons, ih, flip_flip]

theorem foldl_foldr (O : Oracle) (L : List (StoqGate N)) (z : Bits N) :
    L.foldl (fun z g => g.flip O z) (L.foldr (fun g z => g.flip O z) z) = z := by
  induction L generalizing z with
  | nil => rfl
  | cons g L ih => simp only [List.foldl_cons, List.foldr_cons, flip_flip, ih]

end G34
namespace G34
open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation

variable {N : ℕ}

def fwd (O : Oracle) (L : List (StoqGate N)) (y : Bits N) : Bits N :=
  L.foldl (fun z g => g.flip O z) y

def bwd (O : Oracle) (L : List (StoqGate N)) (z : Bits N) : Bits N :=
  L.foldr (fun g z => g.flip O z) z

def fwdEquiv (O : Oracle) (L : List (StoqGate N)) : Bits N ≃ Bits N where
  toFun := fwd O L
  invFun := bwd O L
  left_inv := fun y => foldr_foldl O L y
  right_inv := fun z => foldl_foldr O L z

def outFlip {N : ℕ} (o : Fin N) (z : Bits N) : Bits N := Function.update z o (!z o)

theorem outFlip_outFlip {N : ℕ} (o : Fin N) (z : Bits N) : outFlip o (outFlip o z) = z := by
  funext i; by_cases h : i = o
  · subst h; simp [outFlip]
  · simp [outFlip, Function.update_of_ne h]

theorem accept_formula {m : ℕ} (C : StoqCircuit m) (O : Oracle) (x : Bits m)
    (ψ : QState C.witness)
    (hn : ∑ y, ‖C.initial x ψ y‖ ^ 2 = 1) :
    C.accept O x ψ = 1 / 2 + (1 / 2) * (∑ y, star (C.initial x ψ y) *
      C.initial x ψ (bwd O C.gates (outFlip C.output (fwd O C.gates y)))).re := by
  set init := C.initial x ψ with hinit
  set v : Bits _ → ℂ := fun z => init (bwd O C.gates z) with hv
  have hacc : C.accept O x ψ = (∑ z, ‖v z + v (outFlip C.output z)‖ ^ 2) / 4 := by
    unfold StoqCircuit.accept
    simp only [foldl_apply, hv, bwd, outFlip, hinit]
  rw [hacc]
  have hexp : ∀ z, ‖v z + v (outFlip C.output z)‖ ^ 2 =
      ‖v z‖ ^ 2 + ‖v (outFlip C.output z)‖ ^ 2 +
        2 * (star (v z) * v (outFlip C.output z)).re := by
    intro z
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_add]
    congr 2
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.star_def]
    ring
  simp_rw [hexp]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h1 : ∑ z, ‖v z‖ ^ 2 = 1 := by
    rw [← hn]
    exact Fintype.sum_equiv (fwdEquiv O C.gates).symm _ _ (fun z => rfl)
  have h2 : ∑ z, ‖v (outFlip C.output z)‖ ^ 2 = 1 := by
    rw [← h1]
    exact Fintype.sum_equiv ⟨outFlip C.output, outFlip C.output, outFlip_outFlip _,
      outFlip_outFlip _⟩ _ _ (fun z => rfl)
  have h3 : ∑ z, (star (v z) * v (outFlip C.output z)).re =
      (∑ y, star (init y) * init (bwd O C.gates (outFlip C.output (fwd O C.gates y)))).re := by
    rw [Complex.re_sum]
    refine (Fintype.sum_equiv (fwdEquiv O C.gates).symm _ _ ?_)
    intro y
    have e : (fwdEquiv O C.gates).symm y = bwd O C.gates y := rfl
    rw [e]
    have := foldl_foldr O C.gates y
    simp only [hv, fwd, bwd, this]
  rw [h1, h2, ← Finset.mul_sum, h3]
  ring

end G34

namespace G34
open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation
section builders
variable {N : ℕ}

theorem nop_gX (O : Oracle) (d : Fin N) (t : ℕ) (ht : t < N) (g : ℕ → Bool) :
    nop O (gX d t) g = Function.update g t (!g t) := by
  simp [gX, finOr, ht, nop]

theorem nop_gCnot (O : Oracle) (d : Fin N) (c t : ℕ) (hc : c < N) (ht : t < N) (hct : c ≠ t)
    (g : ℕ → Bool) : nop O (gCnot d c t) g = Function.update g t (xor (g t) (g c)) := by
  simp [gCnot, hc, ht, hct, nop]

theorem nop_gToff (O : Oracle) (d : Fin N) (a b t : ℕ) (ha : a < N) (hb : b < N) (ht : t < N)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) (g : ℕ → Bool) :
    nop O (gToff d a b t) g = Function.update g t (xor (g t) (g a && g b)) := by
  simp [gToff, ha, hb, ht, hab, hat, hbt, nop]

theorem nop_gQuery (O : Oracle) (d : Fin N) (addr : List ℕ) (t : ℕ)
    (h1 : ∀ a ∈ addr, a < N) (h2 : t < N) (h3 : addr.Nodup) (h4 : t ∉ addr) (g : ℕ → Bool) :
    nop O (gQuery d addr t) g = Function.update g t (xor (g t) (O (addr.map g))) := by
  have h : (∀ a ∈ addr, a < N) ∧ t < N ∧ addr.Nodup ∧ t ∉ addr := ⟨h1, h2, h3, h4⟩
  simp only [gQuery, dif_pos h, nop, List.map_pmap]
  congr 4
  exact List.pmap_eq_map _

end builders

theorem foldl_par {α : Type} (L : List α) (t : α → ℕ) (v : α → (ℕ → Bool) → Bool)
    (f R : ℕ → Bool) (hnd : (L.map t).Nodup)
    (hv : ∀ a ∈ L, ∀ b ∈ L, t a ≠ t b → ∀ g x, v a (Function.update g (t b) x) = v a g)
    (hR1 : ∀ a ∈ L, R (t a) = v a f) (hR2 : ∀ i, (∀ a ∈ L, t a ≠ i) → R i = f i) :
    L.foldl (fun g a => Function.update g (t a) (v a g)) f = R := by
  induction L generalizing f with
  | nil => funext i; exact (hR2 i (by simp)).symm
  | cons a L ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rw [List.foldl_cons]
    apply ih
    · exact hnd.2
    · intro x hx y hy hxy g b; exact hv x (by simp [hx]) y (by simp [hy]) hxy g b
    · intro b hb
      have hab : t a ≠ t b := by
        intro h; exact hnd.1 ⟨b, hb, h.symm⟩
      rw [hR1 b (by simp [hb]), hv b (by simp [hb]) a (by simp) (Ne.symm hab)]
    · intro i hi
      by_cases hia : i = t a
      · subst hia; rw [Function.update_self, hR1 a (by simp)]
      · rw [Function.update_of_ne hia]
        apply hR2
        intro b hb
        rcases List.mem_cons.1 hb with rfl | hb
        · exact Ne.symm hia
        · exact hi b hb

theorem nd_map_range (K : ℕ) (φ : ℕ → ℕ) (h : ∀ a < K, ∀ b < K, φ a = φ b → a = b) :
    ((List.range K).map φ).Nodup :=
  List.Nodup.map_on (by intro x hx y hy; simp only [List.mem_range] at hx hy; exact h x hx y hy)
    List.nodup_range
end G34

set_option autoImplicit false

namespace G34
open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation

variable {N : ℕ}

def runV (O : Oracle) (L : List (StoqGate N)) (f : ℕ → Bool) : ℕ → Bool :=
  L.foldl (fun g a => nop O a g) f

@[simp] theorem runV_nil (O : Oracle) (f : ℕ → Bool) : runV O ([] : List (StoqGate N)) f = f := rfl

theorem runV_cons (O : Oracle) (g : StoqGate N) (L : List (StoqGate N)) (f : ℕ → Bool) :
    runV O (g :: L) f = runV O L (nop O g f) := rfl

theorem runV_append (O : Oracle) (L1 L2 : List (StoqGate N)) (f : ℕ → Bool) :
    runV O (L1 ++ L2) f = runV O L2 (runV O L1 f) := by
  simp [runV, List.foldl_append]

theorem runV_singleton (O : Oracle) (g : StoqGate N) (f : ℕ → Bool) :
    runV O [g] f = nop O g f := rfl

def tgt : StoqGate N → ℕ
  | .x t => t.val
  | .cnot _ t _ => t.val
  | .toffoli _ _ t _ _ _ => t.val
  | .query _ t _ _ => t.val

theorem nop_out (O : Oracle) (g : StoqGate N) (f : ℕ → Bool) (w : ℕ) (h : tgt g ≠ w) :
    nop O g f w = f w := by
  cases g <;> simp only [nop, tgt] at * <;> rw [Function.update_of_ne (Ne.symm h)]

theorem runV_frame (O : Oracle) (L : List (StoqGate N)) (f : ℕ → Bool) (w : ℕ)
    (h : ∀ g ∈ L, tgt g ≠ w) : runV O L f w = f w := by
  induction L generalizing f with
  | nil => rfl
  | cons g L ih =>
    rw [runV_cons, ih _ (fun g' hg' => h g' (by simp [hg'])), nop_out O g f w (h g (by simp))]

theorem tgt_gX (d : Fin N) (t : ℕ) (ht : t < N) : tgt (gX d t) = t := by
  simp [gX, finOr, ht, tgt]

theorem tgt_gCnot (d : Fin N) (c t : ℕ) (hc : c < N) (ht : t < N) (hct : c ≠ t) :
    tgt (gCnot d c t) = t := by
  simp [gCnot, hc, ht, hct, tgt]

theorem tgt_gToff (d : Fin N) (a b t : ℕ) (ha : a < N) (hb : b < N) (ht : t < N)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) : tgt (gToff d a b t) = t := by
  simp [gToff, ha, hb, ht, hab, hat, hbt, tgt]

theorem tgt_gQuery (d : Fin N) (addr : List ℕ) (t : ℕ)
    (h1 : ∀ a ∈ addr, a < N) (h2 : t < N) (h3 : addr.Nodup) (h4 : t ∉ addr) :
    tgt (gQuery d addr t) = t := by
  have h : (∀ a ∈ addr, a < N) ∧ t < N ∧ addr.Nodup ∧ t ∉ addr := ⟨h1, h2, h3, h4⟩
  simp only [gQuery, dif_pos h, tgt]

abbrev Lit := ℕ × Bool

def litv (l : Lit) (f : ℕ → Bool) : Bool := if l.2 then f l.1 else !f l.1

theorem litv_update_ne (l : Lit) (f : ℕ → Bool) (w : ℕ) (v : Bool) (h : l.1 ≠ w) :
    litv l (Function.update f w v) = litv l f := by
  simp [litv, Function.update_of_ne h]

theorem all_update_ne (ls : List Lit) (f : ℕ → Bool) (w : ℕ) (v : Bool)
    (h : ∀ l ∈ ls, l.1 ≠ w) :
    ls.all (fun l => litv l (Function.update f w v)) = ls.all (fun l => litv l f) := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.all_cons, litv_update_ne l f w v (h l (by simp)),
      ih (fun l' hl' => h l' (by simp [hl']))]

def negX (d : Fin N) (l : Lit) : List (StoqGate N) := if l.2 then [] else [gX d l.1]

theorem runV_negX (O : Oracle) (d : Fin N) (l : Lit) (hl : l.1 < N) (f : ℕ → Bool) :
    runV O (negX d l) f = if l.2 then f else Function.update f l.1 (!f l.1) := by
  unfold negX
  split_ifs <;> simp [runV_singleton, nop_gX O d _ hl]

def tofLit (d : Fin N) (l1 l2 : Lit) (a : ℕ) : List (StoqGate N) :=
  negX d l1 ++ negX d l2 ++ [gToff d l1.1 l2.1 a] ++ negX d l1 ++ negX d l2

theorem runV_tofLit (O : Oracle) (d : Fin N) (l1 l2 : Lit) (a : ℕ) (h1 : l1.1 < N)
    (h2 : l2.1 < N) (ha : a < N) (h12 : l1.1 ≠ l2.1) (h1a : l1.1 ≠ a) (h2a : l2.1 ≠ a)
    (f : ℕ → Bool) :
    runV O (tofLit d l1 l2 a) f = Function.update f a (xor (f a) (litv l1 f && litv l2 f)) := by
  obtain ⟨w1, p1⟩ := l1
  obtain ⟨w2, p2⟩ := l2
  simp only at h1 h2 h12 h1a h2a
  have e1 := runV_negX O d (w1, p1) h1
  have e2 := runV_negX O d (w2, p2) h2
  simp only [tofLit, runV_append, e1, e2, runV_singleton,
    nop_gToff O d _ _ _ h1 h2 ha h12 h1a h2a]
  funext i
  cases p1 <;> cases p2 <;>
    simp only [litv, Function.update_apply, Bool.false_eq_true, if_true, if_false] <;>
    by_cases hi1 : i = w1 <;> by_cases hi2 : i = w2 <;> by_cases hia : i = a <;>
      simp_all [Ne.symm h12, Ne.symm h1a, Ne.symm h2a]

def cnotLit (d : Fin N) (l : Lit) (t : ℕ) : List (StoqGate N) :=
  negX d l ++ [gCnot d l.1 t] ++ negX d l

theorem runV_cnotLit (O : Oracle) (d : Fin N) (l : Lit) (t : ℕ) (hl : l.1 < N) (ht : t < N)
    (hlt : l.1 ≠ t) (f : ℕ → Bool) :
    runV O (cnotLit d l t) f = Function.update f t (xor (f t) (litv l f)) := by
  obtain ⟨w, p⟩ := l
  simp only at hl hlt
  have e1 := runV_negX O d (w, p) hl
  simp only [cnotLit, runV_append, e1, runV_singleton,
    nop_gCnot O d _ _ hl ht hlt]
  funext i
  cases p <;>
    simp only [litv, Function.update_apply, Bool.false_eq_true, if_true, if_false] <;>
    by_cases hi1 : i = w <;> by_cases hit : i = t <;> simp_all [Ne.symm hlt]

def mandAux (d : Fin N) : Lit → List Lit → ℕ → ℕ → List (StoqGate N)
  | acc, [], t, _ => cnotLit d acc t
  | acc, l :: ls, t, a => tofLit d acc l a ++ mandAux d (a, true) ls t (a + 1) ++ tofLit d acc l a

theorem runV_mandAux (O : Oracle) (d : Fin N) (ls : List Lit) :
    ∀ (acc : Lit) (t a : ℕ) (f : ℕ → Bool),
    (∀ w ∈ acc.1 :: ls.map Prod.fst, w < N) → t < N → a + ls.length ≤ N →
    (acc.1 :: ls.map Prod.fst).Nodup → t ∉ acc.1 :: ls.map Prod.fst →
    (∀ k < ls.length, a + k ∉ acc.1 :: ls.map Prod.fst) → (∀ k < ls.length, a + k ≠ t) →
    (∀ k < ls.length, f (a + k) = false) →
    runV O (mandAux d acc ls t a) f =
      Function.update f t (xor (f t) (litv acc f && ls.all (fun l => litv l f))) := by
  induction ls with
  | nil =>
    intro acc t a f hw ht _ _ htn _ _ _
    simp only [mandAux, List.all_nil, Bool.and_true]
    exact runV_cnotLit O d acc t (hw _ (by simp)) ht (by intro h; apply htn; simp [h]) f
  | cons l ls ih =>
    intro acc t a f hw ht ha hnd htn han hat hf
    simp only [List.length_cons] at ha han hat hf
    have hacc : acc.1 < N := hw _ (by simp)
    have hl : l.1 < N := hw _ (by simp)
    have hls : ∀ w ∈ ls.map Prod.fst, w < N := fun w hwm => hw w (by simp [hwm])
    have ha0 : a < N := by omega
    have hacc_l : acc.1 ≠ l.1 := by intro h; simp [h] at hnd
    have hacc_a : acc.1 ≠ a := fun h => han 0 (by omega) (by simp [h])
    have hl_a : l.1 ≠ a := fun h => han 0 (by omega) (by simp [h])
    have hfa : f a = false := by simpa using hf 0 (by omega)
    have hta : t ≠ a := fun h => hat 0 (by omega) (by simp [h])
    have hacc_t : acc.1 ≠ t := fun h => htn (by simp [h])
    have hl_t : l.1 ≠ t := fun h => htn (by simp [h])
    have hls_a : ∀ x ∈ ls, x.1 ≠ a := by
      intro x hx h; apply han 0 (by omega); rw [Nat.add_zero, ← h]
      exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨x, List.mem_cons_of_mem _ hx, rfl⟩)
    have hls_t : ∀ x ∈ ls, x.1 ≠ t := by
      intro x hx h; apply htn; rw [← h]
      exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨x, List.mem_cons_of_mem _ hx, rfl⟩)
    have hnd2 : (ls.map Prod.fst).Nodup := by
      simp only [List.map_cons, List.nodup_cons] at hnd; exact hnd.2.2
    simp only [mandAux, runV_append]
    rw [runV_tofLit O d acc l a hacc hl ha0 hacc_l hacc_a hl_a f, hfa, Bool.false_xor]
    set A := (litv acc f && litv l f) with hA
    rw [ih (a, true) t (a + 1) (Function.update f a A)]
    · rw [runV_tofLit O d acc l a hacc hl ha0 hacc_l hacc_a hl_a]
      simp only [litv_update_ne _ _ _ _ hacc_t, litv_update_ne _ _ _ _ hl_t,
        litv_update_ne _ _ _ _ hacc_a, litv_update_ne _ _ _ _ hl_a]
      rw [all_update_ne ls _ a A hls_a]
      funext i
      simp only [hA, litv, Function.update_apply, List.all_cons, if_true]
      by_cases hia : i = a
      · subst hia; simp [Ne.symm hta, hfa]
      · by_cases hit : i = t
        · subst hit; simp [hia, Bool.and_assoc]
        · simp [hia, hit]
    · intro w hwm
      simp only [List.mem_cons] at hwm
      rcases hwm with rfl | hwm
      · exact ha0
      · exact hls w hwm
    · exact ht
    · omega
    · simp only [List.nodup_cons, List.mem_map, not_exists, not_and]
      exact ⟨fun x hx h => hls_a x hx h, hnd2⟩
    · simp only [List.mem_cons, List.mem_map, not_or, not_exists, not_and]
      exact ⟨hta, fun x hx h => hls_t x hx h⟩
    · intro k hk
      simp only [List.mem_cons, List.mem_map, not_or, not_exists, not_and]
      refine ⟨by omega, fun x hx h => ?_⟩
      apply han (k + 1) (by omega); rw [show a + (k + 1) = x.1 by omega]
      exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨x, List.mem_cons_of_mem _ hx, rfl⟩)
    · intro k hk h
      exact hat (k + 1) (by omega) (by rw [← h]; omega)
    · intro k hk
      rw [Function.update_of_ne (by omega)]
      have := hf (k + 1) (by omega)
      rwa [show a + (k + 1) = a + 1 + k by omega] at this

def mand (d : Fin N) : List Lit → ℕ → ℕ → List (StoqGate N)
  | [], t, _ => [gX d t]
  | l :: ls, t, a => mandAux d l ls t a

theorem runV_mand (O : Oracle) (d : Fin N) (ls : List Lit) (t a : ℕ) (f : ℕ → Bool)
    (hw : ∀ w ∈ ls.map Prod.fst, w < N) (ht : t < N) (ha : a + ls.length ≤ N)
    (hnd : (ls.map Prod.fst).Nodup) (htn : t ∉ ls.map Prod.fst)
    (han : ∀ k < ls.length, a + k ∉ ls.map Prod.fst) (hat : ∀ k < ls.length, a + k ≠ t)
    (hf : ∀ k < ls.length, f (a + k) = false) :
    runV O (mand d ls t a) f =
      Function.update f t (xor (f t) (ls.all (fun l => litv l f))) := by
  cases ls with
  | nil => simp [mand, runV_singleton, nop_gX O d t ht]
  | cons l ls =>
    simp only [mand, List.all_cons]
    simp only [List.map_cons, List.length_cons] at hw ha hnd htn han hat hf
    exact runV_mandAux O d ls l t a f hw ht (by omega) hnd htn
      (fun k hk => han k (by omega)) (fun k hk => hat k (by omega)) (fun k hk => hf k (by omega))

end G34

set_option autoImplicit false

namespace G34
open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation

section layout
variable (m d e : ℕ)

def wX (k : ℕ) : ℕ := m + k
def wY (k : ℕ) : ℕ := 2 * m + k
def wJ (r : ℕ) : ℕ := 3 * m + r
def wV : ℕ := 3 * m + e
def wSm : ℕ := 3 * m + e + 1
def wFl : ℕ := 3 * m + e + 2
def wS : ℕ := 3 * m + e + 3
def wEq : ℕ := 3 * m + e + 4
def wEqx : ℕ := 3 * m + e + 5
def wT : ℕ := 3 * m + e + 6
def wB : ℕ := 3 * m + e + 7
def wZ (s : ℕ) : ℕ := 3 * m + e + 8 + s
def wR (k : ℕ) : ℕ := 3 * m + e + 11 + k
def wO (k : ℕ) : ℕ := 4 * m + e + 11 + k
def aB : ℕ := 6 * m + e + d + 11
def wC : ℕ := 7 * m + 2 * e + d + 13
def wI (r : ℕ) : ℕ := 7 * m + 2 * e + d + 14 + r
def NN : ℕ := m + m + (5 * m + 2 * e + d + 13) + (e + 1)
def nZ : ℕ := 5 * m + 2 * e + d + 13

theorem wC_lt : wC m d e < NN m d e := by unfold wC NN; omega

def dflt : Fin (NN m d e) := ⟨wC m d e, wC_lt m d e⟩

def addr (base : ℕ → ℕ) (i0 j : ℕ) : List ℕ :=
  (List.range m).map (wO m e) ++ [wZ m e 0] ++ (List.range m).map base ++
    (List.range i0).map (fun k => wO m e (m + k)) ++ [wZ m e 1] ++
    (List.range j).map (fun k => wO m e (m + i0 + k)) ++ [wZ m e 2]

def eqL (i0 : ℕ) : List Lit := (List.range e).map (fun r => (wI m d e r, i0.testBit r))

def zL (reg : ℕ → ℕ) : List Lit := (List.range m).map (fun k => (reg k, false))

def onesG : List (StoqGate (NN m d e)) :=
  (List.range (2 * m + d)).map (fun k => gX (dflt m d e) (wO m e k))

def qY (i0 j : ℕ) : StoqGate (NN m d e) := gQuery (dflt m d e) (addr m e (wX m) i0 j) (wS m e)

def innerY (i0 : ℕ) : List (StoqGate (NN m d e)) :=
  (List.range m).flatMap (fun j =>
    [qY m d e i0 j, gToff (dflt m d e) (wEq m e) (wS m e) (wY m j), qY m d e i0 j])

def iterY (i0 : ℕ) : List (StoqGate (NN m d e)) :=
  mand (dflt m d e) (eqL m d e i0) (wEq m e) (aB m d e) ++ innerY m d e i0 ++
    [gCnot (dflt m d e) (wEq m e) (wV m e)] ++ mand (dflt m d e) (eqL m d e i0) (wEq m e) (aB m d e)

def loopY : List (StoqGate (NN m d e)) := (List.range d).flatMap (iterY m d e)

def xorXY : List (StoqGate (NN m d e)) :=
  (List.range m).map (fun k => gCnot (dflt m d e) (wX m k) (wY m k))

def sameG : List (StoqGate (NN m d e)) :=
  xorXY m d e ++ mand (dflt m d e) (zL m (wY m)) (wSm m e) (aB m d e) ++ xorXY m d e

def flG : List (StoqGate (NN m d e)) :=
  [gX (dflt m d e) (wFl m e)] ++
    mand (dflt m d e) [(wV m e, true), (wSm m e, false)] (wFl m e) (aB m d e)

def qR (j0 : ℕ) : List (StoqGate (NN m d e)) :=
  (List.range m).map (fun j => gQuery (dflt m d e) (addr m e (wY m) j0 j) (wR m e j))

def xorXR : List (StoqGate (NN m d e)) :=
  (List.range m).map (fun k => gCnot (dflt m d e) (wX m k) (wR m e k))

def setJ (j0 : ℕ) : List (StoqGate (NN m d e)) :=
  (List.range e).flatMap (fun r => if j0.testBit r then [gCnot (dflt m d e) (wEqx m e) (wJ m r)] else [])

def kR (j0 : ℕ) : List (StoqGate (NN m d e)) :=
  qR m d e j0 ++ xorXR m d e ++ mand (dflt m d e) (zL m (wR m e)) (wEqx m e) (aB m d e)

def iterR (j0 : ℕ) : List (StoqGate (NN m d e)) :=
  kR m d e j0 ++ setJ m d e j0 ++ (kR m d e j0).reverse

def loopR : List (StoqGate (NN m d e)) := (List.range d).flatMap (iterR m d e)

def compG : List (StoqGate (NN m d e)) :=
  onesG m d e ++ loopY m d e ++ sameG m d e ++ flG m d e ++ loopR m d e

def fred (a b : ℕ) : List (StoqGate (NN m d e)) :=
  [gCnot (dflt m d e) b a, gToff (dflt m d e) (wT m e) a b, gCnot (dflt m d e) b a]

def tG : List (StoqGate (NN m d e)) :=
  mand (dflt m d e) [(wC m d e, true), (wFl m e, false)] (wT m e) (aB m d e)

def actG : List (StoqGate (NN m d e)) :=
  tG m d e ++ (List.range m).flatMap (fun k => fred m d e (wX m k) (wY m k)) ++
    (List.range e).flatMap (fun r => fred m d e (wI m d e r) (wJ m r)) ++
    [gToff (dflt m d e) (wC m d e) (wFl m e) (wB m e)] ++ tG m d e

def gates : List (StoqGate (NN m d e)) := compG m d e ++ actG m d e ++ (compG m d e).reverse

end layout

end G34

set_option autoImplicit false

namespace G34
open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation

variable {N : ℕ}

theorem nop_nop (O : Oracle) (g : StoqGate N) (f : ℕ → Bool) : nop O g (nop O g f) = f := by
  cases g with
  | x t => funext i; by_cases h : i = t.val <;> simp [nop, Function.update_apply, h]
  | cnot c t hct =>
    have : c.val ≠ t.val := fun h => hct (Fin.ext h)
    funext i; by_cases h : i = t.val <;> simp [nop, Function.update_apply, h, this]
  | toffoli a b t _ hat hbt =>
    have h1 : a.val ≠ t.val := fun h => hat (Fin.ext h)
    have h2 : b.val ≠ t.val := fun h => hbt (Fin.ext h)
    funext i; by_cases h : i = t.val <;> simp [nop, Function.update_apply, h, h1, h2]
  | query addr t _ hsep =>
    have hmap : ∀ v : Bool, addr.map (fun i => Function.update f t.val v i.val) =
        addr.map (fun i => f i.val) := by
      intro v
      apply List.map_congr_left
      intro i hi
      rw [Function.update_of_ne]
      intro h; apply hsep; rw [show t = i from (Fin.ext h).symm]; exact hi
    funext i
    simp only [nop, hmap]
    by_cases h : i = t.val
    · subst h; simp
    · simp [Function.update_of_ne h]

theorem runV_reverse (O : Oracle) (L : List (StoqGate N)) (f : ℕ → Bool) :
    runV O L.reverse (runV O L f) = f := by
  induction L generalizing f with
  | nil => rfl
  | cons g L ih =>
    rw [List.reverse_cons, runV_append, runV_cons O g L f, ih, runV_singleton, nop_nop]

theorem runV_flatMap {α : Type} (O : Oracle) (L : List α) (B : α → List (StoqGate N))
    (f : ℕ → Bool) : runV O (L.flatMap B) f = L.foldl (fun g a => runV O (B a) g) f := by
  induction L generalizing f with
  | nil => rfl
  | cons a L ih => rw [List.flatMap_cons, runV_append, ih, List.foldl_cons]

theorem runV_map {α : Type} (O : Oracle) (L : List α) (G : α → StoqGate N)
    (f : ℕ → Bool) : runV O (L.map G) f = L.foldl (fun g a => nop O (G a) g) f := by
  induction L generalizing f with
  | nil => rfl
  | cons a L ih => rw [List.map_cons, runV_cons, ih, List.foldl_cons]

def accX (K : ℕ) (c : ℕ → ℕ → Bool) (w : ℕ) : Bool :=
  (List.range K).foldl (fun acc i => xor acc (c i w)) false

theorem accX_succ (K : ℕ) (c : ℕ → ℕ → Bool) (w : ℕ) :
    accX (K + 1) c w = xor (accX K c w) (c K w) := by
  simp [accX, List.range_succ, List.foldl_append]

theorem accX_zero (c : ℕ → ℕ → Bool) (w : ℕ) : accX 0 c w = false := rfl

theorem runV_accum (O : Oracle) (K : ℕ) (B : ℕ → List (StoqGate N)) (P : (ℕ → Bool) → Prop)
    (c : ℕ → ℕ → Bool)
    (hB : ∀ i < K, ∀ g, P g → runV O (B i) g = fun w => xor (g w) (c i w))
    (hP : ∀ i < K, ∀ g, P g → P (fun w => xor (g w) (c i w)))
    (f : ℕ → Bool) (hf : P f) :
    runV O ((List.range K).flatMap B) f = fun w => xor (f w) (accX K c w) := by
  induction K with
  | zero => funext w; simp [accX]
  | succ K ih =>
    have ih' := ih (fun i hi g hg => hB i (by omega) g hg) (fun i hi g hg => hP i (by omega) g hg)
    have hPK : P (fun w => xor (f w) (accX K c w)) := by
      clear ih ih'
      induction K with
      | zero => simpa [accX] using hf
      | succ K ih2 =>
        have := hP K (by omega) _ (ih2 (fun i hi g hg => hB i (by omega) g hg)
          (fun i hi g hg => hP i (by omega) g hg))
        convert this using 2 with w
        rw [accX_succ, Bool.xor_assoc]
    rw [List.range_succ, List.flatMap_append, runV_append, ih', List.flatMap_singleton,
      hB K (by omega) _ hPK]
    funext w
    rw [accX_succ, Bool.xor_assoc]

theorem accX_onehot (K : ℕ) (c : ℕ → ℕ → Bool) (w : ℕ)
    (h : ∀ i < K, ∀ j < K, c i w = true → c j w = true → i = j) :
    accX K c w = decide (∃ i < K, c i w = true) := by
  induction K with
  | zero => simp [accX]
  | succ K ih =>
    rw [accX_succ, ih (fun i hi j hj => h i (by omega) j (by omega))]
    by_cases hK : c K w = true
    · have : ¬ ∃ i < K, c i w = true := by
        rintro ⟨i, hi, hci⟩; have := h i (by omega) K (by omega) hci hK; omega
      simp only [this, decide_false, hK, Bool.false_xor]
      symm; rw [decide_eq_true_iff]; exact ⟨K, by omega, hK⟩
    · simp only [Bool.not_eq_true] at hK
      simp only [hK, Bool.xor_false, decide_eq_decide]
      constructor
      · rintro ⟨i, hi, hci⟩; exact ⟨i, by omega, hci⟩
      · rintro ⟨i, hi, hci⟩
        refine ⟨i, ?_, hci⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact hi
        · rw [hK] at hci; exact absurd hci (by simp)

theorem accX_false (K : ℕ) (c : ℕ → ℕ → Bool) (w : ℕ) (h : ∀ i < K, c i w = false) :
    accX K c w = false := by
  induction K with
  | zero => rfl
  | succ K ih => rw [accX_succ, ih (fun i hi => h i (by omega)), h K (by omega)]; rfl

end G34

set_option autoImplicit false

namespace G34
open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation

theorem parseNat_codeNat (n : ℕ) (r : Str) : parseNat (codeNat n ++ r) = some (n, r) := by
  induction n with
  | zero => simp [codeNat, parseNat]
  | succ n ih =>
    have : codeNat (n + 1) ++ r = true :: (codeNat n ++ r) := by
      simp [codeNat, List.replicate_succ]
    rw [this, parseNat, ih]; rfl

theorem graphBits_eval {m : ℕ} (d : ℕ) (G : SimpleGraph (Fin (2 ^ m)))
    (π : Equiv.Perm (Fin (2 ^ m))) (L : Str) (hL : L.length = m) (i j : ℕ) :
    graphBits d G π (codeNat m ++ L ++ codeNat i ++ codeNat j) =
      (decide (i < d ∧ j < m) && (graphQuery G π (labelOfBits m L) i).val.testBit j) := by
  unfold graphBits
  rw [show codeNat m ++ L ++ codeNat i ++ codeNat j = codeNat m ++ (L ++ codeNat i ++ codeNat j) by
    simp [List.append_assoc], parseNat_codeNat]
  simp only
  have hlen : m ≤ (L ++ codeNat i ++ codeNat j).length := by simp [hL]
  rw [if_pos (by simp [hL])]
  have ht : (L ++ codeNat i ++ codeNat j).take m = L := by
    rw [List.append_assoc, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hd : (L ++ codeNat i ++ codeNat j).drop m = codeNat i ++ codeNat j := by
    rw [List.append_assoc, List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
      List.nil_append]
  simp only [ht, hd, parseNat_codeNat]
  have : codeNat j = codeNat j ++ [] := by simp
  rw [this, parseNat_codeNat]
  simp only [and_true]
  by_cases h : i < d ∧ j < m
  · rw [if_pos h]; simp [h]
  · rw [if_neg h]; simp [h]

section layout
variable (m d e : ℕ)

theorem mem_addr (b0 i0 j a : ℕ) (ha : a ∈ addr m e (fun k => b0 + k) i0 j) :
    (∃ k < m + i0 + j, a = wO m e k) ∨ (∃ s < 3, a = wZ m e s) ∨ (∃ k < m, a = b0 + k) := by
  simp only [addr, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at ha
  rcases ha with ((((((⟨k, hk, rfl⟩ | rfl) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | rfl) | ⟨k, hk, rfl⟩) | rfl)
  · exact Or.inl ⟨k, by omega, rfl⟩
  · exact Or.inr (Or.inl ⟨0, by omega, rfl⟩)
  · exact Or.inr (Or.inr ⟨k, hk, rfl⟩)
  · exact Or.inl ⟨m + k, by omega, rfl⟩
  · exact Or.inr (Or.inl ⟨1, by omega, rfl⟩)
  · exact Or.inl ⟨m + i0 + k, by omega, rfl⟩
  · exact Or.inr (Or.inl ⟨2, by omega, rfl⟩)

theorem addr_lt (b0 i0 j : ℕ) (hb : b0 + m ≤ 3 * m + e) (hi : i0 < d) (hj : j < m) :
    ∀ a ∈ addr m e (fun k => b0 + k) i0 j, a < NN m d e := by
  intro a ha
  rcases mem_addr m e b0 i0 j a ha with ⟨k, hk, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨k, hk, rfl⟩ <;>
    (try simp only [wO, wZ] at *) <;> unfold NN <;> omega

theorem addr_nodup (b0 i0 j : ℕ) (hb : b0 + m ≤ 3 * m + e) :
    (addr m e (fun k => b0 + k) i0 j).Nodup := by
  simp only [addr, List.nodup_append, List.mem_append, List.mem_map, List.mem_range,
    List.mem_singleton, List.nodup_cons, List.not_mem_nil, List.nodup_nil, not_false_eq_true,
    and_true]
  unfold wO wZ
  simp only [or_imp, forall_and, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    forall_eq, true_and]
  and_intros
  all_goals try first
    | exact nd_map_range _ _ (by intro a _ b _ h; omega)
    | (intros; omega)

theorem not_mem_addr (b0 i0 j t : ℕ) (hb : b0 + m ≤ 3 * m + e)
    (h1 : t < b0 ∨ b0 + m ≤ t) (h2 : t < 3 * m + e + 8 ∨ 6 * m + e + d + 11 ≤ t)
    (hi : i0 < d) (hj : j < m) :
    t ∉ addr m e (fun k => b0 + k) i0 j := by
  intro ht
  rcases mem_addr m e b0 i0 j t ht with ⟨k, hk, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨k, hk, rfl⟩ <;>
    (try simp only [wO, wZ] at *) <;> omega

theorem map_const_range (K : ℕ) (φ : ℕ → ℕ) (g : ℕ → Bool) (b : Bool)
    (h : ∀ k < K, g (φ k) = b) : (List.range K).map (fun k => g (φ k)) = List.replicate K b := by
  rw [List.eq_replicate_iff]
  refine ⟨by simp, ?_⟩
  intro x hx
  simp only [List.mem_map, List.mem_range] at hx
  obtain ⟨k, hk, rfl⟩ := hx
  exact h k hk

theorem addr_map (b0 i0 j : ℕ) (g : ℕ → Bool)
    (hO : ∀ k < 2 * m + d, g (wO m e k) = true) (hZ : ∀ s < 3, g (wZ m e s) = false)
    (hi : i0 < d) (hj : j < m) :
    (addr m e (fun k => b0 + k) i0 j).map g =
      codeNat m ++ (List.range m).map (fun k => g (b0 + k)) ++ codeNat i0 ++ codeNat j := by
  unfold addr codeNat
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, Function.comp_def]
  rw [map_const_range m (wO m e) g true (fun k hk => hO k (by omega)),
    map_const_range i0 (fun k => wO m e (m + k)) g true (fun k hk => hO _ (by omega)),
    map_const_range j (fun k => wO m e (m + i0 + k)) g true (fun k hk => hO _ (by omega)),
    hZ 0 (by omega), hZ 1 (by omega), hZ 2 (by omega)]
  simp [List.append_assoc]

end layout

end G34

set_option autoImplicit false

namespace G34
open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation

variable {N : ℕ}

theorem runV_mand_reg (O : Oracle) (d : Fin N) (K b : ℕ) (p : ℕ → Bool) (t a : ℕ)
    (f : ℕ → Bool) (hb : b + K ≤ N) (ht : t < N) (ha : a + K ≤ N)
    (htb : t < b ∨ b + K ≤ t) (hab : a + K ≤ b ∨ b + K ≤ a) (hat : t < a ∨ a + K ≤ t)
    (hf : ∀ k < K, f (a + k) = false) :
    runV O (mand d ((List.range K).map (fun r => (b + r, p r))) t a) f =
      Function.update f t (xor (f t) (decide (∀ r < K, f (b + r) = p r))) := by
  rw [runV_mand O d _ t a f]
  · congr 3
    rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff]
    simp only [List.mem_map, List.mem_range, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, litv]
    constructor
    · intro h r hr
      have := h r hr
      cases hp : p r <;> simp_all
    · intro h r hr
      have := h r hr
      cases hp : p r <;> simp_all
  · intro w hw; simp only [List.map_map, List.mem_map, List.mem_range, Function.comp_def] at hw
    obtain ⟨r, hr, rfl⟩ := hw; omega
  · exact ht
  · simp; omega
  · simp only [List.map_map, Function.comp_def]
    exact nd_map_range _ _ (by intro x _ y _ h; omega)
  · simp only [List.map_map, List.mem_map, List.mem_range, Function.comp_def, not_exists, not_and]
    intro r hr; omega
  · intro k hk
    simp only [List.length_map, List.length_range] at hk
    simp only [List.map_map, List.mem_map, List.mem_range, Function.comp_def, not_exists, not_and]
    intro r hr; omega
  · intro k hk; simp only [List.length_map, List.length_range] at hk; omega
  · intro k hk; simp only [List.length_map, List.length_range] at hk; exact hf k hk

theorem update_eq_xor (f : ℕ → Bool) (t : ℕ) (v : Bool) :
    Function.update f t (xor (f t) v) = fun w => xor (f w) (decide (w = t) && v) := by
  funext w; by_cases h : w = t
  · subst h; simp
  · simp [h]

theorem labelValue_nil : labelValue [] = 0 := rfl

theorem labelValue_cons (b : Bool) (bs : List Bool) :
    labelValue (b :: bs) = (if b then 1 else 0) + 2 * labelValue bs := by
  unfold labelValue
  rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
  simp only [List.getD_cons_zero, pow_zero, Function.comp_def, List.getD_cons_succ, pow_succ]
  congr 1
  rw [← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro i _
  split_ifs <;> ring

theorem labelValue_lt (bs : List Bool) : labelValue bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [labelValue_nil]
  | cons b bs ih =>
    rw [labelValue_cons, List.length_cons, pow_succ]
    split_ifs <;> omega

theorem testBit_labelValue (bs : List Bool) (r : ℕ) :
    (labelValue bs).testBit r = bs.getD r false := by
  induction bs generalizing r with
  | nil => simp [labelValue_nil]
  | cons b bs ih =>
    rw [labelValue_cons]
    cases r with
    | zero =>
      cases b <;> simp [Nat.testBit_zero, Nat.mul_mod_right]
    | succ r =>
      rw [List.getD_cons_succ, ← ih r]
      cases b
      · simp only [Bool.false_eq_true, if_false, Nat.zero_add]
        rw [Nat.testBit_succ, Nat.mul_div_cancel_left _ (by omega)]
      · simp only [if_true]
        rw [Nat.testBit_succ]
        congr 1
        omega

theorem labelValue_eq_iff (bs : List Bool) (v : ℕ) (hv : v < 2 ^ bs.length) :
    labelValue bs = v ↔ ∀ r < bs.length, bs.getD r false = v.testBit r := by
  constructor
  · rintro rfl r _; rw [testBit_labelValue]
  · intro h
    apply Nat.eq_of_testBit_eq
    intro r
    rw [testBit_labelValue]
    by_cases hr : r < bs.length
    · exact h r hr
    · rw [List.getD_eq_default _ _ (by omega)]
      symm
      exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))

theorem getD_range_map (K : ℕ) (g : ℕ → Bool) (r : ℕ) (hr : r < K) :
    ((List.range K).map g).getD r false = g r := by
  rw [List.getD_eq_getElem _ _ (by simp [hr])]; simp

theorem labelValue_map_eq_iff (K : ℕ) (g : ℕ → Bool) (v : ℕ) (hv : v < 2 ^ K) :
    labelValue ((List.range K).map g) = v ↔ ∀ r < K, g r = v.testBit r := by
  rw [labelValue_eq_iff _ v (by simpa using hv)]
  simp only [List.length_map, List.length_range]
  constructor
  · intro h r hr; rw [← getD_range_map K g r hr]; exact h r hr
  · intro h r hr; rw [getD_range_map K g r hr]; exact h r hr

theorem labelValue_bits (K v : ℕ) (hv : v < 2 ^ K) :
    labelValue ((List.range K).map (fun r => v.testBit r)) = v :=
  (labelValue_map_eq_iff K _ v hv).2 (fun _ _ => rfl)

theorem labelValue_map_lt (K : ℕ) (g : ℕ → Bool) : labelValue ((List.range K).map g) < 2 ^ K := by
  simpa using labelValue_lt ((List.range K).map g)

theorem labelOfBits_val (K : ℕ) (g : ℕ → Bool) :
    (labelOfBits K ((List.range K).map g)).val = labelValue ((List.range K).map g) := by
  unfold labelOfBits; simp only; exact Nat.mod_eq_of_lt (labelValue_map_lt K g)

end G34

set_option autoImplicit false

namespace G34
open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation

section sem
variable (m d e : ℕ) (G : SimpleGraph (Fin (2 ^ m))) (π : Equiv.Perm (Fin (2 ^ m)))

def xsOf (f : ℕ → Bool) : List Bool := (List.range m).map (fun k => f (m + k))
def ysOf (f : ℕ → Bool) : List Bool := (List.range m).map (fun k => f (2 * m + k))
def posOf (f : ℕ → Bool) : ℕ := labelValue ((List.range e).map (fun r => f (wI m d e r)))
noncomputable def nb (x : Fin (2 ^ m)) (i : ℕ) : ℕ := (graphQuery G π x i).val

def Ready (g : ℕ → Bool) : Prop :=
  (∀ k < 2 * m + d, g (wO m e k) = true) ∧ (∀ s < 3, g (wZ m e s) = false) ∧ g (wS m e) = false

theorem xsOf_congr (f g : ℕ → Bool) (h : ∀ k < m, f (m + k) = g (m + k)) : xsOf m f = xsOf m g := by
  unfold xsOf; apply List.map_congr_left; intro k hk; simp only [List.mem_range] at hk; exact h k hk

theorem ysOf_congr (f g : ℕ → Bool) (h : ∀ k < m, f (2 * m + k) = g (2 * m + k)) :
    ysOf m f = ysOf m g := by
  unfold ysOf; apply List.map_congr_left; intro k hk; simp only [List.mem_range] at hk; exact h k hk

theorem posOf_congr (f g : ℕ → Bool) (h : ∀ r < e, f (wI m d e r) = g (wI m d e r)) :
    posOf m d e f = posOf m d e g := by
  unfold posOf; congr 1; apply List.map_congr_left; intro k hk; simp only [List.mem_range] at hk
  exact h k hk

theorem oracleX (g : ℕ → Bool) (hg : Ready m d e g) (i0 j : ℕ) (hi : i0 < d) (hj : j < m) :
    graphBits d G π ((addr m e (wX m) i0 j).map g) =
      (nb m G π (labelOfBits m (xsOf m g)) i0).testBit j := by
  have := addr_map m d e m i0 j g hg.1 hg.2.1 hi hj
  rw [show addr m e (wX m) i0 j = addr m e (fun k => m + k) i0 j from rfl, this]
  rw [graphBits_eval d G π _ (by simp) i0 j]
  simp [hi, hj, xsOf, nb]

theorem oracleY (g : ℕ → Bool) (hg : Ready m d e g) (i0 j : ℕ) (hi : i0 < d) (hj : j < m) :
    graphBits d G π ((addr m e (wY m) i0 j).map g) =
      (nb m G π (labelOfBits m (ysOf m g)) i0).testBit j := by
  have := addr_map m d e (2 * m) i0 j g hg.1 hg.2.1 hi hj
  rw [show addr m e (wY m) i0 j = addr m e (fun k => 2 * m + k) i0 j from rfl, this]
  rw [graphBits_eval d G π _ (by simp) i0 j]
  simp [hi, hj, ysOf, nb]

def AgreeOut (lo hi : ℕ) (f g : ℕ → Bool) : Prop := ∀ w, ¬ (lo ≤ w ∧ w < hi) → f w = g w

theorem ready_of_agree (lo hi : ℕ) (f g : ℕ → Bool) (hf : Ready m d e f) (h : AgreeOut lo hi g f)
    (hO : ∀ k < 2 * m + d, ¬ (lo ≤ wO m e k ∧ wO m e k < hi))
    (hZ : ∀ s < 3, ¬ (lo ≤ wZ m e s ∧ wZ m e s < hi))
    (hS : ¬ (lo ≤ wS m e ∧ wS m e < hi)) : Ready m d e g := by
  obtain ⟨h1, h2, h3⟩ := hf
  refine ⟨fun k hk => ?_, fun s hs => ?_, ?_⟩
  · rw [h _ (hO k hk)]; exact h1 k hk
  · rw [h _ (hZ s hs)]; exact h2 s hs
  · rw [h _ hS]; exact h3

theorem wlt (k : ℕ) (hk : k < m) : m + k < NN m d e := by unfold NN; omega

theorem runV_innerY (g : ℕ → Bool) (hg : Ready m d e g) (i0 : ℕ) (hi : i0 < d) :
    runV (graphBits d G π) (innerY m d e i0) g = fun w => xor (g w)
      (decide (2 * m ≤ w ∧ w < 3 * m) &&
        (g (wEq m e) && (nb m G π (labelOfBits m (xsOf m g)) i0).testBit (w - 2 * m))) := by
  set c : ℕ → ℕ → Bool := fun j w => decide (w = wY m j) &&
    (g (wEq m e) && (nb m G π (labelOfBits m (xsOf m g)) i0).testBit j) with hc
  have hacc := runV_accum (graphBits d G π) m
    (fun j => [qY m d e i0 j, gToff (dflt m d e) (wEq m e) (wS m e) (wY m j), qY m d e i0 j])
    (fun h => AgreeOut (2 * m) (3 * m) h g) c ?_ ?_ g (fun w _ => rfl)
  · unfold innerY; rw [hacc]
    funext w
    congr 1
    by_cases hw : 2 * m ≤ w ∧ w < 3 * m
    · rw [accX_onehot m c w]
      · rw [Bool.eq_iff_iff]
        simp only [hc, Bool.and_eq_true, decide_eq_true_eq]
        unfold wY
        constructor
        · rintro ⟨i, hi', hwi, hE, hb⟩
          subst hwi
          refine ⟨hw, hE, ?_⟩
          rwa [show 2 * m + i - 2 * m = i by omega]
        · rintro ⟨-, hE, hb⟩
          exact ⟨w - 2 * m, by omega, by omega, hE, hb⟩
      · intro i hi' j hj hci hcj
        simp only [hc, Bool.and_eq_true, decide_eq_true_eq] at hci hcj
        unfold wY at hci hcj; omega
    · rw [accX_false]
      · simp [hw]
      · intro i hi'; simp only [hc, Bool.and_eq_false_iff, decide_eq_false_iff_not]
        left; unfold wY; omega
  · intro j hj h hh
    have hr : Ready m d e h := ready_of_agree m d e (2 * m) (3 * m) g h hg hh
      (by intro k _; unfold wO; omega) (by intro s _; unfold wZ; omega) (by unfold wS; omega)
    have hxs : xsOf m h = xsOf m g := xsOf_congr m h g (fun k hk => hh _ (by omega))
    have hS : wS m e < NN m d e := by unfold wS NN; omega
    have hE : wEq m e < NN m d e := by unfold wEq NN; omega
    have hY : wY m j < NN m d e := by unfold wY NN; omega
    have hal := addr_lt m d e m i0 j (by omega) hi hj
    have hand := addr_nodup m e m i0 j (by omega)
    have hSn := not_mem_addr m d e m i0 j (wS m e) (by omega) (by unfold wS; omega)
      (by unfold wS; omega) hi hj
    have hYn := not_mem_addr m d e m i0 j (wY m j) (by omega) (by unfold wY; omega)
      (by unfold wY; omega) hi hj
    have hEn := not_mem_addr m d e m i0 j (wEq m e) (by omega) (by unfold wEq; omega)
      (by unfold wEq; omega) hi hj
    have hq : ∀ h' : ℕ → Bool, nop (graphBits d G π) (qY m d e i0 j) h' =
        Function.update h' (wS m e) (xor (h' (wS m e))
          (graphBits d G π ((addr m e (wX m) i0 j).map h'))) := fun h' =>
      nop_gQuery _ _ _ _ hal hS hand hSn h'
    have hmap : ∀ (h' : ℕ → Bool) (t : ℕ) (v : Bool), t ∉ addr m e (wX m) i0 j →
        (addr m e (wX m) i0 j).map (Function.update h' t v) = (addr m e (wX m) i0 j).map h' := by
      intro h' t v ht
      apply List.map_congr_left; intro a ha
      rw [Function.update_of_ne]; intro hat; exact ht (hat ▸ ha)
    rw [runV_cons, runV_cons, runV_singleton, hq,
      nop_gToff _ _ _ _ _ hE hS hY (by unfold wEq wS; omega) (by unfold wEq wY; omega)
        (by unfold wS wY; omega), hq, hmap _ _ _ hYn, hmap _ _ _ hSn]
    rw [oracleX m d e G π h hr i0 j hi hj, hxs]
    have hhS : h (wS m e) = false := hr.2.2
    have hhE : h (wEq m e) = g (wEq m e) := hh _ (by unfold wEq; omega)
    funext w
    simp only [Function.update_apply, hc]
    by_cases h1 : w = wS m e
    · subst h1
      have : wS m e ≠ wY m j := by unfold wS wY; omega
      simp [this, hhS]
    · by_cases h2 : w = wY m j
      · subst h2
        have : wY m j ≠ wS m e := by unfold wS wY; omega
        have h3 : wEq m e ≠ wS m e := by unfold wS wEq; omega
        simp [this, hhS, hhE, h3]
      · simp [h1, h2]
  · intro j hj h hh w hw
    show xor (h w) (c j w) = g w
    rw [hh w hw]
    simp only [hc]
    have : w ≠ wY m j := by unfold wY; omega
    simp [this]

end sem

end G34

set_option autoImplicit false

namespace G34
open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation

section sem
variable (m d e : ℕ) (G : SimpleGraph (Fin (2 ^ m))) (π : Equiv.Perm (Fin (2 ^ m)))

theorem eqL_eq (i0 : ℕ) :
    eqL m d e i0 = (List.range e).map (fun r => (7 * m + 2 * e + d + 14 + r, i0.testBit r)) := rfl

theorem decide_eqL (g : ℕ → Bool) (i0 : ℕ) (hi : i0 < 2 ^ e) :
    decide (∀ r < e, g (7 * m + 2 * e + d + 14 + r) = i0.testBit r) =
      decide (posOf m d e g = i0) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  unfold posOf
  rw [labelValue_map_eq_iff e _ i0 hi]
  exact Iff.rfl

theorem runV_iterY (g : ℕ → Bool) (hg : Ready m d e g) (hEq : g (wEq m e) = false)
    (hanc : ∀ k < m + e + 2, g (aB m d e + k) = false) (i0 : ℕ) (hi : i0 < d)
    (hde : d ≤ 2 ^ e) :
    runV (graphBits d G π) (iterY m d e i0) g = fun w => xor (g w)
      (if w = wV m e then decide (posOf m d e g = i0)
       else if 2 * m ≤ w ∧ w < 3 * m then
         decide (posOf m d e g = i0) && (nb m G π (labelOfBits m (xsOf m g)) i0).testBit (w - 2 * m)
       else false) := by
  have hNb : 7 * m + 2 * e + d + 14 + e ≤ NN m d e := by unfold NN; omega
  have hEqN : wEq m e < NN m d e := by unfold wEq NN; omega
  have hVN : wV m e < NN m d e := by unfold wV NN; omega
  have haN : aB m d e + e ≤ NN m d e := by unfold aB NN; omega
  have h1 : wEq m e < 7 * m + 2 * e + d + 14 ∨ 7 * m + 2 * e + d + 14 + e ≤ wEq m e := by
    unfold wEq; omega
  have h2 : aB m d e + e ≤ 7 * m + 2 * e + d + 14 ∨ 7 * m + 2 * e + d + 14 + e ≤ aB m d e := by
    unfold aB; omega
  have h3 : wEq m e < aB m d e ∨ aB m d e + e ≤ wEq m e := by unfold wEq aB; omega
  have hm := fun (f : ℕ → Bool) (hf : ∀ k < e, f (aB m d e + k) = false) =>
    runV_mand_reg (graphBits d G π) (dflt m d e) e (7 * m + 2 * e + d + 14) (fun r => i0.testBit r)
      (wEq m e) (aB m d e) f hNb hEqN haN h1 h2 h3 hf
  set E := decide (posOf m d e g = i0) with hE
  unfold iterY
  rw [runV_append, runV_append, runV_append, eqL_eq, hm g (fun k hk => hanc k (by omega)),
    decide_eqL m d e g i0 (lt_of_lt_of_le hi hde), hEq, Bool.false_xor, ← hE]
  set g1 := Function.update g (wEq m e) E with hg1
  have hg1r : Ready m d e g1 := ready_of_agree m d e (wEq m e) (wEq m e + 1) g g1 hg
    (by intro w hw; rw [hg1, Function.update_of_ne (by omega)])
    (by intro k _; unfold wO wEq; omega) (by intro s _; unfold wZ wEq; omega)
    (by unfold wS wEq; omega)
  have hxs1 : xsOf m g1 = xsOf m g := xsOf_congr m g1 g (fun k hk => by
    rw [hg1, Function.update_of_ne (by unfold wEq; omega)])
  rw [runV_innerY m d e G π g1 hg1r i0 hi, hxs1]
  have hg1E : g1 (wEq m e) = E := by rw [hg1, Function.update_self]
  rw [runV_singleton, nop_gCnot _ _ _ _ hEqN hVN (by unfold wEq wV; omega)]
  set g2 := (fun w => xor (g1 w) (decide (2 * m ≤ w ∧ w < 3 * m) &&
    (g1 (wEq m e) && (nb m G π (labelOfBits m (xsOf m g)) i0).testBit (w - 2 * m)))) with hg2
  set g3 := Function.update g2 (wV m e) (xor (g2 (wV m e)) (g2 (wEq m e))) with hg3
  have h3I : ∀ r < e, g3 (7 * m + 2 * e + d + 14 + r) = g (7 * m + 2 * e + d + 14 + r) := by
    intro r hr
    rw [hg3, Function.update_of_ne (by unfold wV; omega), hg2]
    simp only
    rw [hg1, Function.update_of_ne (by unfold wEq; omega)]
    have : ¬ (2 * m ≤ 7 * m + 2 * e + d + 14 + r ∧ 7 * m + 2 * e + d + 14 + r < 3 * m) := by omega
    simp [this]
  have h3a : ∀ k < e, g3 (aB m d e + k) = false := by
    intro k hk
    rw [hg3, Function.update_of_ne (by unfold wV aB; omega), hg2]
    simp only
    rw [hg1, Function.update_of_ne (by unfold wEq aB; omega)]
    have : ¬ (2 * m ≤ aB m d e + k ∧ aB m d e + k < 3 * m) := by unfold aB; omega
    simp [this, hanc k (by omega)]
  rw [hm g3 h3a]
  have hdec : decide (∀ r < e, g3 (7 * m + 2 * e + d + 14 + r) = i0.testBit r) = E := by
    rw [hE, ← decide_eqL m d e g i0 (lt_of_lt_of_le hi hde)]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    constructor
    · intro h r hr; rw [← h3I r hr]; exact h r hr
    · intro h r hr; rw [h3I r hr]; exact h r hr
  rw [hdec]
  have hg2E : g2 (wEq m e) = E := by
    rw [hg2]; simp only [hg1E]
    have : ¬ (2 * m ≤ wEq m e ∧ wEq m e < 3 * m) := by unfold wEq; omega
    simp [this]
  have hg3E : g3 (wEq m e) = E := by
    rw [hg3, Function.update_of_ne (by unfold wEq wV; omega), hg2E]
  rw [hg3E, Bool.xor_self]
  funext w
  by_cases hwE : w = wEq m e
  · subst hwE
    have h1 : wEq m e ≠ wV m e := by unfold wEq wV; omega
    have h2 : ¬ (2 * m ≤ wEq m e ∧ wEq m e < 3 * m) := by unfold wEq; omega
    simp [h1, h2, hEq]
  · rw [Function.update_of_ne hwE]
    by_cases hwV : w = wV m e
    · subst hwV
      rw [hg3, Function.update_self, hg2E, hg2]
      have h2 : ¬ (2 * m ≤ wV m e ∧ wV m e < 3 * m) := by unfold wV; omega
      simp only [h2, decide_false, Bool.false_and, Bool.xor_false, if_true]
      rw [hg1, Function.update_of_ne (by unfold wEq wV; omega)]
    · rw [hg3, Function.update_of_ne hwV, hg2]
      simp only [hg1E, hwV, if_false]
      rw [hg1, Function.update_of_ne hwE]
      by_cases hY : 2 * m ≤ w ∧ w < 3 * m
      · simp [hY]
      · simp [hY]

theorem runV_loopY (g : ℕ → Bool) (hg : Ready m d e g) (hEq : g (wEq m e) = false)
    (hanc : ∀ k < m + e + 2, g (aB m d e + k) = false) (hde : d ≤ 2 ^ e) :
    runV (graphBits d G π) (loopY m d e) g = fun w =>
      if w = wV m e then xor (g w) (decide (posOf m d e g < d))
      else if 2 * m ≤ w ∧ w < 3 * m then
        xor (g w) (decide (posOf m d e g < d) &&
          (nb m G π (labelOfBits m (xsOf m g)) (posOf m d e g)).testBit (w - 2 * m))
      else g w := by
  set c : ℕ → ℕ → Bool := fun i0 w =>
    if w = wV m e then decide (posOf m d e g = i0)
    else if 2 * m ≤ w ∧ w < 3 * m then
      decide (posOf m d e g = i0) && (nb m G π (labelOfBits m (xsOf m g)) i0).testBit (w - 2 * m)
    else false with hc
  have hacc := runV_accum (graphBits d G π) d (iterY m d e)
    (fun h => ∀ w, w ≠ wV m e → ¬ (2 * m ≤ w ∧ w < 3 * m) → h w = g w) c ?_ ?_ g
    (fun w _ _ => rfl)
  · unfold loopY; rw [hacc]
    funext w
    by_cases hV : w = wV m e
    · rw [if_pos hV, accX_onehot]
      · congr 1
        rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
        simp only [hc, hV, if_true, decide_eq_true_eq]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro h; exact ⟨_, h, rfl⟩
      · intro i _ j _ hi hj; simp only [hc, hV, if_true, decide_eq_true_eq] at hi hj; omega
    · rw [if_neg hV]
      by_cases hY : 2 * m ≤ w ∧ w < 3 * m
      · rw [if_pos hY, accX_onehot]
        · congr 1
          rw [Bool.eq_iff_iff, decide_eq_true_iff]
          simp only [hc]
          rw [Bool.and_eq_true, decide_eq_true_iff]
          constructor
          · rintro ⟨i, hi, h⟩
            rw [if_neg hV, if_pos hY, Bool.and_eq_true, decide_eq_true_iff] at h
            obtain ⟨rfl, hb⟩ := h
            exact ⟨hi, hb⟩
          · intro h
            refine ⟨_, h.1, ?_⟩
            rw [if_neg hV, if_pos hY, Bool.and_eq_true, decide_eq_true_iff]
            exact ⟨rfl, h.2⟩
        · intro i _ j _ hi hj
          simp only [hc] at hi hj
          rw [if_neg hV, if_pos hY, Bool.and_eq_true, decide_eq_true_iff] at hi hj
          omega
      · rw [if_neg hY, accX_false]
        · simp
        · intro i _; simp [hc, hV, hY]
  · intro i0 hi h hh
    have hagree : AgreeOut (2 * m) (3 * m + e + 1) h g := by
      intro w hw; apply hh w
      · unfold wV; omega
      · omega
    have hr : Ready m d e h := ready_of_agree m d e _ _ g h hg hagree
      (by intro k _; unfold wO; omega) (by intro s _; unfold wZ; omega) (by unfold wS; omega)
    have hE : h (wEq m e) = false := by rw [hagree _ (by unfold wEq; omega)]; exact hEq
    have ha : ∀ k < m + e + 2, h (aB m d e + k) = false := by
      intro k hk; rw [hagree _ (by unfold aB; omega)]; exact hanc k hk
    rw [runV_iterY m d e G π h hr hE ha i0 hi hde]
    have hp : posOf m d e h = posOf m d e g :=
      posOf_congr m d e h g (fun r _ => hagree _ (by unfold wI; omega))
    have hx : xsOf m h = xsOf m g := xsOf_congr m h g (fun k _ => hagree _ (by omega))
    rw [hp, hx]
  · intro i0 _ h hh w hV hY
    show xor (h w) (c i0 w) = g w
    rw [hh w hV hY]; simp only [hc]; rw [if_neg hV, if_neg hY, Bool.xor_false]

end sem

end G34

set_option autoImplicit false

namespace G34
open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation

theorem map_eq_flatMap_single {α β : Type} (L : List α) (G : α → β) :
    L.map G = L.flatMap (fun a => [G a]) := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [ih]

section gen
variable {N : ℕ}

theorem runV_copy (O : Oracle) (d : Fin N) (K s0 t0 : ℕ) (g : ℕ → Bool)
    (hs : s0 + K ≤ N) (ht : t0 + K ≤ N) (hst : s0 + K ≤ t0 ∨ t0 + K ≤ s0) :
    runV O ((List.range K).map (fun k => gCnot d (s0 + k) (t0 + k))) g = fun w =>
      if t0 ≤ w ∧ w < t0 + K then xor (g w) (g (w - t0 + s0)) else g w := by
  rw [map_eq_flatMap_single]
  set c : ℕ → ℕ → Bool := fun k w => decide (w = t0 + k) && g (s0 + k) with hc
  rw [runV_accum O K _ (fun h => ∀ w, ¬ (t0 ≤ w ∧ w < t0 + K) → h w = g w) c ?_ ?_ g
    (fun _ _ => rfl)]
  · funext w
    by_cases hw : t0 ≤ w ∧ w < t0 + K
    · rw [if_pos hw, accX_onehot]
      · congr 1
        rw [Bool.eq_iff_iff, decide_eq_true_iff]
        simp only [hc, Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨k, hk, rfl, hb⟩; rwa [show t0 + k - t0 + s0 = s0 + k by omega]
        · intro hb; exact ⟨w - t0, by omega, by omega, by rwa [show s0 + (w - t0) = w - t0 + s0 by omega]⟩
      · intro i _ j _ hi hj; simp only [hc, Bool.and_eq_true, decide_eq_true_eq] at hi hj; omega
    · rw [if_neg hw, accX_false]
      · simp
      · intro i hi; simp only [hc, Bool.and_eq_false_iff, decide_eq_false_iff_not]; left; omega
  · intro k hk h hh
    rw [runV_singleton, nop_gCnot O d _ _ (by omega) (by omega) (by omega)]
    rw [hh (s0 + k) (by omega), update_eq_xor]
  · intro k hk h hh w hw
    show xor (h w) (c k w) = g w
    rw [hh w hw]; simp only [hc]
    have : w ≠ t0 + k := by omega
    simp [this]

end gen

section sem
variable (m d e : ℕ) (G : SimpleGraph (Fin (2 ^ m))) (π : Equiv.Perm (Fin (2 ^ m)))

theorem runV_xorXY (g : ℕ → Bool) :
    runV (graphBits d G π) (xorXY m d e) g = fun w =>
      if 2 * m ≤ w ∧ w < 2 * m + m then xor (g w) (g (w - 2 * m + m)) else g w := by
  have := runV_copy (graphBits d G π) (dflt m d e) m m (2 * m) g (by unfold NN; omega)
    (by unfold NN; omega) (by omega)
  exact this

theorem runV_sameG (g : ℕ → Bool) (hS : g (wSm m e) = false)
    (hanc : ∀ k < m + e + 2, g (aB m d e + k) = false) :
    runV (graphBits d G π) (sameG m d e) g =
      Function.update g (wSm m e) (decide (∀ k < m, g (2 * m + k) = g (m + k))) := by
  unfold sameG
  rw [runV_append, runV_append, runV_xorXY]
  have hz : zL m (wY m) = (List.range m).map (fun r => (2 * m + r, (fun _ => false) r)) := rfl
  rw [hz, runV_mand_reg _ _ m (2 * m) _ (wSm m e) (aB m d e) _ (by unfold NN; omega)
    (by unfold wSm NN; omega) (by unfold aB NN; omega) (by unfold wSm; omega) (by unfold aB; omega)
    (by unfold wSm aB; omega)]
  · rw [runV_xorXY]
    have h1 : ¬ (2 * m ≤ wSm m e ∧ wSm m e < 2 * m + m) := by unfold wSm; omega
    simp only [h1, if_false, hS, Bool.false_xor]
    funext w
    by_cases hw : w = wSm m e
    · subst hw; simp only [Function.update_self, h1, if_false]
      rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
      constructor
      · intro h k hk
        have := h k hk
        rw [if_pos (by omega), show 2 * m + k - 2 * m + m = m + k by omega] at this
        revert this; cases g (2 * m + k) <;> cases g (m + k) <;> simp
      · intro h k hk
        rw [if_pos (by omega), show 2 * m + k - 2 * m + m = m + k by omega, h k hk]
        simp
    · rw [Function.update_of_ne hw, Function.update_of_ne hw]
      by_cases hY : 2 * m ≤ w ∧ w < 2 * m + m
      · rw [if_pos hY, if_pos hY, Function.update_of_ne (by unfold wSm at hw ⊢; omega)]
        rw [if_neg (by omega), Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      · rw [if_neg hY, if_neg hY]
  · intro k hk
    have : ¬ (2 * m ≤ aB m d e + k ∧ aB m d e + k < 2 * m + m) := by unfold aB; omega
    rw [runV_xorXY]; simp only [if_neg this]; exact hanc k (by omega)

theorem runV_flG (g : ℕ → Bool) (hF : g (wFl m e) = false)
    (hanc : ∀ k < m + e + 2, g (aB m d e + k) = false) :
    runV (graphBits d G π) (flG m d e) g =
      Function.update g (wFl m e) (!(g (wV m e) && !g (wSm m e))) := by
  unfold flG
  have hFN : wFl m e < NN m d e := by unfold wFl NN; omega
  rw [runV_append, runV_singleton, nop_gX _ _ _ hFN, hF]
  rw [runV_mand _ _ _ _ _ _ (by intro w hw; simp at hw; rcases hw with rfl | rfl <;> simp only [wV, wSm, NN] <;> omega)
    hFN (by unfold aB NN; simp; omega) (by simp; unfold wV wSm; omega)
    (by simp; unfold wV wSm wFl; omega)
    (by intro k hk; simp at hk ⊢; unfold aB wV wSm; omega)
    (by intro k hk; simp at hk; unfold aB wFl; omega)
    (by intro k hk; simp at hk; rw [Function.update_of_ne (by unfold aB wFl; omega)];
        exact hanc k (by omega))]
  have h1 : wV m e ≠ wFl m e := by unfold wV wFl; omega
  have h2 : wSm m e ≠ wFl m e := by unfold wSm wFl; omega
  simp only [List.all_cons, List.all_nil, litv, Function.update_of_ne h1, Function.update_of_ne h2,
    Function.update_self, Function.update_idem, if_true, Bool.and_true]
  congr 1
  cases g (wV m e) <;> cases g (wSm m e) <;> rfl

end sem

end G34

set_option autoImplicit false

namespace G34
open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation

section sem
variable (m d e : ℕ) (G : SimpleGraph (Fin (2 ^ m))) (π : Equiv.Perm (Fin (2 ^ m)))

theorem not_mem_addr' (b0 i0 j t : ℕ) (hb : b0 + m ≤ 3 * m + e)
    (h1 : t < b0 ∨ b0 + m ≤ t) (h2 : t < 3 * m + e + 8 ∨ 3 * m + e + 11 ≤ t)
    (h3 : t < 4 * m + e + 11 ∨ 6 * m + e + d + 11 ≤ t)
    (hi : i0 < d) (hj : j < m) :
    t ∉ addr m e (fun k => b0 + k) i0 j := by
  intro ht
  rcases mem_addr m e b0 i0 j t ht with ⟨k, hk, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨k, hk, rfl⟩ <;>
    (try simp only [wO, wZ] at *) <;> omega

noncomputable def eR (h : ℕ → Bool) (j0 : ℕ) : Bool :=
  decide (∀ k < m, (nb m G π (labelOfBits m (ysOf m h)) j0).testBit k = h (m + k))

theorem runV_qR (h : ℕ → Bool) (hr : Ready m d e h) (j0 : ℕ) (hj0 : j0 < d) :
    runV (graphBits d G π) (qR m d e j0) h = fun w =>
      if 3 * m + e + 11 ≤ w ∧ w < 3 * m + e + 11 + m then
        xor (h w) ((nb m G π (labelOfBits m (ysOf m h)) j0).testBit (w - (3 * m + e + 11)))
      else h w := by
  unfold qR
  rw [map_eq_flatMap_single]
  set c : ℕ → ℕ → Bool := fun j w => decide (w = wR m e j) &&
    (nb m G π (labelOfBits m (ysOf m h)) j0).testBit j with hc
  rw [runV_accum _ m _ (fun h' => AgreeOut (3 * m + e + 11) (3 * m + e + 11 + m) h' h) c ?_ ?_ h
    (fun _ _ => rfl)]
  · funext w
    by_cases hw : 3 * m + e + 11 ≤ w ∧ w < 3 * m + e + 11 + m
    · rw [if_pos hw, accX_onehot]
      · congr 1
        rw [Bool.eq_iff_iff, decide_eq_true_iff]
        simp only [hc, Bool.and_eq_true, decide_eq_true_eq]
        unfold wR
        constructor
        · rintro ⟨k, hk, rfl, hb⟩; rwa [show 3 * m + e + 11 + k - (3 * m + e + 11) = k by omega]
        · intro hb; exact ⟨_, by omega, by omega, hb⟩
      · intro i _ j _ hi hj; simp only [hc, Bool.and_eq_true, decide_eq_true_eq] at hi hj
        unfold wR at hi hj; omega
    · rw [if_neg hw, accX_false]
      · simp
      · intro i hi; simp only [hc, Bool.and_eq_false_iff, decide_eq_false_iff_not]; left
        unfold wR; omega
  · intro j hj h' hh
    have hr' : Ready m d e h' := ready_of_agree m d e _ _ h h' hr hh
      (by intro k _; unfold wO; omega) (by intro s _; unfold wZ; omega) (by unfold wS; omega)
    have hys : ysOf m h' = ysOf m h := ysOf_congr m h' h (fun k _ => hh _ (by omega))
    have hq := nop_gQuery (graphBits d G π) (dflt m d e) (addr m e (wY m) j0 j) (wR m e j)
      (addr_lt m d e (2 * m) j0 j (by omega) hj0 hj)
      (by unfold wR NN; omega) (addr_nodup m e (2 * m) j0 j (by omega))
      (not_mem_addr' m d e (2 * m) j0 j (wR m e j) (by omega) (by unfold wR; omega)
        (by unfold wR; omega) (by unfold wR; omega) hj0 hj) h'
    rw [runV_singleton, hq]
    have := oracleY m d e G π h' hr' j0 j hj0 hj
    rw [this, hys, update_eq_xor]
  · intro j _ h' hh w hw
    show xor (h' w) (c j w) = h w
    rw [hh w hw]; simp only [hc]
    have : w ≠ wR m e j := by unfold wR; omega
    simp [this]

theorem runV_kR (h : ℕ → Bool) (hr : Ready m d e h) (hEqx : h (wEqx m e) = false)
    (hanc : ∀ k < m + e + 2, h (aB m d e + k) = false) (hR : ∀ k < m, h (wR m e k) = false)
    (j0 : ℕ) (hj0 : j0 < d) :
    runV (graphBits d G π) (kR m d e j0) h = fun w =>
      if 3 * m + e + 11 ≤ w ∧ w < 3 * m + e + 11 + m then
        xor ((nb m G π (labelOfBits m (ysOf m h)) j0).testBit (w - (3 * m + e + 11)))
          (h (w - (3 * m + e + 11) + m))
      else if w = wEqx m e then eR m G π h j0
      else h w := by
  unfold kR
  rw [runV_append, runV_append, runV_qR m d e G π h hr j0 hj0]
  have hcp := runV_copy (graphBits d G π) (dflt m d e) m m (3 * m + e + 11)
  unfold xorXR
  rw [show (List.range m).map (fun k => gCnot (dflt m d e) (wX m k) (wR m e k)) =
    (List.range m).map (fun k => gCnot (dflt m d e) (m + k) (3 * m + e + 11 + k)) from rfl,
    hcp _ (by unfold NN; omega) (by unfold NN; omega) (by omega)]
  have hz : zL m (wR m e) = (List.range m).map (fun r => (3 * m + e + 11 + r, (fun _ => false) r)) := rfl
  rw [hz, runV_mand_reg _ _ m (3 * m + e + 11) _ (wEqx m e) (aB m d e) _ (by unfold NN; omega)
    (by unfold wEqx NN; omega) (by unfold aB NN; omega) (by unfold wEqx; omega) (by unfold aB; omega)
    (by unfold wEqx aB; omega)]
  · funext w
    have hE1 : ¬ (3 * m + e + 11 ≤ wEqx m e ∧ wEqx m e < 3 * m + e + 11 + m) := by unfold wEqx; omega
    by_cases hw : w = wEqx m e
    · subst hw
      simp only [Function.update_self, hE1, if_false, if_true, hEqx, Bool.false_xor]
      unfold eR
      rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
      apply forall_congr'; intro k; apply forall_congr'; intro hk
      rw [if_pos (by omega), if_pos (by omega), if_neg (by omega),
        show 3 * m + e + 11 + k - (3 * m + e + 11) = k by omega,
        show k + m = m + k by omega]
      have := hR k hk; unfold wR at this; rw [this]
      cases (nb m G π (labelOfBits m (ysOf m h)) j0).testBit k <;> cases h (m + k) <;> simp
    · rw [Function.update_of_ne hw]
      by_cases hR' : 3 * m + e + 11 ≤ w ∧ w < 3 * m + e + 11 + m
      · rw [if_pos hR', if_pos hR', if_pos hR', if_neg (by omega)]
        have := hR (w - (3 * m + e + 11)) (by omega); unfold wR at this
        rw [show 3 * m + e + 11 + (w - (3 * m + e + 11)) = w by omega] at this
        rw [this, Bool.false_xor, show w - (3 * m + e + 11) + m = m + (w - (3 * m + e + 11)) by omega]
      · rw [if_neg hR', if_neg hR', if_neg hR', if_neg hw]
  · intro k hk
    have : ¬ (3 * m + e + 11 ≤ aB m d e + k ∧ aB m d e + k < 3 * m + e + 11 + m) := by unfold aB; omega
    simp only [if_neg this]; exact hanc k (by omega)

theorem runV_setJ (h : ℕ → Bool) (j0 : ℕ) :
    runV (graphBits d G π) (setJ m d e j0) h = fun w =>
      if 3 * m ≤ w ∧ w < 3 * m + e then xor (h w) (h (wEqx m e) && j0.testBit (w - 3 * m))
      else h w := by
  unfold setJ
  set c : ℕ → ℕ → Bool := fun r w => decide (w = wJ m r) && (j0.testBit r && h (wEqx m e)) with hc
  rw [runV_accum _ e _ (fun h' => AgreeOut (3 * m) (3 * m + e) h' h) c ?_ ?_ h (fun _ _ => rfl)]
  · funext w
    by_cases hw : 3 * m ≤ w ∧ w < 3 * m + e
    · rw [if_pos hw, accX_onehot]
      · congr 1
        rw [Bool.eq_iff_iff, decide_eq_true_iff]
        simp only [hc, Bool.and_eq_true, decide_eq_true_eq]
        unfold wJ
        constructor
        · rintro ⟨k, hk, rfl, hb, hE⟩
          rw [show 3 * m + k - 3 * m = k by omega]; exact ⟨hE, hb⟩
        · rintro ⟨hE, hb⟩; exact ⟨w - 3 * m, by omega, by omega, hb, hE⟩
      · intro i _ j _ hi hj; simp only [hc, Bool.and_eq_true, decide_eq_true_eq] at hi hj
        unfold wJ at hi hj; omega
    · rw [if_neg hw, accX_false]
      · simp
      · intro i hi; simp only [hc, Bool.and_eq_false_iff, decide_eq_false_iff_not]; left
        unfold wJ; omega
  · intro r hr h' hh
    have hE : h' (wEqx m e) = h (wEqx m e) := hh _ (by unfold wEqx; omega)
    by_cases hb : j0.testBit r = true
    · rw [if_pos hb, runV_singleton, nop_gCnot _ _ _ _ (by unfold wEqx NN; omega)
        (by unfold wJ NN; omega) (by unfold wEqx wJ; omega), update_eq_xor, hE]
      funext w; simp [hc, hb]
    · rw [if_neg hb]; funext w; simp only [Bool.not_eq_true] at hb; simp [hc, hb]
  · intro r _ h' hh w hw
    show xor (h' w) (c r w) = h w
    rw [hh w hw]; simp only [hc]
    have : w ≠ wJ m r := by unfold wJ; omega
    simp [this]

end sem

end G34

set_option autoImplicit false

namespace G34
open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation

section sem
variable (m d e : ℕ) (G : SimpleGraph (Fin (2 ^ m))) (π : Equiv.Perm (Fin (2 ^ m)))

theorem eR_congr (f g : ℕ → Bool) (j0 : ℕ) (hX : ∀ k < m, f (m + k) = g (m + k))
    (hY : ∀ k < m, f (2 * m + k) = g (2 * m + k)) : eR m G π f j0 = eR m G π g j0 := by
  unfold eR
  rw [ysOf_congr m f g hY]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  apply forall_congr'; intro k; apply forall_congr'; intro hk; rw [hX k hk]

theorem runV_iterR (h : ℕ → Bool) (hr : Ready m d e h) (hEqx : h (wEqx m e) = false)
    (hanc : ∀ k < m + e + 2, h (aB m d e + k) = false) (hR : ∀ k < m, h (wR m e k) = false)
    (j0 : ℕ) (hj0 : j0 < d) :
    runV (graphBits d G π) (iterR m d e j0) h = fun w => xor (h w)
      (if 3 * m ≤ w ∧ w < 3 * m + e then eR m G π h j0 && j0.testBit (w - 3 * m) else false) := by
  set hJ : ℕ → Bool := fun w => xor (h w)
      (if 3 * m ≤ w ∧ w < 3 * m + e then eR m G π h j0 && j0.testBit (w - 3 * m) else false)
    with hhJ
  have hag : AgreeOut (3 * m) (3 * m + e) hJ h := by
    intro w hw; simp only [hhJ, if_neg hw, Bool.xor_false]
  have hJr : Ready m d e hJ := ready_of_agree m d e _ _ h hJ hr hag
    (by intro k _; unfold wO; omega) (by intro s _; unfold wZ; omega) (by unfold wS; omega)
  have hJE : hJ (wEqx m e) = false := by rw [hag _ (by unfold wEqx; omega)]; exact hEqx
  have hJa : ∀ k < m + e + 2, hJ (aB m d e + k) = false := by
    intro k hk; rw [hag _ (by unfold aB; omega)]; exact hanc k hk
  have hJR : ∀ k < m, hJ (wR m e k) = false := by
    intro k hk; rw [hag _ (by unfold wR; omega)]; exact hR k hk
  have hJys : ysOf m hJ = ysOf m h := ysOf_congr m hJ h (fun k _ => hag _ (by omega))
  have hJeR : eR m G π hJ j0 = eR m G π h j0 :=
    eR_congr m G π hJ h j0 (fun k _ => hag _ (by omega)) (fun k _ => hag _ (by omega))
  have key : runV (graphBits d G π) (setJ m d e j0) (runV (graphBits d G π) (kR m d e j0) h) =
      runV (graphBits d G π) (kR m d e j0) hJ := by
    rw [runV_kR m d e G π h hr hEqx hanc hR j0 hj0, runV_setJ,
      runV_kR m d e G π hJ hJr hJE hJa hJR j0 hj0, hJys, hJeR]
    funext w
    have hE1 : ¬ (3 * m ≤ wEqx m e ∧ wEqx m e < 3 * m + e) := by unfold wEqx; omega
    have hE2 : ¬ (3 * m + e + 11 ≤ wEqx m e ∧ wEqx m e < 3 * m + e + 11 + m) := by unfold wEqx; omega
    simp only [hE2, if_false, if_true]
    by_cases hw : 3 * m ≤ w ∧ w < 3 * m + e
    · have h1 : ¬ (3 * m + e + 11 ≤ w ∧ w < 3 * m + e + 11 + m) := by omega
      have h2 : w ≠ wEqx m e := by unfold wEqx; omega
      simp only [hw, h1, h2, if_true, if_false, hhJ, and_self, ite_true, ite_false]
    · by_cases h1 : 3 * m + e + 11 ≤ w ∧ w < 3 * m + e + 11 + m
      · simp only [hw, h1, if_true, if_false, and_self, ite_true, ite_false]
        rw [hag _ (by omega)]
      · by_cases h2 : w = wEqx m e
        · subst h2; simp only [hw, h1, if_true, if_false, and_self, ite_true, ite_false]
        · simp only [hw, h1, h2, if_false, ite_false]
          rw [hag _ hw]
  unfold iterR
  rw [runV_append, runV_append, key, runV_reverse]

theorem runV_loopR (h : ℕ → Bool) (hr : Ready m d e h) (hEqx : h (wEqx m e) = false)
    (hanc : ∀ k < m + e + 2, h (aB m d e + k) = false) (hR : ∀ k < m, h (wR m e k) = false) :
    runV (graphBits d G π) (loopR m d e) h = fun w => xor (h w)
      (accX d (fun j0 w => if 3 * m ≤ w ∧ w < 3 * m + e then
        eR m G π h j0 && j0.testBit (w - 3 * m) else false) w) := by
  unfold loopR
  apply runV_accum _ d _ (fun h' => AgreeOut (3 * m) (3 * m + e) h' h) _ ?_ ?_ h (fun _ _ => rfl)
  · intro j0 hj0 h' hh
    have hr' : Ready m d e h' := ready_of_agree m d e _ _ h h' hr hh
      (by intro k _; unfold wO; omega) (by intro s _; unfold wZ; omega) (by unfold wS; omega)
    rw [runV_iterR m d e G π h' hr' (by rw [hh _ (by unfold wEqx; omega)]; exact hEqx)
      (fun k hk => by rw [hh _ (by unfold aB; omega)]; exact hanc k hk)
      (fun k hk => by rw [hh _ (by unfold wR; omega)]; exact hR k hk) j0 hj0,
      eR_congr m G π h' h j0 (fun k _ => hh _ (by omega)) (fun k _ => hh _ (by omega))]
  · intro j0 _ h' hh w hw
    show xor (h' w) _ = h w
    rw [hh w hw, if_neg hw, Bool.xor_false]

end sem

end G34

set_option autoImplicit false

namespace G34
open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation

section sem
variable (m d e : ℕ) (G : SimpleGraph (Fin (2 ^ m))) (π : Equiv.Perm (Fin (2 ^ m)))

theorem runV_onesG (f : ℕ → Bool) :
    runV (graphBits d G π) (onesG m d e) f = fun w =>
      if 4 * m + e + 11 ≤ w ∧ w < 4 * m + e + 11 + (2 * m + d) then !f w else f w := by
  unfold onesG
  rw [map_eq_flatMap_single]
  rw [runV_accum _ (2 * m + d) _ (fun _ => True) (fun k w => decide (w = wO m e k)) ?_ ?_ f trivial]
  · funext w
    by_cases hw : 4 * m + e + 11 ≤ w ∧ w < 4 * m + e + 11 + (2 * m + d)
    · rw [if_pos hw, accX_onehot]
      · have : decide (∃ i < 2 * m + d, decide (w = wO m e i) = true) = true := by
          rw [decide_eq_true_iff]; exact ⟨w - (4 * m + e + 11), by omega, by unfold wO; simp; omega⟩
        rw [this]; simp
      · intro i _ j _ hi hj; simp only [decide_eq_true_eq] at hi hj; unfold wO at hi hj; omega
    · rw [if_neg hw, accX_false]
      · simp
      · intro i hi; simp only [decide_eq_false_iff_not]; unfold wO; omega
  · intro k hk g _
    rw [runV_singleton, nop_gX _ _ _ (by unfold wO NN; omega)]
    funext w; by_cases h : w = wO m e k
    · subst h; simp
    · simp [Function.update_of_ne h, h]
  · intros; trivial

def CleanC (f : ℕ → Bool) : Prop :=
  (∀ k < 2 * m + d, f (wO m e k) = false) ∧ (∀ s < 3, f (wZ m e s) = false) ∧
    f (wS m e) = false ∧ f (wEq m e) = false ∧ f (wEqx m e) = false ∧
    (∀ k < m + e + 2, f (aB m d e + k) = false) ∧ (∀ k < m, f (wR m e k) = false) ∧
    (∀ k < m, f (wY m k) = false) ∧ (∀ r < e, f (wJ m r) = false) ∧
    f (wV m e) = false ∧ f (wSm m e) = false ∧ f (wFl m e) = false

noncomputable def vbOf (f : ℕ → Bool) : Bool := decide (posOf m d e f < d)

noncomputable def ybOf (f : ℕ → Bool) (k : ℕ) : Bool :=
  vbOf m d e f && (nb m G π (labelOfBits m (xsOf m f)) (posOf m d e f)).testBit k

noncomputable def sbOf (f : ℕ → Bool) : Bool := decide (∀ k < m, ybOf m d e G π f k = f (m + k))

noncomputable def eRv (f : ℕ → Bool) (j0 : ℕ) : Bool :=
  decide (∀ k < m, (nb m G π (labelOfBits m ((List.range m).map (ybOf m d e G π f))) j0).testBit k =
    f (m + k))

noncomputable def CV (f : ℕ → Bool) : ℕ → Bool := fun w =>
  if 4 * m + e + 11 ≤ w ∧ w < 4 * m + e + 11 + (2 * m + d) then true
  else if w = wV m e then vbOf m d e f
  else if 2 * m ≤ w ∧ w < 3 * m then ybOf m d e G π f (w - 2 * m)
  else if w = wSm m e then sbOf m d e G π f
  else if w = wFl m e then !(vbOf m d e f && !sbOf m d e G π f)
  else if 3 * m ≤ w ∧ w < 3 * m + e then
    accX d (fun j0 w => if 3 * m ≤ w ∧ w < 3 * m + e then
      eRv m d e G π f j0 && j0.testBit (w - 3 * m) else false) w
  else f w

theorem runV_compG (f : ℕ → Bool) (hf : CleanC m d e f) (hde : d ≤ 2 ^ e) :
    runV (graphBits d G π) (compG m d e) f = CV m d e G π f := by
  obtain ⟨hO, hZ, hS, hEq, hEqx, hanc, hR, hY, hJ, hV, hSm, hFl⟩ := hf
  unfold compG
  rw [runV_append, runV_append, runV_append, runV_append, runV_onesG]
  set h1 : ℕ → Bool := fun w =>
    if 4 * m + e + 11 ≤ w ∧ w < 4 * m + e + 11 + (2 * m + d) then !f w else f w with hh1
  have h1o : ∀ w, ¬ (4 * m + e + 11 ≤ w ∧ w < 4 * m + e + 11 + (2 * m + d)) → h1 w = f w := by
    intro w hw; simp only [hh1, if_neg hw]
  have hr1 : Ready m d e h1 := by
    refine ⟨fun k hk => ?_, fun s hs => ?_, ?_⟩
    · simp only [hh1]; rw [if_pos (by unfold wO; omega), hO k hk]; rfl
    · rw [h1o _ (by unfold wZ; omega)]; exact hZ s hs
    · rw [h1o _ (by unfold wS; omega)]; exact hS
  have hp1 : posOf m d e h1 = posOf m d e f := posOf_congr m d e h1 f (fun r _ => h1o _ (by unfold wI; omega))
  have hx1 : xsOf m h1 = xsOf m f := xsOf_congr m h1 f (fun k _ => h1o _ (by omega))
  rw [runV_loopY m d e G π h1 hr1 (by rw [h1o _ (by unfold wEq; omega)]; exact hEq)
    (fun k hk => by rw [h1o _ (by unfold aB; omega)]; exact hanc k hk) hde, hp1, hx1]
  set h2 : ℕ → Bool := fun w =>
    if w = wV m e then xor (h1 w) (decide (posOf m d e f < d))
    else if 2 * m ≤ w ∧ w < 3 * m then
      xor (h1 w) (decide (posOf m d e f < d) &&
        (nb m G π (labelOfBits m (xsOf m f)) (posOf m d e f)).testBit (w - 2 * m))
    else h1 w with hh2
  have h2o : ∀ w, w ≠ wV m e → ¬ (2 * m ≤ w ∧ w < 3 * m) → h2 w = h1 w := by
    intro w h1' h2'; simp only [hh2, if_neg h1', if_neg h2']
  have h2Y : ∀ k < m, h2 (2 * m + k) = ybOf m d e G π f k := by
    intro k hk
    have : 2 * m + k ≠ wV m e := by unfold wV; omega
    simp only [hh2, if_neg this, if_pos (show 2 * m ≤ 2 * m + k ∧ 2 * m + k < 3 * m by omega)]
    rw [h1o _ (by omega), show 2 * m + k - 2 * m = k by omega]
    have := hY k hk; unfold wY at this; rw [this, Bool.false_xor]; rfl
  have h2X : ∀ k < m, h2 (m + k) = f (m + k) := by
    intro k hk; rw [h2o _ (by unfold wV; omega) (by omega), h1o _ (by omega)]
  rw [runV_sameG m d e G π h2 (by rw [h2o _ (by unfold wSm wV; omega) (by unfold wSm; omega),
      h1o _ (by unfold wSm; omega)]; exact hSm)
    (fun k hk => by rw [h2o _ (by unfold aB wV; omega) (by unfold aB; omega),
      h1o _ (by unfold aB; omega)]; exact hanc k hk)]
  have hsb : decide (∀ k < m, h2 (2 * m + k) = h2 (m + k)) = sbOf m d e G π f := by
    unfold sbOf
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    apply forall_congr'; intro k; apply forall_congr'; intro hk; rw [h2Y k hk, h2X k hk]
  rw [hsb]
  set h3 := Function.update h2 (wSm m e) (sbOf m d e G π f) with hh3
  have hFlne : wFl m e ≠ wSm m e := by unfold wFl wSm; omega
  rw [runV_flG m d e G π h3 (by rw [hh3, Function.update_of_ne hFlne,
      h2o _ (by unfold wFl wV; omega) (by unfold wFl; omega), h1o _ (by unfold wFl; omega)]; exact hFl)
    (fun k hk => by rw [hh3, Function.update_of_ne (by unfold aB wSm; omega),
      h2o _ (by unfold aB wV; omega) (by unfold aB; omega),
      h1o _ (by unfold aB; omega)]; exact hanc k hk)]
  have h3V : h3 (wV m e) = vbOf m d e f := by
    rw [hh3, Function.update_of_ne (by unfold wV wSm; omega)]
    simp only [hh2, if_true]; rw [h1o _ (by unfold wV; omega), hV, Bool.false_xor]; rfl
  have h3S : h3 (wSm m e) = sbOf m d e G π f := by rw [hh3, Function.update_self]
  rw [h3V, h3S]
  set h4 := Function.update h3 (wFl m e) (!(vbOf m d e f && !sbOf m d e G π f)) with hh4
  have h4o : ∀ w, w ≠ wFl m e → w ≠ wSm m e → w ≠ wV m e → ¬ (2 * m ≤ w ∧ w < 3 * m) →
      ¬ (4 * m + e + 11 ≤ w ∧ w < 4 * m + e + 11 + (2 * m + d)) → h4 w = f w := by
    intro w a1 a2 a3 a4 a5
    rw [hh4, Function.update_of_ne a1, hh3, Function.update_of_ne a2, h2o _ a3 a4, h1o _ a5]
  have hr4 : Ready m d e h4 := by
    refine ⟨fun k hk => ?_, fun s hs => ?_, ?_⟩
    · rw [hh4, Function.update_of_ne (by unfold wO wFl; omega), hh3,
        Function.update_of_ne (by unfold wO wSm; omega),
        h2o _ (by unfold wO wV; omega) (by unfold wO; omega)]; exact hr1.1 k hk
    · rw [h4o _ (by unfold wZ wFl; omega) (by unfold wZ wSm; omega) (by unfold wZ wV; omega)
        (by unfold wZ; omega) (by unfold wZ; omega)]; exact hZ s hs
    · rw [h4o _ (by unfold wS wFl; omega) (by unfold wS wSm; omega) (by unfold wS wV; omega)
        (by unfold wS; omega) (by unfold wS; omega)]; exact hS
  rw [runV_loopR m d e G π h4 hr4
    (by rw [h4o _ (by unfold wEqx wFl; omega) (by unfold wEqx wSm; omega)
      (by unfold wEqx wV; omega) (by unfold wEqx; omega) (by unfold wEqx; omega)]; exact hEqx)
    (fun k hk => by rw [h4o _ (by unfold aB wFl; omega) (by unfold aB wSm; omega)
      (by unfold aB wV; omega) (by unfold aB; omega) (by unfold aB; omega)]; exact hanc k hk)
    (fun k hk => by rw [h4o _ (by unfold wR wFl; omega) (by unfold wR wSm; omega)
      (by unfold wR wV; omega) (by unfold wR; omega) (by unfold wR; omega)]; exact hR k hk)]
  have heR : ∀ j0, eR m G π h4 j0 = eRv m d e G π f j0 := by
    intro j0
    unfold eR eRv
    have hys : ysOf m h4 = (List.range m).map (ybOf m d e G π f) := by
      unfold ysOf; apply List.map_congr_left; intro k hk; simp only [List.mem_range] at hk
      rw [hh4, Function.update_of_ne (by unfold wFl; omega), hh3,
        Function.update_of_ne (by unfold wSm; omega), h2Y k hk]
    rw [hys, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    apply forall_congr'; intro k; apply forall_congr'; intro hk
    rw [h4o _ (by unfold wFl; omega) (by unfold wSm; omega) (by unfold wV; omega) (by omega)
      (by omega)]
  simp only [heR]
  funext w
  unfold CV
  by_cases hJr : 3 * m ≤ w ∧ w < 3 * m + e
  · have a1 : ¬ (4 * m + e + 11 ≤ w ∧ w < 4 * m + e + 11 + (2 * m + d)) := by omega
    have a2 : w ≠ wV m e := by unfold wV; omega
    have a3 : ¬ (2 * m ≤ w ∧ w < 3 * m) := by omega
    have a4 : w ≠ wSm m e := by unfold wSm; omega
    have a5 : w ≠ wFl m e := by unfold wFl; omega
    rw [if_neg a1, if_neg a2, if_neg a3, if_neg a4, if_neg a5, if_pos hJr,
      h4o w a5 a4 a2 a3 a1]
    have := hJ (w - 3 * m) (by omega); unfold wJ at this
    rw [show 3 * m + (w - 3 * m) = w by omega] at this
    rw [this, Bool.false_xor]
  · rw [accX_false _ _ _ (fun i _ => by simp only [if_neg hJr]), Bool.xor_false]
    by_cases a1 : 4 * m + e + 11 ≤ w ∧ w < 4 * m + e + 11 + (2 * m + d)
    · rw [if_pos a1, hh4, Function.update_of_ne (by unfold wFl; omega), hh3,
        Function.update_of_ne (by unfold wSm; omega), h2o _ (by unfold wV; omega) (by omega)]
      simp only [hh1, if_pos a1]
      have := hO (w - (4 * m + e + 11)) (by omega); unfold wO at this
      rw [show 4 * m + e + 11 + (w - (4 * m + e + 11)) = w by omega] at this
      rw [this]; rfl
    · rw [if_neg a1]
      by_cases a2 : w = wV m e
      · subst a2; rw [if_pos rfl, hh4, Function.update_of_ne (by unfold wV wFl; omega), h3V]
      · rw [if_neg a2]
        by_cases a3 : 2 * m ≤ w ∧ w < 3 * m
        · rw [if_pos a3, hh4, Function.update_of_ne (by unfold wFl; omega), hh3,
            Function.update_of_ne (by unfold wSm; omega)]
          have := h2Y (w - 2 * m) (by omega)
          rwa [show 2 * m + (w - 2 * m) = w by omega] at this
        · rw [if_neg a3]
          by_cases a4 : w = wSm m e
          · subst a4; rw [if_pos rfl, hh4, Function.update_of_ne (by unfold wSm wFl; omega), h3S]
          · rw [if_neg a4]
            by_cases a5 : w = wFl m e
            · subst a5; rw [if_pos rfl, hh4, Function.update_self]
            · rw [if_neg a5, if_neg hJr, h4o w a5 a4 a2 a3 a1]

end sem

end G34

set_option autoImplicit false

namespace G34
open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation

section sem
variable (m d e : ℕ) (G : SimpleGraph (Fin (2 ^ m))) (π : Equiv.Perm (Fin (2 ^ m)))

theorem runV_fred (O : Oracle) (a b : ℕ) (ha : a < NN m d e) (hb : b < NN m d e) (hab : a ≠ b)
    (hta : wT m e ≠ a) (htb : wT m e ≠ b) (h : ℕ → Bool) :
    runV O (fred m d e a b) h = fun w =>
      if w = a then (if h (wT m e) then h b else h a)
      else if w = b then (if h (wT m e) then h a else h b) else h w := by
  have hT : wT m e < NN m d e := by unfold wT NN; omega
  unfold fred
  rw [runV_cons, runV_cons, runV_singleton, nop_gCnot _ _ _ _ hb ha (Ne.symm hab),
    nop_gToff _ _ _ _ _ hT ha hb hta htb hab, nop_gCnot _ _ _ _ hb ha (Ne.symm hab)]
  funext w
  simp only [Function.update_apply, if_neg (Ne.symm hab), if_neg hab, if_neg hta, if_neg htb,
    if_neg (Ne.symm hta), if_neg (Ne.symm htb)]
  by_cases h1 : w = a
  · subst h1
    simp only [if_true, if_neg hab, if_neg (Ne.symm hab)]
    cases h (wT m e) <;> cases h w <;> cases h b <;> rfl
  · by_cases h2 : w = b
    · subst h2; simp only [if_neg h1, if_true]
      cases h (wT m e) <;> cases h a <;> cases h w <;> rfl
    · simp only [if_neg h1, if_neg h2]

theorem runV_swapReg (O : Oracle) (K a0 b0 : ℕ) (ha : a0 + K ≤ NN m d e) (hb : b0 + K ≤ NN m d e)
    (hab : a0 + K ≤ b0 ∨ b0 + K ≤ a0) (hta : wT m e < a0 ∨ a0 + K ≤ wT m e)
    (htb : wT m e < b0 ∨ b0 + K ≤ wT m e) (h : ℕ → Bool) :
    runV O ((List.range K).flatMap (fun k => fred m d e (a0 + k) (b0 + k))) h = fun w =>
      if h (wT m e) then
        (if a0 ≤ w ∧ w < a0 + K then h (w - a0 + b0)
         else if b0 ≤ w ∧ w < b0 + K then h (w - b0 + a0) else h w)
      else h w := by
  induction K with
  | zero =>
    funext w
    simp only [List.range_zero, List.flatMap_nil, runV_nil]
    split_ifs <;> first | rfl | (exfalso; omega)
  | succ K ih =>
    rw [List.range_succ, List.flatMap_append, runV_append, ih (by omega) (by omega) (by omega)
      (by omega) (by omega), List.flatMap_singleton,
      runV_fred m d e O _ _ (by omega) (by omega) (by omega) (by omega) (by omega)]
    funext w
    have hT : ¬ (a0 ≤ wT m e ∧ wT m e < a0 + K) := by omega
    have hT' : ¬ (b0 ≤ wT m e ∧ wT m e < b0 + K) := by omega
    simp only [hT, hT', if_false, ite_self]
    cases hTv : h (wT m e)
    · simp only [Bool.false_eq_true, if_false]
      by_cases h1 : w = a0 + K
      · subst h1; simp [hTv]
      · by_cases h2 : w = b0 + K
        · subst h2; simp only [h1, if_false, if_true]
        · simp [h1, h2]
    · simp only [if_true]
      have e1 : ¬ (a0 ≤ a0 + K ∧ a0 + K < a0 + K) := by omega
      have e2 : ¬ (b0 ≤ a0 + K ∧ a0 + K < b0 + K) := by omega
      have e3 : ¬ (a0 ≤ b0 + K ∧ b0 + K < a0 + K) := by omega
      have e4 : ¬ (b0 ≤ b0 + K ∧ b0 + K < b0 + K) := by omega
      by_cases h1 : w = a0 + K
      · subst h1
        simp only [if_true, e3, e4, if_false, if_pos (show a0 ≤ a0 + K ∧ a0 + K < a0 + (K + 1) by omega)]
        congr 1; omega
      · by_cases h2 : w = b0 + K
        · subst h2
          have : b0 + K ≠ a0 + K := h1
          simp only [this, if_true, if_false, e1, e2,
            if_neg (show ¬ (a0 ≤ b0 + K ∧ b0 + K < a0 + (K + 1)) by omega),
            if_pos (show b0 ≤ b0 + K ∧ b0 + K < b0 + (K + 1) by omega)]
          congr 1; omega
        · simp only [h1, h2, if_false]
          by_cases h3 : a0 ≤ w ∧ w < a0 + K
          · rw [if_pos h3, if_pos (by omega)]
          · rw [if_neg h3, if_neg (show ¬ (a0 ≤ w ∧ w < a0 + (K + 1)) by omega)]
            by_cases h4 : b0 ≤ w ∧ w < b0 + K
            · rw [if_pos h4, if_pos (by omega)]
            · rw [if_neg h4, if_neg (show ¬ (b0 ≤ w ∧ w < b0 + (K + 1)) by omega)]

end sem

end G34

set_option autoImplicit false

namespace G34
open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation

section sem
variable (m d e : ℕ) (G : SimpleGraph (Fin (2 ^ m))) (π : Equiv.Perm (Fin (2 ^ m)))

theorem runV_tG (O : Oracle) (h : ℕ → Bool) (hanc : ∀ k < m + e + 2, h (aB m d e + k) = false) :
    runV O (tG m d e) h =
      Function.update h (wT m e) (xor (h (wT m e)) (h (wC m d e) && !h (wFl m e))) := by
  unfold tG
  rw [runV_mand _ _ _ _ _ _
    (by intro w hw; simp at hw; rcases hw with rfl | rfl <;> simp only [wC, wFl, NN] <;> omega)
    (by unfold wT NN; omega) (by unfold aB NN; simp; omega) (by simp; unfold wC wFl; omega)
    (by simp; unfold wC wFl wT; omega)
    (by intro k hk; simp at hk ⊢; unfold aB wC wFl; omega)
    (by intro k hk; simp at hk; unfold aB wT; omega)
    (by intro k hk; simp at hk; exact hanc k (by omega))]
  simp [litv]

theorem runV_swaps (O : Oracle) (g : ℕ → Bool) :
    runV O ((List.range e).flatMap (fun r => fred m d e (7 * m + 2 * e + d + 14 + r) (3 * m + r)))
      (runV O ((List.range m).flatMap (fun k => fred m d e (m + k) (2 * m + k))) g) = fun w =>
      if g (wT m e) then
        (if m ≤ w ∧ w < m + m then g (w - m + 2 * m)
         else if 2 * m ≤ w ∧ w < 2 * m + m then g (w - 2 * m + m)
         else if 7 * m + 2 * e + d + 14 ≤ w ∧ w < 7 * m + 2 * e + d + 14 + e then
           g (w - (7 * m + 2 * e + d + 14) + 3 * m)
         else if 3 * m ≤ w ∧ w < 3 * m + e then g (w - 3 * m + (7 * m + 2 * e + d + 14))
         else g w)
      else g w := by
  rw [runV_swapReg m d e O m m (2 * m) (by unfold NN; omega) (by unfold NN; omega) (by omega)
      (by unfold wT; omega) (by unfold wT; omega),
    runV_swapReg m d e O e (7 * m + 2 * e + d + 14) (3 * m) (by unfold NN; omega)
      (by unfold NN; omega) (by omega) (by unfold wT; omega) (by unfold wT; omega)]
  have nT1 : ¬ (m ≤ wT m e ∧ wT m e < m + m) := by unfold wT; omega
  have nT2 : ¬ (2 * m ≤ wT m e ∧ wT m e < 2 * m + m) := by unfold wT; omega
  funext w
  simp only [nT1, nT2, if_false, ite_self]
  cases hg : g (wT m e)
  · simp only [Bool.false_eq_true, if_false]
  · simp only [if_true]
    by_cases a1 : m ≤ w ∧ w < m + m
    · rw [if_neg (by omega), if_neg (by omega), if_pos a1, if_pos a1]
    · by_cases a2 : 2 * m ≤ w ∧ w < 2 * m + m
      · rw [if_neg (by omega), if_neg (by omega), if_neg a1, if_pos a2, if_neg a1, if_pos a2]
      · by_cases a3 : 7 * m + 2 * e + d + 14 ≤ w ∧ w < 7 * m + 2 * e + d + 14 + e
        · rw [if_pos a3, if_neg (by omega), if_neg (by omega), if_neg a1, if_neg a2, if_pos a3]
        · by_cases a4 : 3 * m ≤ w ∧ w < 3 * m + e
          · rw [if_neg a3, if_pos a4, if_neg (by omega), if_neg (by omega), if_neg a1, if_neg a2,
              if_neg a3, if_pos a4]
          · rw [if_neg a3, if_neg a4, if_neg a1, if_neg a2, if_neg a1, if_neg a2, if_neg a3,
              if_neg a4]

theorem runV_actG (O : Oracle) (h : ℕ → Bool) (hT : h (wT m e) = false)
    (hanc : ∀ k < m + e + 2, h (aB m d e + k) = false) :
    runV O (actG m d e) h = fun w =>
      if w = wB m e then xor (h w) (h (wC m d e) && h (wFl m e))
      else if (h (wC m d e) && !h (wFl m e)) then
        (if m ≤ w ∧ w < m + m then h (w - m + 2 * m)
         else if 2 * m ≤ w ∧ w < 2 * m + m then h (w - 2 * m + m)
         else if 7 * m + 2 * e + d + 14 ≤ w ∧ w < 7 * m + 2 * e + d + 14 + e then
           h (w - (7 * m + 2 * e + d + 14) + 3 * m)
         else if 3 * m ≤ w ∧ w < 3 * m + e then h (w - 3 * m + (7 * m + 2 * e + d + 14))
         else h w)
      else h w := by
  unfold actG
  rw [runV_append, runV_append, runV_append, runV_append, runV_tG m d e O h hanc, hT,
    Bool.false_xor]
  set t := (h (wC m d e) && !h (wFl m e)) with ht
  rw [show (List.range m).flatMap (fun k => fred m d e (wX m k) (wY m k)) =
      (List.range m).flatMap (fun k => fred m d e (m + k) (2 * m + k)) from rfl,
    show (List.range e).flatMap (fun r => fred m d e (wI m d e r) (wJ m r)) =
      (List.range e).flatMap (fun r => fred m d e (7 * m + 2 * e + d + 14 + r) (3 * m + r)) from rfl,
    runV_swaps m d e O, Function.update_self]
  have hTN : wT m e < NN m d e := by unfold wT NN; omega
  have hCN : wC m d e < NN m d e := by unfold wC NN; omega
  have hFN : wFl m e < NN m d e := by unfold wFl NN; omega
  have hBN : wB m e < NN m d e := by unfold wB NN; omega
  set S := (fun w => if t = true then
        (if m ≤ w ∧ w < m + m then Function.update h (wT m e) t (w - m + 2 * m)
         else if 2 * m ≤ w ∧ w < 2 * m + m then Function.update h (wT m e) t (w - 2 * m + m)
         else if 7 * m + 2 * e + d + 14 ≤ w ∧ w < 7 * m + 2 * e + d + 14 + e then
           Function.update h (wT m e) t (w - (7 * m + 2 * e + d + 14) + 3 * m)
         else if 3 * m ≤ w ∧ w < 3 * m + e then
           Function.update h (wT m e) t (w - 3 * m + (7 * m + 2 * e + d + 14))
         else Function.update h (wT m e) t w)
      else Function.update h (wT m e) t w) with hS
  rw [runV_singleton, nop_gToff _ _ _ _ _ hCN hFN hBN (by unfold wC wFl; omega)
    (by unfold wC wB; omega) (by unfold wFl wB; omega)]
  have Sout : ∀ w, ¬ (m ≤ w ∧ w < m + m) → ¬ (2 * m ≤ w ∧ w < 2 * m + m) →
      ¬ (7 * m + 2 * e + d + 14 ≤ w ∧ w < 7 * m + 2 * e + d + 14 + e) →
      ¬ (3 * m ≤ w ∧ w < 3 * m + e) → S w = Function.update h (wT m e) t w := by
    intro w a1 a2 a3 a4; simp only [hS, if_neg a1, if_neg a2, if_neg a3, if_neg a4, ite_self]
  have SC : S (wC m d e) = h (wC m d e) := by
    rw [Sout _ (by unfold wC; omega) (by unfold wC; omega) (by unfold wC; omega)
      (by unfold wC; omega), Function.update_of_ne (by unfold wC wT; omega)]
  have SF : S (wFl m e) = h (wFl m e) := by
    rw [Sout _ (by unfold wFl; omega) (by unfold wFl; omega) (by unfold wFl; omega)
      (by unfold wFl; omega), Function.update_of_ne (by unfold wFl wT; omega)]
  have SB : S (wB m e) = h (wB m e) := by
    rw [Sout _ (by unfold wB; omega) (by unfold wB; omega) (by unfold wB; omega)
      (by unfold wB; omega), Function.update_of_ne (by unfold wB wT; omega)]
  have ST : S (wT m e) = t := by
    rw [Sout _ (by unfold wT; omega) (by unfold wT; omega) (by unfold wT; omega)
      (by unfold wT; omega), Function.update_self]
  rw [runV_tG m d e O _ ?_]
  · have hBT : wB m e ≠ wT m e := by unfold wB wT; omega
    have hCB : wC m d e ≠ wB m e := by unfold wB wC; omega
    have hFB : wFl m e ≠ wB m e := by unfold wB wFl; omega
    have hCT : wC m d e ≠ wT m e := by unfold wC wT; omega
    have hFT : wFl m e ≠ wT m e := by unfold wFl wT; omega
    rw [Function.update_of_ne hCB, Function.update_of_ne hFB, Function.update_of_ne hBT.symm, ST, SC, SF, SB, ← ht, Bool.xor_self]
    funext w
    by_cases hwT : w = wT m e
    · subst hwT
      rw [Function.update_self, if_neg hBT.symm]
      have n1 : ¬ (m ≤ wT m e ∧ wT m e < m + m) := by unfold wT; omega
      have n2 : ¬ (2 * m ≤ wT m e ∧ wT m e < 2 * m + m) := by unfold wT; omega
      have n3 : ¬ (7 * m + 2 * e + d + 14 ≤ wT m e ∧ wT m e < 7 * m + 2 * e + d + 14 + e) := by
        unfold wT; omega
      have n4 : ¬ (3 * m ≤ wT m e ∧ wT m e < 3 * m + e) := by unfold wT; omega
      simp only [n1, n2, n3, n4, if_false, ite_self, hT]
    · rw [Function.update_of_ne hwT]
      by_cases hwB : w = wB m e
      · subst hwB; rw [Function.update_self, if_pos rfl]
      · rw [Function.update_of_ne hwB, if_neg hwB]
        simp only [hS]
        rcases Bool.eq_false_or_eq_true t with htt | htt
        rotate_left
        · simp only [htt, Bool.false_eq_true, if_false]; rw [Function.update_of_ne hwT]
        · simp only [htt, if_true]
          by_cases a1 : m ≤ w ∧ w < m + m
          · rw [if_pos a1, if_pos a1, Function.update_of_ne (by unfold wT; omega)]
          · rw [if_neg a1, if_neg a1]
            by_cases a2 : 2 * m ≤ w ∧ w < 2 * m + m
            · rw [if_pos a2, if_pos a2, Function.update_of_ne (by unfold wT; omega)]
            · rw [if_neg a2, if_neg a2]
              by_cases a3 : 7 * m + 2 * e + d + 14 ≤ w ∧ w < 7 * m + 2 * e + d + 14 + e
              · rw [if_pos a3, if_pos a3, Function.update_of_ne (by unfold wT; omega)]
              · rw [if_neg a3, if_neg a3]
                by_cases a4 : 3 * m ≤ w ∧ w < 3 * m + e
                · rw [if_pos a4, if_pos a4, Function.update_of_ne (by unfold wT; omega)]
                · rw [if_neg a4, if_neg a4, Function.update_of_ne hwT]
  · intro k hk
    rw [Function.update_of_ne (by unfold aB wB; omega)]
    rw [Sout _ (by unfold aB; omega) (by unfold aB; omega) (by unfold aB; omega)
      (by unfold aB; omega), Function.update_of_ne (by unfold aB wT; omega)]
    exact hanc k hk

end sem

end G34

set_option autoImplicit false

namespace G34
open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation

section gr
variable (m : ℕ) (G : SimpleGraph (Fin (2 ^ m))) (π : Equiv.Perm (Fin (2 ^ m)))

noncomputable def nbL (x : Fin (2 ^ m)) : List (Fin (2 ^ m)) := by
  classical
  exact (Finset.univ.filter fun y => G.Adj (π.symm x) (π.symm y)).sort (· ≤ ·)

theorem graphQuery_eq (x : Fin (2 ^ m)) (i : ℕ) : graphQuery G π x i = (nbL m G π x).getD i x := rfl

theorem mem_nbL (x y : Fin (2 ^ m)) : y ∈ nbL m G π x ↔ G.Adj (π.symm x) (π.symm y) := by
  classical
  unfold nbL
  rw [Finset.mem_sort]
  simp

theorem nbL_nodup (x : Fin (2 ^ m)) : (nbL m G π x).Nodup := by
  classical
  unfold nbL; exact Finset.sort_nodup _ _

theorem nbL_length_le (x : Fin (2 ^ m)) : (nbL m G π x).length ≤ maxDegree G := by
  classical
  have h1 : (nbL m G π x).length = Nat.card {u : Fin (2 ^ m) // G.Adj (π.symm x) u} := by
    unfold nbL
    rw [Finset.length_sort, Nat.card_eq_fintype_card, Fintype.card_subtype]
    apply Finset.card_equiv π.symm
    intro i; simp
  rw [h1]
  unfold maxDegree
  exact le_ciSup (f := fun v => Nat.card {u : Fin (2 ^ m) // G.Adj v u}) (Set.finite_range _).bddAbove _

theorem nbL_getElem_adj (x : Fin (2 ^ m)) (i : ℕ) (hi : i < (nbL m G π x).length) :
    G.Adj (π.symm x) (π.symm ((nbL m G π x)[i])) :=
  (mem_nbL m G π x _).1 (List.getElem_mem hi)

theorem nbL_getElem_ne (x : Fin (2 ^ m)) (i : ℕ) (hi : i < (nbL m G π x).length) :
    (nbL m G π x)[i] ≠ x := by
  intro h
  have := nbL_getElem_adj m G π x i hi
  rw [h] at this
  exact G.irrefl this

theorem graphQuery_lt (x : Fin (2 ^ m)) (i : ℕ) (hi : i < (nbL m G π x).length) :
    graphQuery G π x i = (nbL m G π x)[i] := by
  rw [graphQuery_eq, List.getD_eq_getElem _ _ hi]

theorem graphQuery_ge (x : Fin (2 ^ m)) (i : ℕ) (hi : (nbL m G π x).length ≤ i) :
    graphQuery G π x i = x := by
  rw [graphQuery_eq, List.getD_eq_default _ _ hi]

theorem graphQuery_ne_iff (x : Fin (2 ^ m)) (i : ℕ) :
    graphQuery G π x i ≠ x ↔ i < (nbL m G π x).length := by
  constructor
  · intro h; by_contra h'; exact h (graphQuery_ge m G π x i (by omega))
  · intro h; rw [graphQuery_lt m G π x i h]; exact nbL_getElem_ne m G π x i h

noncomputable def ridx (x : Fin (2 ^ m)) (i : ℕ) : ℕ :=
  (nbL m G π (graphQuery G π x i)).idxOf x

theorem mem_nbL_partner (x : Fin (2 ^ m)) (i : ℕ) (hi : i < (nbL m G π x).length) :
    x ∈ nbL m G π (graphQuery G π x i) := by
  rw [mem_nbL, graphQuery_lt m G π x i hi]
  exact (nbL_getElem_adj m G π x i hi).symm

theorem ridx_lt (x : Fin (2 ^ m)) (i : ℕ) (hi : i < (nbL m G π x).length) :
    ridx m G π x i < (nbL m G π (graphQuery G π x i)).length :=
  List.idxOf_lt_length_iff.2 (mem_nbL_partner m G π x i hi)

theorem graphQuery_ridx (x : Fin (2 ^ m)) (i : ℕ) (hi : i < (nbL m G π x).length) :
    graphQuery G π (graphQuery G π x i) (ridx m G π x i) = x := by
  rw [graphQuery_lt m G π _ _ (ridx_lt m G π x i hi)]
  exact List.getElem_idxOf _

theorem graphQuery_inj (x : Fin (2 ^ m)) (i j : ℕ) (hi : i < (nbL m G π x).length)
    (hj : j < (nbL m G π x).length) (h : graphQuery G π x i = graphQuery G π x j) : i = j := by
  rw [graphQuery_lt m G π x i hi, graphQuery_lt m G π x j hj] at h
  exact (List.Nodup.getElem_inj_iff (nbL_nodup m G π x)).1 h

theorem ridx_ridx (x : Fin (2 ^ m)) (i : ℕ) (hi : i < (nbL m G π x).length) :
    ridx m G π (graphQuery G π x i) (ridx m G π x i) = i := by
  have h1 := ridx_lt m G π x i hi
  set y := graphQuery G π x i with hy
  set j := ridx m G π x i with hj
  have hyx : graphQuery G π y j = x := graphQuery_ridx m G π x i hi
  have h2 := ridx_lt m G π y j h1
  have h3 : graphQuery G π x (ridx m G π y j) = y := by
    have := graphQuery_ridx m G π y j h1
    rw [hyx] at this; exact this
  rw [hyx] at h2
  exact graphQuery_inj m G π x _ _ h2 hi (by rw [h3])

end gr

end G34

set_option autoImplicit false

namespace G34
open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation

theorem testBit_ext_lt (m a b : ℕ) (ha : a < 2 ^ m) (hb : b < 2 ^ m) :
    (∀ k < m, a.testBit k = b.testBit k) ↔ a = b := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < m
    · exact h k hk
    · have h2 : 2 ^ m ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [Nat.testBit_eq_false_of_lt (by omega), Nat.testBit_eq_false_of_lt (by omega)]
  · rintro rfl k _; rfl

section sem
variable (m d e : ℕ) (G : SimpleGraph (Fin (2 ^ m))) (π : Equiv.Perm (Fin (2 ^ m)))

theorem label_bits (y : Fin (2 ^ m)) :
    labelOfBits m ((List.range m).map (fun k => y.val.testBit k)) = y :=
  Fin.ext (by rw [labelOfBits_val, labelValue_bits m y.val y.2])

noncomputable def xlOf (f : ℕ → Bool) : Fin (2 ^ m) := labelOfBits m (xsOf m f)

theorem xlOf_testBit (f : ℕ → Bool) (k : ℕ) (hk : k < m) : (xlOf m f).val.testBit k = f (m + k) := by
  unfold xlOf xsOf
  rw [labelOfBits_val, testBit_labelValue, getD_range_map _ _ _ hk]

abbrev Unfl (f : ℕ → Bool) : Prop := posOf m d e f < (nbL m G π (xlOf m f)).length

noncomputable def yOf (f : ℕ → Bool) : Fin (2 ^ m) := graphQuery G π (xlOf m f) (posOf m d e f)
noncomputable def rOf (f : ℕ → Bool) : ℕ := ridx m G π (xlOf m f) (posOf m d e f)

variable {m d e G π}

theorem vbOf_true (hdeg : maxDegree G ≤ d) (f : ℕ → Bool) (hu : Unfl m d e G π f) :
    vbOf m d e f = true := by
  unfold vbOf; rw [decide_eq_true_iff]
  have := nbL_length_le m G π (xlOf m f); unfold Unfl at hu; omega

theorem ybOf_vb (f : ℕ → Bool) (hv : vbOf m d e f = true) (k : ℕ) :
    ybOf m d e G π f k = (yOf m d e G π f).val.testBit k := by
  unfold ybOf; rw [hv, Bool.true_and]; rfl

theorem sbOf_vb (f : ℕ → Bool) (hv : vbOf m d e f = true) :
    sbOf m d e G π f = decide (yOf m d e G π f = xlOf m f) := by
  unfold sbOf
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, ← Fin.val_inj,
    ← testBit_ext_lt m _ _ (yOf m d e G π f).2 (xlOf m f).2]
  apply forall_congr'; intro k; apply forall_congr'; intro hk
  rw [ybOf_vb f hv, xlOf_testBit m f k hk]

theorem flag_eq (hdeg : maxDegree G ≤ d) (f : ℕ → Bool) :
    (!(vbOf m d e f && !sbOf m d e G π f)) = !decide (Unfl m d e G π f) := by
  by_cases hu : Unfl m d e G π f
  · rw [decide_eq_true hu, vbOf_true hdeg f hu, sbOf_vb f (vbOf_true hdeg f hu)]
    have : yOf m d e G π f ≠ xlOf m f := (graphQuery_ne_iff m G π _ _).2 hu
    rw [decide_eq_false this]; rfl
  · rw [decide_eq_false hu]
    cases hv : vbOf m d e f
    · rfl
    · rw [sbOf_vb f hv]
      have : yOf m d e G π f = xlOf m f := by
        by_contra h; exact hu ((graphQuery_ne_iff m G π _ _).1 h)
      rw [decide_eq_true this]; rfl

theorem ybList_unfl (f : ℕ → Bool) (hv : vbOf m d e f = true) :
    labelOfBits m ((List.range m).map (ybOf m d e G π f)) = yOf m d e G π f := by
  rw [show (List.range m).map (ybOf m d e G π f) =
    (List.range m).map (fun k => (yOf m d e G π f).val.testBit k) from
    List.map_congr_left (fun k _ => ybOf_vb f hv k), label_bits]

theorem eRv_unfl (f : ℕ → Bool) (hv : vbOf m d e f = true) (j0 : ℕ) :
    eRv m d e G π f j0 = decide (graphQuery G π (yOf m d e G π f) j0 = xlOf m f) := by
  unfold eRv
  rw [ybList_unfl f hv, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, ← Fin.val_inj,
    ← testBit_ext_lt m _ _ (graphQuery G π _ j0).2 (xlOf m f).2]
  apply forall_congr'; intro k; apply forall_congr'; intro hk
  rw [xlOf_testBit m f k hk]; rfl

theorem accJ_unfl (hdeg : maxDegree G ≤ d) (f : ℕ → Bool) (hu : Unfl m d e G π f) (w : ℕ)
    (hw : 3 * m ≤ w ∧ w < 3 * m + e) :
    accX d (fun j0 w => if 3 * m ≤ w ∧ w < 3 * m + e then
      eRv m d e G π f j0 && j0.testBit (w - 3 * m) else false) w =
      (rOf m d e G π f).testBit (w - 3 * m) := by
  have hv := vbOf_true hdeg f hu
  have hyx : yOf m d e G π f ≠ xlOf m f := (graphQuery_ne_iff m G π _ _).2 hu
  have hr := ridx_lt m G π _ _ hu
  have hrd : rOf m d e G π f < d := by
    have := nbL_length_le m G π (yOf m d e G π f); unfold rOf; unfold yOf at this; omega
  have key : ∀ j0 < d, eRv m d e G π f j0 = true → j0 = rOf m d e G π f := by
    intro j0 _ hj
    rw [eRv_unfl f hv, decide_eq_true_iff] at hj
    have hjl : j0 < (nbL m G π (yOf m d e G π f)).length := by
      rw [← graphQuery_ne_iff, hj]; exact hyx.symm
    exact graphQuery_inj m G π _ _ _ hjl hr (by rw [hj]; exact (graphQuery_ridx m G π _ _ hu).symm)
  have hrt : eRv m d e G π f (rOf m d e G π f) = true := by
    rw [eRv_unfl f hv, decide_eq_true_iff]; exact graphQuery_ridx m G π _ _ hu
  rw [accX_onehot]
  · simp only [if_pos hw]
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    constructor
    · rintro ⟨j0, hj0, h⟩
      rw [Bool.and_eq_true] at h
      rw [← key j0 hj0 h.1]; exact h.2
    · intro h; exact ⟨_, hrd, by rw [hrt, h]; rfl⟩
  · intro i hi j hj h1 h2
    simp only [if_pos hw, Bool.and_eq_true] at h1 h2
    rw [key i hi h1.1, key j hj h2.1]

end sem

end G34

set_option autoImplicit false

namespace G34
open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation

section sem
variable (m d e : ℕ) (G : SimpleGraph (Fin (2 ^ m))) (π : Equiv.Perm (Fin (2 ^ m)))

noncomputable def CVu (f : ℕ → Bool) : ℕ → Bool := fun w =>
  if 4 * m + e + 11 ≤ w ∧ w < 4 * m + e + 11 + (2 * m + d) then true
  else if w = wV m e then true
  else if 2 * m ≤ w ∧ w < 3 * m then (yOf m d e G π f).val.testBit (w - 2 * m)
  else if w = wSm m e then false
  else if w = wFl m e then false
  else if 3 * m ≤ w ∧ w < 3 * m + e then (rOf m d e G π f).testBit (w - 3 * m)
  else f w

noncomputable def Fu (f : ℕ → Bool) : ℕ → Bool := fun w =>
  if m ≤ w ∧ w < m + m then (yOf m d e G π f).val.testBit (w - m)
  else if 7 * m + 2 * e + d + 14 ≤ w ∧ w < 7 * m + 2 * e + d + 14 + e then
    (rOf m d e G π f).testBit (w - (7 * m + 2 * e + d + 14))
  else f w

theorem CV_out (f : ℕ → Bool) (w : ℕ)
    (a1 : ¬ (4 * m + e + 11 ≤ w ∧ w < 4 * m + e + 11 + (2 * m + d))) (a2 : w ≠ wV m e)
    (a3 : ¬ (2 * m ≤ w ∧ w < 3 * m)) (a4 : w ≠ wSm m e) (a5 : w ≠ wFl m e)
    (a6 : ¬ (3 * m ≤ w ∧ w < 3 * m + e)) : CV m d e G π f w = f w := by
  unfold CV; rw [if_neg a1, if_neg a2, if_neg a3, if_neg a4, if_neg a5, if_neg a6]

theorem CVu_out (f : ℕ → Bool) (w : ℕ)
    (a1 : ¬ (4 * m + e + 11 ≤ w ∧ w < 4 * m + e + 11 + (2 * m + d))) (a2 : w ≠ wV m e)
    (a3 : ¬ (2 * m ≤ w ∧ w < 3 * m)) (a4 : w ≠ wSm m e) (a5 : w ≠ wFl m e)
    (a6 : ¬ (3 * m ≤ w ∧ w < 3 * m + e)) : CVu m d e G π f w = f w := by
  unfold CVu; rw [if_neg a1, if_neg a2, if_neg a3, if_neg a4, if_neg a5, if_neg a6]

variable {m d e G π}

theorem CV_unfl (hdeg : maxDegree G ≤ d) (f : ℕ → Bool) (hu : Unfl m d e G π f) :
    CV m d e G π f = CVu m d e G π f := by
  have hv := vbOf_true hdeg f hu
  have hsb : sbOf m d e G π f = false := by
    rw [sbOf_vb f hv, decide_eq_false_iff_not]; exact (graphQuery_ne_iff m G π _ _).2 hu
  funext w
  unfold CV CVu
  by_cases a1 : 4 * m + e + 11 ≤ w ∧ w < 4 * m + e + 11 + (2 * m + d)
  · rw [if_pos a1, if_pos a1]
  rw [if_neg a1, if_neg a1]
  by_cases a2 : w = wV m e
  · rw [if_pos a2, if_pos a2, hv]
  rw [if_neg a2, if_neg a2]
  by_cases a3 : 2 * m ≤ w ∧ w < 3 * m
  · rw [if_pos a3, if_pos a3, ybOf_vb f hv]
  rw [if_neg a3, if_neg a3]
  by_cases a4 : w = wSm m e
  · rw [if_pos a4, if_pos a4, hsb]
  rw [if_neg a4, if_neg a4]
  by_cases a5 : w = wFl m e
  · rw [if_pos a5, if_pos a5, hv, hsb]; rfl
  rw [if_neg a5, if_neg a5]
  by_cases a6 : 3 * m ≤ w ∧ w < 3 * m + e
  · rw [if_pos a6, if_pos a6, accJ_unfl hdeg f hu w a6]
  rw [if_neg a6, if_neg a6]

theorem rOf_lt (hdeg : maxDegree G ≤ d) (f : ℕ → Bool) (hu : Unfl m d e G π f) :
    rOf m d e G π f < d := by
  have h1 := ridx_lt m G π _ _ hu
  have h2 := nbL_length_le m G π (yOf m d e G π f)
  unfold rOf; unfold yOf at h2; omega

theorem Fu_X (f : ℕ → Bool) (k : ℕ) (hk : k < m) :
    Fu m d e G π f (m + k) = (yOf m d e G π f).val.testBit k := by
  unfold Fu; rw [if_pos (by omega), show m + k - m = k by omega]

theorem Fu_I (f : ℕ → Bool) (r : ℕ) (hr : r < e) :
    Fu m d e G π f (wI m d e r) = (rOf m d e G π f).testBit r := by
  unfold Fu wI; rw [if_neg (by omega), if_pos (by omega)]; congr 1; omega

theorem Fu_out (f : ℕ → Bool) (w : ℕ) (a1 : ¬ (m ≤ w ∧ w < m + m))
    (a2 : ¬ (7 * m + 2 * e + d + 14 ≤ w ∧ w < 7 * m + 2 * e + d + 14 + e)) :
    Fu m d e G π f w = f w := by
  unfold Fu; rw [if_neg a1, if_neg a2]

theorem xlOf_Fu (f : ℕ → Bool) : xlOf m (Fu m d e G π f) = yOf m d e G π f := by
  unfold xlOf xsOf
  rw [show (List.range m).map (fun k => Fu m d e G π f (m + k)) =
    (List.range m).map (fun k => (yOf m d e G π f).val.testBit k) from
    List.map_congr_left (fun k hk => Fu_X f k (List.mem_range.1 hk)), label_bits]

theorem posOf_testBit (f : ℕ → Bool) (r : ℕ) (hr : r < e) :
    (posOf m d e f).testBit r = f (wI m d e r) := by
  unfold posOf; rw [testBit_labelValue, getD_range_map _ _ _ hr]

theorem posOf_Fu (hdeg : maxDegree G ≤ d) (hde : d ≤ 2 ^ e) (f : ℕ → Bool)
    (hu : Unfl m d e G π f) : posOf m d e (Fu m d e G π f) = rOf m d e G π f := by
  have := rOf_lt hdeg f hu
  unfold posOf
  rw [show (List.range e).map (fun r => Fu m d e G π f (wI m d e r)) =
    (List.range e).map (fun r => (rOf m d e G π f).testBit r) from
    List.map_congr_left (fun r hr => Fu_I f r (List.mem_range.1 hr)),
    labelValue_bits e _ (by omega)]

theorem Unfl_Fu (hdeg : maxDegree G ≤ d) (hde : d ≤ 2 ^ e) (f : ℕ → Bool)
    (hu : Unfl m d e G π f) : Unfl m d e G π (Fu m d e G π f) := by
  unfold Unfl; rw [posOf_Fu hdeg hde f hu, xlOf_Fu]; exact ridx_lt m G π _ _ hu

theorem yOf_Fu (hdeg : maxDegree G ≤ d) (hde : d ≤ 2 ^ e) (f : ℕ → Bool)
    (hu : Unfl m d e G π f) : yOf m d e G π (Fu m d e G π f) = xlOf m f := by
  unfold yOf; rw [posOf_Fu hdeg hde f hu, xlOf_Fu]; exact graphQuery_ridx m G π _ _ hu

theorem rOf_Fu (hdeg : maxDegree G ≤ d) (hde : d ≤ 2 ^ e) (f : ℕ → Bool)
    (hu : Unfl m d e G π f) : rOf m d e G π (Fu m d e G π f) = posOf m d e f := by
  unfold rOf; rw [posOf_Fu hdeg hde f hu, xlOf_Fu]; exact ridx_ridx m G π _ _ hu

end sem

end G34

set_option autoImplicit false

namespace G34
open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation

section sem
variable {m d e : ℕ} {G : SimpleGraph (Fin (2 ^ m))} {π : Equiv.Perm (Fin (2 ^ m))}

theorem CleanC_congr (f g : ℕ → Bool) (hf : CleanC m d e f)
    (h : ∀ w, 2 * m ≤ w → w < 7 * m + 2 * e + d + 13 → w ≠ wB m e → g w = f w) : CleanC m d e g := by
  obtain ⟨hO, hZ, hS, hEq, hEqx, hanc, hR, hY, hJ, hV, hSm, hFl⟩ := hf
  refine ⟨fun k hk => ?_, fun s hs => ?_, ?_, ?_, ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_,
    fun r hr => ?_, ?_, ?_, ?_⟩
  · rw [h _ (by unfold wO; omega) (by unfold wO; omega) (by unfold wO wB; omega)]; exact hO k hk
  · rw [h _ (by unfold wZ; omega) (by unfold wZ; omega) (by unfold wZ wB; omega)]; exact hZ s hs
  · rw [h _ (by unfold wS; omega) (by unfold wS; omega) (by unfold wS wB; omega)]; exact hS
  · rw [h _ (by unfold wEq; omega) (by unfold wEq; omega) (by unfold wEq wB; omega)]; exact hEq
  · rw [h _ (by unfold wEqx; omega) (by unfold wEqx; omega) (by unfold wEqx wB; omega)]; exact hEqx
  · rw [h _ (by unfold aB; omega) (by unfold aB; omega) (by unfold aB wB; omega)]; exact hanc k hk
  · rw [h _ (by unfold wR; omega) (by unfold wR; omega) (by unfold wR wB; omega)]; exact hR k hk
  · rw [h _ (by unfold wY; omega) (by unfold wY; omega) (by unfold wY wB; omega)]; exact hY k hk
  · rw [h _ (by unfold wJ; omega) (by unfold wJ; omega) (by unfold wJ wB; omega)]; exact hJ r hr
  · rw [h _ (by unfold wV; omega) (by unfold wV; omega) (by unfold wV wB; omega)]; exact hV
  · rw [h _ (by unfold wSm; omega) (by unfold wSm; omega) (by unfold wSm wB; omega)]; exact hSm
  · rw [h _ (by unfold wFl; omega) (by unfold wFl; omega) (by unfold wFl wB; omega)]; exact hFl

theorem CVu_Y (f : ℕ → Bool) (k : ℕ) (hk : k < m) :
    CVu m d e G π f (2 * m + k) = (yOf m d e G π f).val.testBit k := by
  unfold CVu
  rw [if_neg (by omega), if_neg (by unfold wV; omega), if_pos (by omega),
    show 2 * m + k - 2 * m = k by omega]

theorem CVu_J (f : ℕ → Bool) (r : ℕ) (hr : r < e) :
    CVu m d e G π f (3 * m + r) = (rOf m d e G π f).testBit r := by
  unfold CVu
  rw [if_neg (by omega), if_neg (by unfold wV; omega), if_neg (by omega), if_neg (by unfold wSm; omega),
    if_neg (by unfold wFl; omega), if_pos (by omega), show 3 * m + r - 3 * m = r by omega]

theorem actG_unfl (O : Oracle) (hdeg : maxDegree G ≤ d) (hde : d ≤ 2 ^ e) (f : ℕ → Bool)
    (hf : CleanC m d e f) (hT : f (wT m e) = false) (hc : f (wC m d e) = true)
    (hu : Unfl m d e G π f) :
    runV O (actG m d e) (CV m d e G π f) = CV m d e G π (Fu m d e G π f) := by
  have hanc := hf.2.2.2.2.2.1
  rw [CV_unfl hdeg f hu, CV_unfl hdeg _ (Unfl_Fu hdeg hde f hu)]
  have hT' : CVu m d e G π f (wT m e) = false := by
    rw [CVu_out _ _ _ _ _ _ _ (by unfold wT; omega) (by unfold wT wV; omega) (by unfold wT; omega)
      (by unfold wT wSm; omega) (by unfold wT wFl; omega) (by unfold wT; omega)]; exact hT
  have hanc' : ∀ k < m + e + 2, CVu m d e G π f (aB m d e + k) = false := by
    intro k hk
    rw [CVu_out _ _ _ _ _ _ _ (by unfold aB; omega) (by unfold aB wV; omega) (by unfold aB; omega)
      (by unfold aB wSm; omega) (by unfold aB wFl; omega) (by unfold aB; omega)]; exact hanc k hk
  have hC : CVu m d e G π f (wC m d e) = true := by
    rw [CVu_out _ _ _ _ _ _ _ (by unfold wC; omega) (by unfold wC wV; omega) (by unfold wC; omega)
      (by unfold wC wSm; omega) (by unfold wC wFl; omega) (by unfold wC; omega)]; exact hc
  have hF : CVu m d e G π f (wFl m e) = false := by
    unfold CVu
    rw [if_neg (by unfold wFl; omega), if_neg (by unfold wFl wV; omega), if_neg (by unfold wFl; omega),
      if_neg (by unfold wFl wSm; omega), if_pos rfl]
  rw [runV_actG m d e O _ hT' hanc', hC, hF]
  funext w
  simp only [Bool.not_false, Bool.and_self, Bool.and_false, Bool.xor_false, if_true]
  by_cases hB : w = wB m e
  · rw [if_pos hB]; subst hB
    rw [CVu_out _ _ _ _ _ _ _ (by unfold wB; omega) (by unfold wB wV; omega) (by unfold wB; omega)
      (by unfold wB wSm; omega) (by unfold wB wFl; omega) (by unfold wB; omega),
      CVu_out _ _ _ _ _ _ _ (by unfold wB; omega) (by unfold wB wV; omega) (by unfold wB; omega)
      (by unfold wB wSm; omega) (by unfold wB wFl; omega) (by unfold wB; omega),
      Fu_out _ _ (by unfold wB; omega) (by unfold wB; omega)]
  rw [if_neg hB]
  by_cases hX : m ≤ w ∧ w < m + m
  · rw [if_pos hX, show w - m + 2 * m = 2 * m + (w - m) by omega, CVu_Y f _ (by omega),
      CVu_out _ _ _ _ _ _ _ (by omega) (by unfold wV; omega) (by omega)
      (by unfold wSm; omega) (by unfold wFl; omega) (by omega)]
    unfold Fu; rw [if_pos hX]
  rw [if_neg hX]
  by_cases hY : 2 * m ≤ w ∧ w < 2 * m + m
  · rw [if_pos hY, CVu_out _ _ _ _ _ _ _ (by omega) (by unfold wV; omega) (by omega)
      (by unfold wSm; omega) (by unfold wFl; omega) (by omega),
      show w = 2 * m + (w - 2 * m) by omega, CVu_Y _ _ (by omega), yOf_Fu hdeg hde f hu,
      xlOf_testBit m f _ (by omega)]
    congr 1; omega
  rw [if_neg hY]
  by_cases hI : 7 * m + 2 * e + d + 14 ≤ w ∧ w < 7 * m + 2 * e + d + 14 + e
  · rw [if_pos hI, show w - (7 * m + 2 * e + d + 14) + 3 * m = 3 * m + (w - (7 * m + 2 * e + d + 14))
      by omega, CVu_J f _ (by omega),
      CVu_out _ _ _ _ _ _ _ (by omega) (by unfold wV; omega) (by omega)
      (by unfold wSm; omega) (by unfold wFl; omega) (by omega)]
    unfold Fu; rw [if_neg hX, if_pos hI]
  rw [if_neg hI]
  by_cases hJ : 3 * m ≤ w ∧ w < 3 * m + e
  · rw [if_pos hJ, CVu_out _ _ _ _ _ _ _ (by omega) (by unfold wV; omega) (by omega)
      (by unfold wSm; omega) (by unfold wFl; omega) (by omega),
      show w = 3 * m + (w - 3 * m) by omega, CVu_J _ _ (by omega), rOf_Fu hdeg hde f hu,
      posOf_testBit f _ (by omega)]
    unfold wI; congr 1; omega
  rw [if_neg hJ]
  unfold CVu
  by_cases a1 : 4 * m + e + 11 ≤ w ∧ w < 4 * m + e + 11 + (2 * m + d)
  · rw [if_pos a1, if_pos a1]
  rw [if_neg a1, if_neg a1]
  by_cases a2 : w = wV m e
  · rw [if_pos a2, if_pos a2]
  have a3 : ¬ (2 * m ≤ w ∧ w < 3 * m) := by omega
  rw [if_neg a2, if_neg a2, if_neg a3, if_neg a3]
  by_cases a4 : w = wSm m e
  · rw [if_pos a4, if_pos a4]
  rw [if_neg a4, if_neg a4]
  by_cases a5 : w = wFl m e
  · rw [if_pos a5, if_pos a5]
  rw [if_neg a5, if_neg a5, if_neg hJ, if_neg hJ, Fu_out f w hX hI]

theorem CV_upd (f : ℕ → Bool) (v : Bool) :
    CV m d e G π (Function.update f (wB m e) v) = Function.update (CV m d e G π f) (wB m e) v := by
  set g := Function.update f (wB m e) v with hg
  have hgo : ∀ w, w ≠ wB m e → g w = f w := fun w hw => Function.update_of_ne hw _ _
  have hp : posOf m d e g = posOf m d e f :=
    posOf_congr m d e g f (fun r _ => hgo _ (by unfold wI wB; omega))
  have hx : xsOf m g = xsOf m f := xsOf_congr m g f (fun k _ => hgo _ (by unfold wB; omega))
  have hvb : vbOf m d e g = vbOf m d e f := by unfold vbOf; rw [hp]
  have hyb : ybOf m d e G π g = ybOf m d e G π f := by
    funext k; unfold ybOf; rw [hvb, hx, hp]
  have hsb : sbOf m d e G π g = sbOf m d e G π f := by
    unfold sbOf; rw [hyb, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    apply forall_congr'; intro k; apply forall_congr'; intro hk; rw [hgo _ (by unfold wB; omega)]
  have heR : eRv m d e G π g = eRv m d e G π f := by
    funext j0; unfold eRv; rw [hyb, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    apply forall_congr'; intro k; apply forall_congr'; intro hk; rw [hgo _ (by unfold wB; omega)]
  funext w
  by_cases hB : w = wB m e
  · subst hB
    rw [Function.update_self, CV_out _ _ _ _ _ _ _ (by unfold wB; omega) (by unfold wB wV; omega)
      (by unfold wB; omega) (by unfold wB wSm; omega) (by unfold wB wFl; omega) (by unfold wB; omega),
      hg, Function.update_self]
  · rw [Function.update_of_ne hB]
    unfold CV
    rw [hvb, hyb, hsb, heR, hgo w hB]

theorem actG_fl (O : Oracle) (hdeg : maxDegree G ≤ d) (f : ℕ → Bool)
    (hf : CleanC m d e f) (hT : f (wT m e) = false) (hc : f (wC m d e) = true)
    (hu : ¬ Unfl m d e G π f) :
    runV O (actG m d e) (CV m d e G π f) =
      CV m d e G π (Function.update f (wB m e) (!f (wB m e))) := by
  have hanc := hf.2.2.2.2.2.1
  have hT' : CV m d e G π f (wT m e) = false := by
    rw [CV_out _ _ _ _ _ _ _ (by unfold wT; omega) (by unfold wT wV; omega) (by unfold wT; omega)
      (by unfold wT wSm; omega) (by unfold wT wFl; omega) (by unfold wT; omega)]; exact hT
  have hanc' : ∀ k < m + e + 2, CV m d e G π f (aB m d e + k) = false := by
    intro k hk
    rw [CV_out _ _ _ _ _ _ _ (by unfold aB; omega) (by unfold aB wV; omega) (by unfold aB; omega)
      (by unfold aB wSm; omega) (by unfold aB wFl; omega) (by unfold aB; omega)]; exact hanc k hk
  have hC : CV m d e G π f (wC m d e) = true := by
    rw [CV_out _ _ _ _ _ _ _ (by unfold wC; omega) (by unfold wC wV; omega) (by unfold wC; omega)
      (by unfold wC wSm; omega) (by unfold wC wFl; omega) (by unfold wC; omega)]; exact hc
  have hF : CV m d e G π f (wFl m e) = true := by
    unfold CV
    rw [if_neg (by unfold wFl; omega), if_neg (by unfold wFl wV; omega), if_neg (by unfold wFl; omega),
      if_neg (by unfold wFl wSm; omega), if_pos rfl, flag_eq hdeg f, decide_eq_false hu]; rfl
  have hB : CV m d e G π f (wB m e) = f (wB m e) := by
    rw [CV_out _ _ _ _ _ _ _ (by unfold wB; omega) (by unfold wB wV; omega) (by unfold wB; omega)
      (by unfold wB wSm; omega) (by unfold wB wFl; omega) (by unfold wB; omega)]
  rw [runV_actG m d e O _ hT' hanc', hC, hF, CV_upd, ← hB]
  funext w
  simp only [Bool.not_true, Bool.and_self, Bool.and_false, Bool.xor_true, Bool.false_eq_true, if_false]
  by_cases hw : w = wB m e
  · subst hw; rw [if_pos rfl, Function.update_self]
  · rw [if_neg hw, Function.update_of_ne hw]

theorem actG_c0 (O : Oracle) (f : ℕ → Bool)
    (hf : CleanC m d e f) (hT : f (wT m e) = false) (hc : f (wC m d e) = false) :
    runV O (actG m d e) (CV m d e G π f) = CV m d e G π f := by
  have hanc := hf.2.2.2.2.2.1
  have hT' : CV m d e G π f (wT m e) = false := by
    rw [CV_out _ _ _ _ _ _ _ (by unfold wT; omega) (by unfold wT wV; omega) (by unfold wT; omega)
      (by unfold wT wSm; omega) (by unfold wT wFl; omega) (by unfold wT; omega)]; exact hT
  have hanc' : ∀ k < m + e + 2, CV m d e G π f (aB m d e + k) = false := by
    intro k hk
    rw [CV_out _ _ _ _ _ _ _ (by unfold aB; omega) (by unfold aB wV; omega) (by unfold aB; omega)
      (by unfold aB wSm; omega) (by unfold aB wFl; omega) (by unfold aB; omega)]; exact hanc k hk
  have hC : CV m d e G π f (wC m d e) = false := by
    rw [CV_out _ _ _ _ _ _ _ (by unfold wC; omega) (by unfold wC wV; omega) (by unfold wC; omega)
      (by unfold wC wSm; omega) (by unfold wC wFl; omega) (by unfold wC; omega)]; exact hc
  rw [runV_actG m d e O _ hT' hanc', hC]
  funext w
  simp only [Bool.false_and, Bool.xor_false, Bool.false_eq_true, if_false, ite_self]

noncomputable def Fv (f : ℕ → Bool) : ℕ → Bool :=
  if f (wC m d e) = true then
    (if Unfl m d e G π f then Fu m d e G π f else Function.update f (wB m e) (!f (wB m e)))
  else f

theorem runV_gates (hdeg : maxDegree G ≤ d) (hde : d ≤ 2 ^ e) (f : ℕ → Bool)
    (hf : CleanC m d e f) (hT : f (wT m e) = false) :
    runV (graphBits d G π) (gates m d e) f = Fv (m := m) (d := d) (e := e) (G := G) (π := π) f := by
  unfold gates Fv
  rw [runV_append, runV_append, runV_compG m d e G π f hf hde]
  cases hc : f (wC m d e)
  · rw [actG_c0 _ f hf hT hc, ← runV_compG m d e G π f hf hde, runV_reverse]; rfl
  · rw [if_pos rfl]
    by_cases hu : Unfl m d e G π f
    · rw [if_pos hu, actG_unfl _ hdeg hde f hf hT hc hu,
        ← runV_compG m d e G π _ (CleanC_congr f _ hf (fun w h1 h2 _ => Fu_out f w (by omega) (by omega)))
          hde, runV_reverse]
    · rw [if_neg hu, actG_fl _ hdeg f hf hT hc hu,
        ← runV_compG m d e G π _ (CleanC_congr f _ hf (fun w _ _ h3 => Function.update_of_ne h3 _ _))
          hde, runV_reverse]

end sem

end G34

set_option autoImplicit false

namespace G34
open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation

section sem
variable {m d e : ℕ} {G : SimpleGraph (Fin (2 ^ m))} {π : Equiv.Perm (Fin (2 ^ m))}

def AgXI (f g : ℕ → Bool) : Prop :=
  (∀ k < m, g (m + k) = f (m + k)) ∧ (∀ r < e, g (wI m d e r) = f (wI m d e r))

theorem xlOf_ag (f g : ℕ → Bool) (h : AgXI (m := m) (d := d) (e := e) f g) : xlOf m g = xlOf m f := by
  unfold xlOf; rw [xsOf_congr m g f h.1]

theorem posOf_ag (f g : ℕ → Bool) (h : AgXI (m := m) (d := d) (e := e) f g) :
    posOf m d e g = posOf m d e f := posOf_congr m d e g f h.2

theorem Unfl_ag (f g : ℕ → Bool) (h : AgXI (m := m) (d := d) (e := e) f g) :
    Unfl m d e G π g ↔ Unfl m d e G π f := by
  unfold Unfl; rw [xlOf_ag f g h, posOf_ag f g h]

theorem yOf_ag (f g : ℕ → Bool) (h : AgXI (m := m) (d := d) (e := e) f g) :
    yOf m d e G π g = yOf m d e G π f := by
  unfold yOf; rw [xlOf_ag f g h, posOf_ag f g h]

theorem rOf_ag (f g : ℕ → Bool) (h : AgXI (m := m) (d := d) (e := e) f g) :
    rOf m d e G π g = rOf m d e G π f := by
  unfold rOf; rw [xlOf_ag f g h, posOf_ag f g h]

theorem AgXI_upd (f : ℕ → Bool) (w : ℕ) (v : Bool) (h1 : ¬ (m ≤ w ∧ w < m + m))
    (h2 : ¬ (7 * m + 2 * e + d + 14 ≤ w ∧ w < 7 * m + 2 * e + d + 14 + e)) :
    AgXI (m := m) (d := d) (e := e) f (Function.update f w v) :=
  ⟨fun k hk => Function.update_of_ne (by omega) _ _,
   fun r hr => Function.update_of_ne (by unfold wI; omega) _ _⟩

theorem Fu_Fu (hdeg : maxDegree G ≤ d) (hde : d ≤ 2 ^ e) (f : ℕ → Bool) (hu : Unfl m d e G π f) :
    Fu m d e G π (Fu m d e G π f) = f := by
  funext w
  have hap : ∀ g : ℕ → Bool, Fu m d e G π g w =
      if m ≤ w ∧ w < m + m then (yOf m d e G π g).val.testBit (w - m)
      else if 7 * m + 2 * e + d + 14 ≤ w ∧ w < 7 * m + 2 * e + d + 14 + e then
        (rOf m d e G π g).testBit (w - (7 * m + 2 * e + d + 14))
      else g w := fun g => rfl
  rw [hap, yOf_Fu hdeg hde f hu, rOf_Fu hdeg hde f hu]
  by_cases hX : m ≤ w ∧ w < m + m
  · rw [if_pos hX, xlOf_testBit m f _ (by omega)]; congr 1; omega
  rw [if_neg hX]
  by_cases hI : 7 * m + 2 * e + d + 14 ≤ w ∧ w < 7 * m + 2 * e + d + 14 + e
  · rw [if_pos hI, posOf_testBit f _ (by omega)]; unfold wI; congr 1; omega
  rw [if_neg hI, Fu_out f w hX hI]

noncomputable def Uu (f : ℕ → Bool) : ℕ → Bool :=
  if Unfl m d e G π f then Fu m d e G π f else Function.update f (wB m e) (!f (wB m e))

theorem Uu_Uu (hdeg : maxDegree G ≤ d) (hde : d ≤ 2 ^ e) (f : ℕ → Bool) :
    Uu (m := m) (d := d) (e := e) (G := G) (π := π) (Uu (m := m) (d := d) (e := e) (G := G) (π := π) f) = f := by
  unfold Uu
  by_cases hu : Unfl m d e G π f
  · rw [if_pos hu, if_pos (Unfl_Fu hdeg hde f hu), Fu_Fu hdeg hde f hu]
  · have hag := AgXI_upd (m := m) (d := d) (e := e) f (wB m e) (!f (wB m e))
      (by unfold wB; omega) (by unfold wB; omega)
    rw [if_neg hu, if_neg (by rw [Unfl_ag f _ hag]; exact hu), Function.update_self,
      Function.update_idem, Bool.not_not, Function.update_eq_self]

theorem Fu_updC (f : ℕ → Bool) (v : Bool) :
    Fu m d e G π (Function.update f (wC m d e) v) = Function.update (Fu m d e G π f) (wC m d e) v := by
  have hag := AgXI_upd (m := m) (d := d) (e := e) f (wC m d e) v (by unfold wC; omega) (by unfold wC; omega)
  funext w
  by_cases hw : w = wC m d e
  · subst hw; rw [Function.update_self, Fu_out _ _ (by unfold wC; omega) (by unfold wC; omega),
      Function.update_self]
  · rw [Function.update_of_ne hw]
    unfold Fu; rw [yOf_ag f _ hag, rOf_ag f _ hag, Function.update_of_ne hw]

theorem Uu_updC (f : ℕ → Bool) (v : Bool) :
    Uu (m := m) (d := d) (e := e) (G := G) (π := π) (Function.update f (wC m d e) v) =
      Function.update (Uu (m := m) (d := d) (e := e) (G := G) (π := π) f) (wC m d e) v := by
  have hag := AgXI_upd (m := m) (d := d) (e := e) f (wC m d e) v (by unfold wC; omega) (by unfold wC; omega)
  have hCB : wC m d e ≠ wB m e := by unfold wC wB; omega
  unfold Uu
  by_cases hu : Unfl m d e G π f
  · rw [if_pos ((Unfl_ag f _ hag).2 hu), if_pos hu, Fu_updC]
  · rw [if_neg (by rw [Unfl_ag f _ hag]; exact hu), if_neg hu, Function.update_of_ne hCB.symm,
      Function.update_comm hCB]

theorem Fv_eq (f : ℕ → Bool) :
    Fv (m := m) (d := d) (e := e) (G := G) (π := π) f =
      if f (wC m d e) = true then Uu (m := m) (d := d) (e := e) (G := G) (π := π) f else f := rfl

theorem Uu_C (f : ℕ → Bool) : Uu (m := m) (d := d) (e := e) (G := G) (π := π) f (wC m d e) = f (wC m d e) := by
  unfold Uu; split_ifs
  · exact Fu_out _ _ (by unfold wC; omega) (by unfold wC; omega)
  · exact Function.update_of_ne (by unfold wC wB; omega) _ _

theorem Uu_clean (f : ℕ → Bool) (hf : CleanC m d e f) :
    CleanC m d e (Uu (m := m) (d := d) (e := e) (G := G) (π := π) f) := by
  unfold Uu; split_ifs
  · exact CleanC_congr f _ hf (fun w h1 h2 _ => Fu_out f w (by omega) (by omega))
  · exact CleanC_congr f _ hf (fun w _ _ h3 => Function.update_of_ne h3 _ _)

theorem Uu_T (f : ℕ → Bool) : Uu (m := m) (d := d) (e := e) (G := G) (π := π) f (wT m e) = f (wT m e) := by
  unfold Uu; split_ifs
  · exact Fu_out _ _ (by unfold wT; omega) (by unfold wT; omega)
  · exact Function.update_of_ne (by unfold wT wB; omega) _ _

noncomputable def sig (f : ℕ → Bool) : ℕ → Bool :=
  Function.update (Uu (m := m) (d := d) (e := e) (G := G) (π := π) f) (wC m d e) (!f (wC m d e))

theorem sig_spec (hdeg : maxDegree G ≤ d) (hde : d ≤ 2 ^ e) (f : ℕ → Bool)
    (hf : CleanC m d e f) (hT : f (wT m e) = false) :
    runV (graphBits d G π) (gates m d e) (sig (m := m) (d := d) (e := e) (G := G) (π := π) f) =
      Function.update (runV (graphBits d G π) (gates m d e) f) (wC m d e)
        (!(runV (graphBits d G π) (gates m d e) f (wC m d e))) := by
  have hcl : CleanC m d e (sig (m := m) (d := d) (e := e) (G := G) (π := π) f) :=
    CleanC_congr _ _ (Uu_clean f hf) (fun w _ h2 _ => Function.update_of_ne (by unfold wC; omega) _ _)
  have hsT : sig (m := m) (d := d) (e := e) (G := G) (π := π) f (wT m e) = false := by
    unfold sig; rw [Function.update_of_ne (by unfold wT wC; omega), Uu_T, hT]
  rw [runV_gates hdeg hde _ hcl hsT, runV_gates hdeg hde f hf hT, Fv_eq, Fv_eq]
  unfold sig
  rw [Function.update_self]
  cases hc : f (wC m d e)
  · simp only [Bool.not_false, if_true, Bool.false_eq_true, if_false]
    rw [Uu_updC, Uu_Uu hdeg hde, hc]; rfl
  · simp only [Bool.not_true, Bool.false_eq_true, if_false, if_true]
    rw [Uu_C, hc]; rfl

end sem

end G34

set_option autoImplicit false

namespace G34
open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation

def circE (m d e : ℕ) : StoqCircuit m where
  witness := m
  zeros := nZ m d e
  plus := e + 1
  output := dflt m d e
  gates := gates m d e

def ofView {N : ℕ} (g : ℕ → Bool) : Bits N := fun i => g i.val

theorem bitAt_ofView {N : ℕ} (g : ℕ → Bool) (hg : ∀ i, N ≤ i → g i = false) :
    bitAt (ofView (N := N) g) = g := by
  funext i; unfold bitAt ofView
  by_cases hi : i < N
  · rw [dif_pos hi]
  · rw [dif_neg hi, hg i (by omega)]

theorem bitAt_ge {N : ℕ} (z : Bits N) (i : ℕ) (hi : N ≤ i) : bitAt z i = false := by
  unfold bitAt; rw [dif_neg (by omega)]

theorem bitAt_fun (K : ℕ) (f : ℕ → Bool) (k : ℕ) (hk : k < K) :
    bitAt (N := K) (fun j : Fin K => f j) k = f k := by
  unfold bitAt; rw [dif_pos hk]

section acc
variable {m d e : ℕ} {G : SimpleGraph (Fin (2 ^ m))} {π : Equiv.Perm (Fin (2 ^ m))}

theorem CN_eq : m + (circE m d e).witness + (circE m d e).zeros + (circE m d e).plus =
    7 * m + 2 * e + d + 13 + (e + 1) := by simp only [circE, nZ]; ring

variable (m d e) in
def iota_v (xin x : Bits m) (p : Bits (e + 1)) : ℕ → Bool := fun i =>
  if i < m then bitAt xin i else if i < m + m then bitAt x (i - m)
  else if i < 7 * m + 2 * e + d + 13 then false
  else bitAt p (i - (7 * m + 2 * e + d + 13))

variable (m d e) in
def iota (xin : Bits m) (xp : Bits m × Bits (e + 1)) :
    Bits (m + (circE m d e).witness + (circE m d e).zeros + (circE m d e).plus) :=
  ofView (iota_v m d e xin xp.1 xp.2)

theorem bitAt_iota (xin : Bits m) (xp : Bits m × Bits (e + 1)) :
    bitAt (iota m d e xin xp) = iota_v m d e xin xp.1 xp.2 := by
  apply bitAt_ofView
  intro i hi
  rw [CN_eq] at hi
  unfold iota_v
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), bitAt_ge]
  omega

theorem iota_v_zero (xin x : Bits m) (p : Bits (e + 1)) (i : ℕ) (h1 : m + m ≤ i)
    (h2 : i < 7 * m + 2 * e + d + 13) : iota_v m d e xin x p i = false := by
  unfold iota_v; rw [if_neg (by omega), if_neg (by omega), if_pos h2]

theorem iota_v_ge (xin x : Bits m) (p : Bits (e + 1)) (i : ℕ) (hi : NN m d e ≤ i) :
    iota_v m d e xin x p i = false := by
  unfold iota_v NN at *
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), bitAt_ge]; omega

theorem clean_false : CleanC m d e (fun _ => false) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, rfl, rfl, rfl⟩

theorem Clean_iota (xin x : Bits m) (p : Bits (e + 1)) : CleanC m d e (iota_v m d e xin x p) :=
  CleanC_congr _ _ clean_false (fun w h1 h2 _ => iota_v_zero xin x p w (by omega) h2)

theorem iota_T (xin x : Bits m) (p : Bits (e + 1)) : iota_v m d e xin x p (wT m e) = false :=
  iota_v_zero xin x p _ (by unfold wT; omega) (by unfold wT; omega)

theorem init_iota (xin : Bits m) (ψ : QState m) (x : Bits m) (p : Bits (e + 1)) :
    (circE m d e).initial xin ψ (iota m d e xin (x, p)) =
      ψ x / (Real.sqrt ((2 : ℝ) ^ (e + 1)) : ℂ) := by
  unfold StoqCircuit.initial
  simp only [bitAt_iota]
  rw [if_pos]
  · congr 1
    · congr 1
      funext i
      show iota_v m d e xin x p (m + i) = x i
      have hi : (i : ℕ) < m := i.2
      unfold iota_v; rw [if_neg (by omega), if_pos (by omega)]
      unfold bitAt; rw [dif_pos (by omega)]; congr 1; ext; simp
  · refine ⟨fun i => ?_, fun j => ?_⟩
    · show iota_v m d e xin x p i = xin i
      unfold iota_v; rw [if_pos i.2]; unfold bitAt; rw [dif_pos i.2]
    · show iota_v m d e xin x p (m + m + j) = false
      have := j.2; simp only [circE, nZ] at this
      exact iota_v_zero xin x p _ (by omega) (by omega)

theorem iota_injective (xin : Bits m) : Function.Injective (iota m d e xin) := by
  intro a b h
  have h' := congrArg bitAt h
  rw [bitAt_iota, bitAt_iota] at h'
  ext k
  · have := congrFun h' (m + k)
    unfold iota_v at this
    rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega)] at this
    unfold bitAt at this; rw [dif_pos (by omega), dif_pos (by omega)] at this
    simpa using this
  · have := congrFun h' (7 * m + 2 * e + d + 13 + k)
    unfold iota_v at this
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega)] at this
    unfold bitAt at this; rw [dif_pos (by omega), dif_pos (by omega)] at this
    simpa using this

theorem init_support (xin : Bits m) (ψ : QState m)
    (y : Bits (m + (circE m d e).witness + (circE m d e).zeros + (circE m d e).plus))
    (h : (circE m d e).initial xin ψ y ≠ 0) : ∃ xp, iota m d e xin xp = y := by
  have hc : (∀ i : Fin m, bitAt y i = xin i) ∧
      (∀ j : Fin (circE m d e).zeros, bitAt y (m + (circE m d e).witness + j) = false) := by
    unfold StoqCircuit.initial at h
    by_contra hc
    exact h (if_neg hc)
  refine ⟨(fun k => bitAt y (m + k), fun k => bitAt y (7 * m + 2 * e + d + 13 + k)), ?_⟩
  apply bitAt_injective
  rw [bitAt_iota]
  funext i
  unfold iota_v
  by_cases h1 : i < m
  · rw [if_pos h1]; exact (hc.1 ⟨i, h1⟩).symm ▸ (by unfold bitAt; rw [dif_pos h1])
  rw [if_neg h1]
  by_cases h2 : i < m + m
  · rw [if_pos h2, bitAt_fun m (fun k => bitAt y (m + k)) (i - m) (by omega),
      show m + (i - m) = i by omega]
  rw [if_neg h2]
  by_cases h3 : i < 7 * m + 2 * e + d + 13
  · rw [if_pos h3]
    have := hc.2 ⟨i - (m + m), by simp only [circE, nZ]; omega⟩
    simp only [circE] at this
    rw [show m + m + (i - (m + m)) = i by omega] at this
    exact this.symm
  rw [if_neg h3]
  have hN := CN_eq (m := m) (d := d) (e := e)
  by_cases h4 : i < 7 * m + 2 * e + d + 13 + (e + 1)
  · rw [bitAt_fun (e + 1) (fun k => bitAt y (7 * m + 2 * e + d + 13 + k)) _ (by omega),
      show 7 * m + 2 * e + d + 13 + (i - (7 * m + 2 * e + d + 13)) = i by omega]
  · rw [bitAt_ge _ _ (by omega), bitAt_ge _ _ (by omega)]

theorem sq_sqrt_c (K : ℝ) (hK : 0 ≤ K) :
    (Real.sqrt K : ℂ) * (Real.sqrt K : ℂ) = (K : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt hK]

theorem init_normalized (xin : Bits m) (ψ : QState m) (hψ : Normalized ψ) :
    ∑ y, ‖(circE m d e).initial xin ψ y‖ ^ 2 = 1 := by
  rw [← Fintype.sum_of_injective (iota m d e xin) (iota_injective xin)
    (fun xp => ‖(circE m d e).initial xin ψ (iota m d e xin xp)‖ ^ 2)
    (fun y => ‖(circE m d e).initial xin ψ y‖ ^ 2)
    (by
      intro y hy
      by_contra hne
      have h0 : (circE m d e).initial xin ψ y ≠ 0 := by
        intro h0; apply hne; rw [h0]; simp
      obtain ⟨xp, rfl⟩ := init_support xin ψ y h0
      exact hy ⟨xp, rfl⟩)
    (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  simp only [init_iota, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2 ^ (e + 1))]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  have : ∀ x : Bits m, (2 : ℝ) ^ (e + 1) * (‖ψ x‖ ^ 2 / 2 ^ (e + 1)) = ‖ψ x‖ ^ 2 := by
    intro x; field_simp
  simp only [this]
  exact hψ

end acc

end G34

set_option autoImplicit false

namespace G34
open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation

section acc
variable {m d e : ℕ} {G : SimpleGraph (Fin (2 ^ m))} {π : Equiv.Perm (Fin (2 ^ m))}

theorem sig_out (f : ℕ → Bool) (i : ℕ) (hi : NN m d e ≤ i) :
    sig (m := m) (d := d) (e := e) (G := G) (π := π) f i = f i := by
  unfold sig NN at *
  rw [Function.update_of_ne (by unfold wC; omega)]
  unfold Uu; split_ifs
  · exact Fu_out _ _ (by omega) (by omega)
  · exact Function.update_of_ne (by unfold wB; omega) _ _

theorem out_val : (circE m d e).output = dflt m d e := rfl

theorem bwd_outFlip_fwd (hdeg : maxDegree G ≤ d) (hde : d ≤ 2 ^ e)
    (y : Bits (m + (circE m d e).witness + (circE m d e).zeros + (circE m d e).plus))
    (hy : CleanC m d e (bitAt y)) (hT : bitAt y (wT m e) = false) :
    bwd (graphBits d G π) (circE m d e).gates (outFlip (circE m d e).output
      (fwd (graphBits d G π) (circE m d e).gates y)) =
      ofView (sig (m := m) (d := d) (e := e) (G := G) (π := π) (bitAt y)) := by
  have hs : bitAt (ofView (N := m + (circE m d e).witness + (circE m d e).zeros + (circE m d e).plus)
      (sig (m := m) (d := d) (e := e) (G := G) (π := π) (bitAt y))) =
      sig (m := m) (d := d) (e := e) (G := G) (π := π) (bitAt y) :=
    bitAt_ofView _ (fun i hi => by
      rw [sig_out _ i (by rw [CN_eq] at hi; unfold NN; omega), bitAt_ge y i hi])
  have hf : fwd (graphBits d G π) (circE m d e).gates
      (ofView (sig (m := m) (d := d) (e := e) (G := G) (π := π) (bitAt y))) =
      outFlip (circE m d e).output (fwd (graphBits d G π) (circE m d e).gates y) := by
    apply bitAt_injective
    have e1 : ∀ z : Bits (m + (circE m d e).witness + (circE m d e).zeros + (circE m d e).plus),
        bitAt (fwd (graphBits d G π) (circE m d e).gates z) =
          runV (graphBits d G π) (gates m d e) (bitAt z) :=
      fun z => bitAt_foldl _ _ z
    rw [e1, hs, sig_spec hdeg hde _ hy hT, outFlip, bitAt_update, e1, out_val]
    congr 2
    rw [← e1]
    exact bitAt_fin _ (dflt m d e)
  rw [← hf]
  exact foldr_foldl _ _ _

theorem init_sig (xin : Bits m) (ψ : QState m) (x : Bits m) (p : Bits (e + 1)) :
    (circE m d e).initial xin ψ
      (ofView (N := m + (circE m d e).witness + (circE m d e).zeros + (circE m d e).plus)
        (sig (m := m) (d := d) (e := e) (G := G) (π := π) (iota_v m d e xin x p))) =
      if Unfl m d e G π (iota_v m d e xin x p) then
        ψ (fun k => (yOf m d e G π (iota_v m d e xin x p)).val.testBit k) /
          (Real.sqrt ((2 : ℝ) ^ (e + 1)) : ℂ)
      else 0 := by
  set f := iota_v m d e xin x p with hfdef
  have hb : bitAt (ofView (N := m + (circE m d e).witness + (circE m d e).zeros + (circE m d e).plus)
      (sig (m := m) (d := d) (e := e) (G := G) (π := π) f)) =
      sig (m := m) (d := d) (e := e) (G := G) (π := π) f :=
    bitAt_ofView _ (fun i hi => by
      rw [sig_out _ i (by rw [CN_eq] at hi; unfold NN; omega), hfdef, iota_v_ge xin x p i
        (by rw [CN_eq] at hi; unfold NN; omega)])
  unfold StoqCircuit.initial
  simp only [hb]
  have hin : ∀ i : Fin m, f i = xin i := by
    intro i; rw [hfdef]; unfold iota_v; rw [if_pos i.2]; unfold bitAt; rw [dif_pos i.2]
  by_cases hu : Unfl m d e G π f
  · have hsg : ∀ w, w ≠ wC m d e → sig (m := m) (d := d) (e := e) (G := G) (π := π) f w =
        Fu m d e G π f w := by
      intro w hw; unfold sig Uu; rw [Function.update_of_ne hw, if_pos hu]
    rw [if_pos hu, if_pos]
    · congr 1; congr 1; funext k
      show sig (m := m) (d := d) (e := e) (G := G) (π := π) f (m + k) = _
      have hk : (k : ℕ) < m := k.2
      rw [hsg _ (by unfold wC; omega), Fu_X f k hk]
    · refine ⟨fun i => ?_, fun j => ?_⟩
      · rw [hsg _ (by unfold wC; have := i.2; omega), Fu_out _ _ (by have := i.2; omega)
          (by have := i.2; omega)]
        exact hin i
      · show sig (m := m) (d := d) (e := e) (G := G) (π := π) f (m + m + j) = false
        have hj := j.2; simp only [circE, nZ] at hj
        rw [hsg _ (by unfold wC; omega), Fu_out _ _ (by omega) (by omega)]
        exact iota_v_zero xin x p _ (by omega) (by omega)
  · rw [if_neg hu, if_neg]
    rintro ⟨-, h⟩
    have := h ⟨m + e + 7, by simp only [circE, nZ]; omega⟩
    change sig (m := m) (d := d) (e := e) (G := G) (π := π) f (m + m + (m + e + 7)) = false at this
    unfold sig Uu at this
    rw [Function.update_of_ne (by unfold wC; omega), if_neg hu,
      show m + m + (m + e + 7) = wB m e by unfold wB; omega, Function.update_self,
      hfdef, iota_v_zero xin x p _ (by unfold wB; omega) (by unfold wB; omega)] at this
    exact Bool.noConfusion this

theorem accept_circ (hdeg : maxDegree G ≤ d) (hde : d ≤ 2 ^ e)
    (xin : Bits m) (ψ : QState m) (hψ : Normalized ψ) :
    (circE m d e).accept (graphBits d G π) xin ψ = 1 / 2 + (1 / 2) * ((∑ x : Bits m, ∑ p : Bits (e + 1),
      star (ψ x) * (if Unfl m d e G π (iota_v m d e xin x p) then
        ψ (fun k => (yOf m d e G π (iota_v m d e xin x p)).val.testBit k) else 0)).re /
        2 ^ (e + 1)) := by
  rw [accept_formula (circE m d e) _ xin ψ (init_normalized xin ψ hψ)]
  congr 2
  rw [← Fintype.sum_of_injective (iota m d e xin) (iota_injective xin)
    (fun xp => star ((circE m d e).initial xin ψ (iota m d e xin xp)) *
      (circE m d e).initial xin ψ (bwd (graphBits d G π) (circE m d e).gates
        (outFlip (circE m d e).output
        (fwd (graphBits d G π) (circE m d e).gates (iota m d e xin xp)))))
    _
    (by
      intro y hy
      by_contra hne
      have h0 : (circE m d e).initial xin ψ y ≠ 0 := by
        intro h0; apply hne; rw [h0]; simp
      obtain ⟨xp, rfl⟩ := init_support xin ψ y h0
      exact hy ⟨xp, rfl⟩)
    (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  have key : ∀ x : Bits m, ∀ p : Bits (e + 1),
      star ((circE m d e).initial xin ψ (iota m d e xin (x, p))) *
      (circE m d e).initial xin ψ (bwd (graphBits d G π) (circE m d e).gates
        (outFlip (circE m d e).output
        (fwd (graphBits d G π) (circE m d e).gates (iota m d e xin (x, p))))) =
      (star (ψ x) * (if Unfl m d e G π (iota_v m d e xin x p) then
        ψ (fun k => (yOf m d e G π (iota_v m d e xin x p)).val.testBit k) else 0)) /
        ((2 : ℝ) ^ (e + 1) : ℝ) := by
    intro x p
    rw [bwd_outFlip_fwd hdeg hde _ (by rw [bitAt_iota]; exact Clean_iota xin x p)
      (by rw [bitAt_iota]; exact iota_T xin x p),
      bitAt_iota, init_iota, init_sig]
    rw [← sq_sqrt_c ((2 : ℝ) ^ (e + 1)) (by positivity)]
    simp only [star_div₀, Complex.star_def, Complex.conj_ofReal]
    split_ifs
    · rw [div_mul_div_comm]
    · simp
  simp only [key, ← Finset.sum_div, Complex.div_ofReal_re]

end acc

end G34

set_option autoImplicit false

namespace G34
open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation

theorem getD_ofFn {K : ℕ} (w : Fin K → Bool) (k : ℕ) (hk : k < K) :
    (List.ofFn w).getD k false = w ⟨k, hk⟩ := by
  rw [List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_ofFn]

theorem labelValue_ofFn_bits (K n : ℕ) (hn : n < 2 ^ K) :
    labelValue (List.ofFn (fun r : Fin K => n.testBit r)) = n := by
  rw [labelValue_eq_iff _ n (by simpa using hn)]
  intro r hr
  simp only [List.length_ofFn] at hr
  rw [getD_ofFn _ r hr]

theorem bits_labelValue_ofFn (K : ℕ) (q : Fin K → Bool) :
    (fun r : Fin K => (labelValue (List.ofFn q)).testBit r) = q := by
  funext r; rw [testBit_labelValue, getD_ofFn _ r r.2]

theorem lab_val (m : ℕ) (w : Fin m → Bool) :
    (labelOfBits m (List.ofFn w)).val = labelValue (List.ofFn w) := by
  unfold labelOfBits
  exact Nat.mod_eq_of_lt (by simpa using labelValue_lt (List.ofFn w))

theorem bitsOf_lab (m : ℕ) (w : Fin m → Bool) :
    (fun k : Fin m => (labelOfBits m (List.ofFn w)).val.testBit k) = w := by
  funext k; rw [lab_val, testBit_labelValue, getD_ofFn _ k k.2]

theorem lab_bitsOf (m : ℕ) (y : Fin (2 ^ m)) :
    labelOfBits m (List.ofFn (fun k : Fin m => y.val.testBit k)) = y :=
  Fin.ext (by rw [lab_val, labelValue_ofFn_bits m y.val y.2])

section acc
variable {m d e : ℕ} {G : SimpleGraph (Fin (2 ^ m))} {π : Equiv.Perm (Fin (2 ^ m))}

theorem xsOf_iota (xin x : Bits m) (p : Bits (e + 1)) :
    xsOf m (iota_v m d e xin x p) = List.ofFn x := by
  apply List.ext_getElem
  · simp [xsOf]
  · intro k h1 h2
    simp only [xsOf, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    simp only [xsOf, List.length_map, List.length_range] at h1
    unfold iota_v
    rw [if_neg (by omega), if_pos (by omega)]
    unfold bitAt; rw [dif_pos (by omega)]; congr 1; ext; simp

theorem posOf_iota (xin x : Bits m) (p : Bits (e + 1)) :
    posOf m d e (iota_v m d e xin x p) = labelValue (List.ofFn (fun r : Fin e => p r.succ)) := by
  unfold posOf
  congr 1
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    simp only [List.length_map, List.length_range] at h1
    unfold iota_v wI
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    unfold bitAt; rw [dif_pos (by omega)]; congr 1; ext; simp; omega

theorem xlOf_iota (xin x : Bits m) (p : Bits (e + 1)) :
    xlOf m (iota_v m d e xin x p) = labelOfBits m (List.ofFn x) := by
  unfold xlOf; rw [xsOf_iota]

end acc

end G34

set_option autoImplicit false

namespace G34
open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation

section sm
variable {m d e : ℕ} {G : SimpleGraph (Fin (2 ^ m))} {π : Equiv.Perm (Fin (2 ^ m))}

open Classical in
theorem sum_ptr (hdeg : maxDegree G ≤ d) (hde : d ≤ 2 ^ e) (ψ : QState m) (x : Bits m) :
    ∑ q : Bits e, (if labelValue (List.ofFn q) < (nbL m G π (labelOfBits m (List.ofFn x))).length then
      star (ψ x) * ψ (fun k => (graphQuery G π (labelOfBits m (List.ofFn x))
        (labelValue (List.ofFn q))).val.testBit k) else 0) =
    ∑ w : Bits m, (if G.Adj (π.symm (labelOfBits m (List.ofFn x)))
      (π.symm (labelOfBits m (List.ofFn w))) then star (ψ x) * ψ w else 0) := by
  set X := labelOfBits m (List.ofFn x) with hX
  set L := nbL m G π X with hL
  have hLd : L.length ≤ 2 ^ e := le_trans (nbL_length_le m G π X) (le_trans hdeg hde)
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  apply Finset.sum_nbij'
    (fun q => fun k : Fin m => (graphQuery G π X (labelValue (List.ofFn q))).val.testBit k)
    (fun w => fun r : Fin e => (L.idxOf (labelOfBits m (List.ofFn w))).testBit r)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    rw [lab_bitsOf, graphQuery_lt m G π X _ hq]
    exact nbL_getElem_adj m G π X _ hq
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    have h1 : L.idxOf (labelOfBits m (List.ofFn w)) < L.length :=
      List.idxOf_lt_length_iff.2 ((mem_nbL m G π X _).2 hw)
    rw [labelValue_ofFn_bits e _ (by omega)]; exact h1
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    rw [lab_bitsOf, graphQuery_lt m G π X _ hq, List.Nodup.idxOf_getElem (nbL_nodup m G π X),
      bits_labelValue_ofFn]
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    have h1 : L.idxOf (labelOfBits m (List.ofFn w)) < L.length :=
      List.idxOf_lt_length_iff.2 ((mem_nbL m G π X _).2 hw)
    rw [labelValue_ofFn_bits e _ (by omega), graphQuery_lt m G π X _ h1, List.getElem_idxOf,
      bitsOf_lab]
  · intro q _; rfl

open Classical in
theorem sum_total (hdeg : maxDegree G ≤ d) (hde : d ≤ 2 ^ e) (xin : Bits m) (ψ : QState m) :
    (∑ x : Bits m, ∑ p : Bits (e + 1),
      star (ψ x) * (if Unfl m d e G π (iota_v m d e xin x p) then
        ψ (fun k => (yOf m d e G π (iota_v m d e xin x p)).val.testBit k) else 0)) =
    2 * ∑ x : Bits m, ∑ w : Bits m, (if G.Adj (π.symm (labelOfBits m (List.ofFn x)))
      (π.symm (labelOfBits m (List.ofFn w))) then star (ψ x) * ψ w else 0) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [← sum_ptr hdeg hde ψ x]
  have hp : ∀ p : Bits (e + 1), star (ψ x) * (if Unfl m d e G π (iota_v m d e xin x p) then
        ψ (fun k => (yOf m d e G π (iota_v m d e xin x p)).val.testBit k) else 0) =
      (fun q : Bits e => if labelValue (List.ofFn q) < (nbL m G π (labelOfBits m (List.ofFn x))).length then
      star (ψ x) * ψ (fun k => (graphQuery G π (labelOfBits m (List.ofFn x))
        (labelValue (List.ofFn q))).val.testBit k) else 0) (fun r : Fin e => p r.succ) := by
    intro p
    unfold Unfl yOf
    rw [xlOf_iota, posOf_iota, mul_ite, mul_zero]
  simp only [hp]
  rw [← (Fin.consEquiv (fun _ : Fin (e + 1) => Bool)).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_succ, Finset.sum_const, Finset.card_univ,
    Fintype.card_bool, nsmul_eq_mul]
  push_cast
  ring

end sm

end G34

set_option autoImplicit false

namespace G34
open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation

def eD (d : ℕ) : ℕ := if d ≤ 1 then 0 else Nat.log2 (d - 1) + 1

theorem two_pow_eD (d : ℕ) : 2 ^ eD d = degreeNormalization d := by
  unfold eD degreeNormalization; split_ifs <;> rfl

theorem le_two_pow_eD (d : ℕ) : d ≤ 2 ^ eD d := by
  unfold eD; split_ifs with h
  · simp; omega
  · have := @Nat.lt_log2_self (d - 1); omega

theorem accept_main (m d : ℕ) (G : SimpleGraph (Fin (2 ^ m))) (π : Equiv.Perm (Fin (2 ^ m)))
    (hdeg : maxDegree G ≤ d) (xin : Bits m) (ψ : QState m) (hψ : Normalized ψ) :
    (circE m d (eD d)).accept (graphBits d G π) xin ψ =
      1 / 2 + adjExpectation G π ψ / (2 * (degreeNormalization d : ℝ)) := by
  rw [accept_circ hdeg (le_two_pow_eD d) xin ψ hψ, sum_total hdeg (le_two_pow_eD d), ← two_pow_eD]
  unfold adjExpectation
  rw [Complex.mul_re]
  simp only [Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
  push_cast
  rw [pow_succ]
  ring

end G34

set_option autoImplicit false

namespace G34
open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation

section len
variable {N : ℕ}

theorem length_flatMap_le {α β : Type} (L : List α) (B : α → List β) (c : ℕ)
    (h : ∀ a ∈ L, (B a).length ≤ c) : (L.flatMap B).length ≤ L.length * c := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have := h a (by simp)
    have := ih (fun b hb => h b (by simp [hb]))
    omega

theorem negX_len (d : Fin N) (l : Lit) : (negX d l).length ≤ 1 := by
  unfold negX; split_ifs <;> simp

theorem tofLit_len (d : Fin N) (l1 l2 : Lit) (a : ℕ) : (tofLit d l1 l2 a).length ≤ 5 := by
  unfold tofLit; simp only [List.length_append, List.length_singleton]
  have := negX_len d l1; have := negX_len d l2; omega

theorem cnotLit_len (d : Fin N) (l : Lit) (t : ℕ) : (cnotLit d l t).length ≤ 3 := by
  unfold cnotLit; simp only [List.length_append, List.length_singleton]
  have := negX_len d l; omega

theorem mandAux_len (d : Fin N) (ls : List Lit) :
    ∀ (acc : Lit) (t a : ℕ), (mandAux d acc ls t a).length ≤ 10 * ls.length + 3 := by
  induction ls with
  | nil => intro acc t a; simp only [mandAux]; have := cnotLit_len d acc t; simp; omega
  | cons l ls ih =>
    intro acc t a
    simp only [mandAux, List.length_append, List.length_cons]
    have := tofLit_len d acc l a; have := ih (a, true) t (a + 1); omega

theorem mand_len (d : Fin N) (ls : List Lit) (t a : ℕ) :
    (mand d ls t a).length ≤ 10 * ls.length + 3 := by
  cases ls with
  | nil => simp [mand]
  | cons l ls =>
    simp only [mand, List.length_cons]; have := mandAux_len d ls l t a; omega

end len

section sz
variable (m d e : ℕ)

theorem compG_len (hed : e ≤ d) : (compG m d e).length ≤ 60 * (m + d + 1) ^ 2 := by
  have hY : ∀ i0, (iterY m d e i0).length ≤ 20 * e + 3 * m + 7 := by
    intro i0; unfold iterY innerY
    simp only [List.length_append, List.length_singleton]
    have := mand_len (dflt m d e) (eqL m d e i0) (wEq m e) (aB m d e)
    have hl : (eqL m d e i0).length = e := by simp [eqL]
    have hi := length_flatMap_le (List.range m) (fun j =>
      [qY m d e i0 j, gToff (dflt m d e) (wEq m e) (wS m e) (wY m j), qY m d e i0 j]) 3
      (fun _ _ => by simp)
    simp only [List.length_range] at hi
    omega
  have hR : ∀ j0, (iterR m d e j0).length ≤ 24 * m + e + 6 := by
    intro j0; unfold iterR kR qR xorXR setJ
    simp only [List.length_append, List.length_reverse, List.length_map, List.length_range]
    have := mand_len (dflt m d e) (zL m (wR m e)) (wEqx m e) (aB m d e)
    have hl : (zL m (wR m e)).length = m := by simp [zL]
    have hs := length_flatMap_le (List.range e) (fun r => if j0.testBit r then
      [gCnot (dflt m d e) (wEqx m e) (wJ m r)] else []) 1 (fun _ _ => by split_ifs <;> simp)
    simp only [List.length_range] at hs
    omega
  unfold compG onesG loopY sameG flG loopR xorXY
  simp only [List.length_append, List.length_map, List.length_range, List.length_singleton]
  have h1 := length_flatMap_le (List.range d) (iterY m d e) _ (fun i0 _ => hY i0)
  have h2 := length_flatMap_le (List.range d) (iterR m d e) _ (fun j0 _ => hR j0)
  have h3 := mand_len (dflt m d e) (zL m (wY m)) (wSm m e) (aB m d e)
  have h4 := mand_len (dflt m d e) [(wV m e, true), (wSm m e, false)] (wFl m e) (aB m d e)
  have hl : (zL m (wY m)).length = m := by simp [zL]
  simp only [List.length_range, List.length_cons, List.length_nil] at h1 h2 h4
  nlinarith

theorem actG_len : (actG m d e).length ≤ 3 * m + 3 * e + 50 := by
  unfold actG tG
  simp only [List.length_append, List.length_singleton]
  have h1 := mand_len (dflt m d e) [(wC m d e, true), (wFl m e, false)] (wT m e) (aB m d e)
  have h2 := length_flatMap_le (List.range m) (fun k => fred m d e (wX m k) (wY m k)) 3
    (fun _ _ => by simp [fred])
  have h3 := length_flatMap_le (List.range e) (fun r => fred m d e (wI m d e r) (wJ m r)) 3
    (fun _ _ => by simp [fred])
  simp only [List.length_range, List.length_cons, List.length_nil] at h1 h2 h3
  omega

theorem eD_le (d : ℕ) : eD d ≤ d := by
  unfold eD; split_ifs with h
  · omega
  · have := Nat.log2_lt (n := d - 1) (k := d - 1) (by omega)
    have h2 : d - 1 < 2 ^ (d - 1) := Nat.lt_two_pow_self
    have := this.2 h2
    omega

theorem gates_len (hed : e ≤ d) : (gates m d e).length ≤ 200 * (m + d + 1) ^ 2 := by
  unfold gates
  simp only [List.length_append, List.length_reverse]
  have := compG_len m d e hed; have := actG_len m d e
  nlinarith

end sz

end G34

set_option autoImplicit false

namespace G34
open OAI.RationalHitting OAI.RationalHitting.StackLanguage Function

theorem rep_cons (n : ℕ) (l : List Bool) :
    true :: (List.replicate n true ++ l) = List.replicate n true ++ true :: l := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.cons_append, ih, List.cons_append]

def progCount : Program (Fin 2) :=
  .loop 0 (.branch 0 .skip (.drop 0) (.seq (.drop 0) (.push 1 true)))

theorem eval_progCount (s : Store (Fin 2)) :
    ∃ t ≤ 5 * (s 0).length + 1, Eval progCount s
      (update (update s 0 []) 1 (List.replicate ((s 0).count true) true ++ s 1)) t := by
  unfold progCount
  generalize he : s 0 = w
  induction w generalizing s with
  | nil =>
    refine ⟨1, by simp, ?_⟩
    have hh : update (update s 0 []) 1 (List.replicate (([] : List Bool).count true) true ++ s 1) = s := by
      funext k; fin_cases k <;> simp_all
    rw [hh]; exact Eval.whileNil he
  | cons x w ih =>
    cases x with
    | false =>
      let u := update s 0 w
      have e1 : Eval (Program.branch 0 .skip (.drop 0) (.seq (.drop 0) (.push 1 true))) s u (1 + 1) :=
        Eval.branchFalse (ls := w) he (by simpa [u, he] using Eval.drop (0 : Fin 2) s)
      obtain ⟨t, ht, e3⟩ := ih u (by simp [u])
      have hh := Eval.whileCons (by simp [he]) e1 e3
      refine ⟨1 + (1 + 1) + t, by simp; omega, ?_⟩
      convert hh using 1
      funext k; fin_cases k <;> simp [u]
    | true =>
      let u := update s 0 w
      let v := update u 1 (true :: s 1)
      have e1 : Eval (Program.branch 0 .skip (.drop 0) (.seq (.drop 0) (.push 1 true))) s v
          (1 + (1 + 1 + 1)) :=
        Eval.branchTrue (ls := w) he (Eval.seq (by simpa [u, he] using Eval.drop (0 : Fin 2) s)
          (by simpa [v, u] using Eval.push (1 : Fin 2) true u))
      obtain ⟨t, ht, e3⟩ := ih v (by simp [v, u])
      have hh := Eval.whileCons (by simp [he]) e1 e3
      refine ⟨1 + (1 + (1 + 1 + 1)) + t, by simp; omega, ?_⟩
      convert hh using 1
      funext k; fin_cases k <;> simp [v, u] <;> rw [List.replicate_succ, List.cons_append, rep_cons]

def countTrueP : Procedure _root_.id unaryCode (fun w : List Bool => w.count true) where
  Registers := Fin 2
  finite := inferInstance
  decEq := inferInstance
  input := 0
  output := 1
  program := progCount
  bound := 5 * TimeBound.variable + 1
  correct a := by
    obtain ⟨t, ht, h⟩ := eval_progCount (single 0 a)
    refine ⟨t, by simp at ht ⊢; omega, ?_⟩
    convert h using 1
    · rfl
    · funext k; fin_cases k <;> simp [single, unaryCode, Function.update_apply]
  size a := by
    simp [unaryCode]
    have := List.count_le_length (a := true) (l := a); omega

theorem eval_drain (s : Store (Fin 2)) :
    Eval (.loop 0 (.drop 0)) s (update s 0 []) (2 * (s 0).length + 1) := by
  generalize he : s 0 = w
  induction w generalizing s with
  | nil =>
    have hh : update s 0 [] = s := by funext k; fin_cases k <;> simp_all
    rw [hh]; exact Eval.whileNil he
  | cons x w ih =>
    let u := update s 0 w
    have e3 := ih u (by simp [u])
    have hh := Eval.whileCons (s := s) (by simp [he]) (by simpa [u, he] using Eval.drop (0 : Fin 2) s) e3
    convert hh using 1
    · funext k; fin_cases k <;> simp [u]
    · simp; omega

def progLead : Program (Fin 2) :=
  .loop 0 (.branch 0 .skip (.loop 0 (.drop 0)) (.seq (.drop 0) (.push 1 true)))

theorem eval_progLead (s : Store (Fin 2)) :
    ∃ t ≤ 5 * (s 0).length + 4, Eval progLead s
      (update (update s 0 []) 1 (List.replicate ((s 0).takeWhile id).length true ++ s 1)) t := by
  unfold progLead
  generalize he : s 0 = w
  induction w generalizing s with
  | nil =>
    refine ⟨1, by simp, ?_⟩
    have hh : update (update s 0 []) 1
        (List.replicate (([] : List Bool).takeWhile id).length true ++ s 1) = s := by
      funext k; fin_cases k <;> simp_all
    rw [hh]; exact Eval.whileNil he
  | cons x w ih =>
    cases x with
    | false =>
      have e1 : Eval (Program.branch 0 .skip (.loop 0 (.drop 0)) (.seq (.drop 0) (.push 1 true))) s
          (update s 0 []) (1 + (2 * (false :: w).length + 1)) :=
        Eval.branchFalse (ls := w) he (by have := eval_drain s; rwa [he] at this)
      have e3 : Eval (.loop 0 (.branch 0 .skip (.loop 0 (.drop 0)) (.seq (.drop 0) (.push 1 true))))
          (update s 0 []) (update s 0 []) 1 := Eval.whileNil (by simp)
      have hh := Eval.whileCons (by simp [he]) e1 e3
      refine ⟨1 + (1 + (2 * (false :: w).length + 1)) + 1, by simp; omega, ?_⟩
      convert hh using 1
      funext k; fin_cases k <;> simp
    | true =>
      let u := update s 0 w
      let v := update u 1 (true :: s 1)
      have e1 : Eval (Program.branch 0 .skip (.loop 0 (.drop 0)) (.seq (.drop 0) (.push 1 true))) s v
          (1 + (1 + 1 + 1)) :=
        Eval.branchTrue (ls := w) he (Eval.seq (by simpa [u, he] using Eval.drop (0 : Fin 2) s)
          (by simpa [v, u] using Eval.push (1 : Fin 2) true u))
      obtain ⟨t, ht, e3⟩ := ih v (by simp [v, u])
      have hh := Eval.whileCons (by simp [he]) e1 e3
      refine ⟨1 + (1 + (1 + 1 + 1)) + t, by simp; omega, ?_⟩
      convert hh using 1
      funext k; fin_cases k <;> simp [v, u] <;> rw [List.replicate_succ, List.cons_append, rep_cons]

def leadTrueP : Procedure _root_.id unaryCode (fun w : List Bool => (w.takeWhile id).length) where
  Registers := Fin 2
  finite := inferInstance
  decEq := inferInstance
  input := 0
  output := 1
  program := progLead
  bound := 5 * TimeBound.variable + 4
  correct a := by
    obtain ⟨t, ht, h⟩ := eval_progLead (single 0 a)
    refine ⟨t, by simp at ht ⊢; omega, ?_⟩
    convert h using 1
    · rfl
    · funext k; fin_cases k <;> simp [single, unaryCode, Function.update_apply]
  size a := by
    simp [unaryCode]
    have := (List.takeWhile_sublist (p := id) (l := a)).length_le; omega

theorem P_countTrue : Poly (fun a : BitWord => Unary.mk (a.val.count true)) :=
  (show Feasible _root_.id unaryCode (fun w : List Bool => w.count true) from ⟨countTrueP⟩).recode
    _ _ _ BitWord.val (by intro a; rfl) (by intro a; rfl)

theorem P_leadTrue : Poly (fun a : BitWord => Unary.mk (a.val.takeWhile id).length) :=
  (show Feasible _root_.id unaryCode (fun w : List Bool => (w.takeWhile id).length) from ⟨leadTrueP⟩).recode
    _ _ _ BitWord.val (by intro a; rfl) (by intro a; rfl)

end G34

set_option autoImplicit false

namespace G34
open OAI.RationalHitting.StackLanguage (Unary BitWord Coding doubleBelow doubleState)

abbrev PP {A B : Type} [Coding A] [Coding B] (f : A → B) : Prop :=
  OAI.RationalHitting.StackLanguage.Poly f

section
variable {A : Type} [Coding A]

theorem P_uc (c : ℕ) : PP (fun _ : A => (⟨c⟩ : Unary)) := OAI.RationalHitting.StackLanguage.Poly.const _

theorem P_add {f g : A → Unary} (hf : PP f) (hg : PP g) :
    PP (fun a => (⟨(f a).val + (g a).val⟩ : Unary)) := OAI.RationalHitting.StackLanguage.Poly.unaryAdd.comp (hf.pair hg)

theorem P_mul {f g : A → Unary} (hf : PP f) (hg : PP g) :
    PP (fun a => (⟨(f a).val * (g a).val⟩ : Unary)) := OAI.RationalHitting.StackLanguage.Poly.unaryMul.comp (hf.pair hg)

theorem P_sub {f g : A → Unary} (hf : PP f) (hg : PP g) :
    PP (fun a => (⟨(f a).val - (g a).val⟩ : Unary)) := OAI.RationalHitting.StackLanguage.Poly.unarySub.comp (hf.pair hg)

theorem P_div {f g : A → Unary} (hf : PP f) (hg : PP g) :
    PP (fun a => (⟨(f a).val / (g a).val⟩ : Unary)) := OAI.RationalHitting.StackLanguage.Poly.unaryDiv.comp (hf.pair hg)

theorem P_mod {f g : A → Unary} (hf : PP f) (hg : PP g) :
    PP (fun a => (⟨(f a).val % (g a).val⟩ : Unary)) := OAI.RationalHitting.StackLanguage.Poly.unaryMod.comp (hf.pair hg)

theorem P_lt {f g : A → Unary} (hf : PP f) (hg : PP g) :
    PP (fun a => decide ((f a).val < (g a).val)) := OAI.RationalHitting.StackLanguage.Poly.unaryLt.comp (hf.pair hg)

theorem P_eq {f g : A → Unary} (hf : PP f) (hg : PP g) :
    PP (fun a => decide ((f a).val = (g a).val)) := OAI.RationalHitting.StackLanguage.Poly.unaryEq.comp (hf.pair hg)

theorem P_and {f g : A → Bool} (hf : PP f) (hg : PP g) : PP (fun a => f a && g a) :=
  OAI.RationalHitting.StackLanguage.Poly.boolAnd.comp (hf.pair hg)

theorem P_not {f : A → Bool} (hf : PP f) : PP (fun a => !f a) := OAI.RationalHitting.StackLanguage.Poly.boolNot.comp hf

theorem P_cond {B : Type} [Coding B] {c : A → Bool} {f g : A → B} (hc : PP c) (hf : PP f)
    (hg : PP g) : PP (fun a => if c a then f a else g a) := OAI.RationalHitting.StackLanguage.Poly.cond hc hf hg

theorem P_wapp {f g : A → BitWord} (hf : PP f) (hg : PP g) :
    PP (fun a => (⟨(f a).val ++ (g a).val⟩ : BitWord)) := OAI.RationalHitting.StackLanguage.Poly.wordAppend.comp (hf.pair hg)

theorem P_u2w : PP (fun u : Unary => (⟨List.replicate u.val true⟩ : BitWord)) :=
  (OAI.RationalHitting.StackLanguage.Feasible.id OAI.RationalHitting.StackLanguage.unaryCode).recode
    _ _ _ Unary.val (fun _ => rfl) (fun _ => rfl)

theorem P_cn {f : A → Unary} (hf : PP f) :
    PP (fun a => (⟨SignFreeOracle.Separation.codeNat (f a).val⟩ : BitWord)) :=
  P_wapp (P_u2w.comp hf) (OAI.RationalHitting.StackLanguage.Poly.const _)

theorem P_fst {B : Type} [Coding B] : PP (fun a : A × B => a.1) := OAI.RationalHitting.StackLanguage.Poly.fst
theorem P_snd {B : Type} [Coding B] : PP (fun a : A × B => a.2) := OAI.RationalHitting.StackLanguage.Poly.snd

theorem P_lapp {B : Type} [Coding B] {f g : A → List B} (hf : PP f) (hg : PP g) :
    PP (fun a => f a ++ g a) := OAI.RationalHitting.StackLanguage.Poly.listAppend.comp (hf.pair hg)

theorem P_lsing {B : Type} [Coding B] {f : A → B} (hf : PP f) : PP (fun a => [f a]) :=
  OAI.RationalHitting.StackLanguage.Poly.listSingleton.comp hf

theorem P_lnil {B : Type} [Coding B] : PP (fun _ : A => ([] : List B)) := OAI.RationalHitting.StackLanguage.Poly.const _

theorem P_fmap {B : Type} [Coding B] {n : A → Unary} {f : A × Unary → List B} (hn : PP n) (hf : PP f) :
    PP (fun a => (List.range (n a).val).flatMap (fun i => f (a, ⟨i⟩))) :=
  OAI.RationalHitting.StackLanguage.Poly.flatMapUp (n := fun a => (n a).val) hn hf

theorem P_tab {B : Type} [Coding B] {n : A → Unary} {f : A × Unary → B} (hn : PP n) (hf : PP f) :
    PP (fun a => (List.range (n a).val).map (fun i => f (a, ⟨i⟩))) :=
  OAI.RationalHitting.StackLanguage.Poly.tabulateUp (n := fun a => (n a).val) hn hf

theorem P_len {B : Type} [Coding B] {f : A → List B} (hf : PP f) :
    PP (fun a => (⟨(f a).length⟩ : Unary)) := OAI.RationalHitting.StackLanguage.Poly.listLength.comp hf

theorem P_concat {f : A → List BitWord} (hf : PP f) :
    PP (fun a => (⟨(f a).flatMap BitWord.val⟩ : BitWord)) := OAI.RationalHitting.StackLanguage.Poly.wordConcat.comp hf

end

theorem P_rev : PP (fun l : List BitWord => l.reverse) := by
  have hg : PP (fun x : List BitWord × Unary =>
      ((x.1.drop ((⟨x.1.length - 1 - x.2.val⟩ : Unary).val)).headD default)) :=
    (OAI.RationalHitting.StackLanguage.Poly.listGetD (A := BitWord) default).comp
      ((P_sub (P_sub (P_len P_fst) (P_uc 1)) P_snd).pair P_fst)
  have h := P_tab (n := fun l : List BitWord => (⟨l.length⟩ : Unary)) (P_len OAI.RationalHitting.StackLanguage.Poly.id) hg
  refine h.of_eq ?_
  intro l
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range, List.getElem_reverse]
    rw [List.headD_eq_head?_getD, List.head?_drop, List.getElem?_eq_getElem (by omega)]
    rfl

theorem P_rev' {A : Type} [Coding A] {f : A → List BitWord} (hf : PP f) : PP (fun a => (f a).reverse) :=
  P_rev.comp hf

theorem doubleBelow_iterate_ge (t k : ℕ) (hk : t.size ≤ k) : (doubleBelow t)^[k] 1 = 2 ^ t.size := by
  induction k with
  | zero =>
    have : t.size = 0 := by omega
    rw [this]; rfl
  | succ k ih =>
    by_cases h : t.size ≤ k
    · rw [Function.iterate_succ_apply', ih h]
      have : ¬ 2 ^ t.size ≤ t := by
        intro h2; have := Nat.lt_size_self t; omega
      simp [doubleBelow, this]
    · have : t.size = k + 1 := by omega
      rw [this, OAI.RationalHitting.StackLanguage.doubleBelow_iterate_pow t (k + 1) (by omega)]

theorem P_pow2cap : PP (fun x : Unary × Unary =>
    (⟨(doubleBelow x.1.val)^[x.2.val] 1⟩ : Unary)) := by
  have hh := OAI.RationalHitting.StackLanguage.Poly.doubleState_poly.iterate
    (2 * OAI.RationalHitting.TimeBound.variable) (by
    intro n a i hi
    rw [OAI.RationalHitting.StackLanguage.doubleState_iterate]
    have hb := OAI.RationalHitting.StackLanguage.doubleBelow_iterate_bound a.1.val a.2.val i
    simp only [OAI.RationalHitting.TimeBound.eval_mul, OAI.RationalHitting.TimeBound.eval_numeral,
      OAI.RationalHitting.TimeBound.eval_variable, OAI.RationalHitting.StackLanguage.pairCode_length,
      OAI.RationalHitting.StackLanguage.unaryCode_length,
      OAI.RationalHitting.StackLanguage.prod_code_length,
      OAI.RationalHitting.StackLanguage.unary_code_length]
    omega)
  have hout := (show PP (Prod.snd : Unary × Unary → Unary) from P_snd).comp
    (hh.comp ((show PP (fun x : Unary × Unary => x.2) from P_snd).pair
      ((show PP (fun x : Unary × Unary => x.1) from P_fst).pair (P_uc 1))))
  exact hout.of_eq (by intro x; simp [OAI.RationalHitting.StackLanguage.doubleState_iterate])

theorem testBit_eq_div (n k : ℕ) :
    n.testBit k = decide ((n / (doubleBelow n)^[k] 1) % 2 = 1) := by
  by_cases hk : k ≤ n.size
  · rw [OAI.RationalHitting.StackLanguage.doubleBelow_iterate_pow n k hk, Nat.testBit,
      Nat.shiftRight_eq_div_pow]
    by_cases h : n / 2 ^ k % 2 = 1 <;> simp [Nat.one_and_eq_mod_two, h]
  · rw [doubleBelow_iterate_ge n k (by omega), Nat.div_eq_of_lt (Nat.lt_size_self n),
      Nat.testBit_eq_false_of_lt]
    · rfl
    · exact lt_of_lt_of_le (Nat.lt_size_self n) (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem P_testBit {A : Type} [Coding A] {f g : A → Unary} (hf : PP f) (hg : PP g) :
    PP (fun a => (f a).val.testBit (g a).val) := by
  have h := P_eq (P_mod (P_div hf (P_pow2cap.comp (hf.pair hg))) (P_uc (A := A) 2)) (P_uc 1)
  exact h.of_eq (fun a => (testBit_eq_div _ _).symm)

end G34

set_option autoImplicit false

namespace G34
open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation

def cX (N dv t : ℕ) : List Bool := codeNat 0 ++ codeNat (if t < N then t else dv)
def cC (N dv c t : ℕ) : List Bool :=
  if c < N ∧ t < N ∧ c ≠ t then codeNat 1 ++ codeNat c ++ codeNat t else codeNat 0 ++ codeNat dv
def cT (N dv a b t : ℕ) : List Bool :=
  if a < N ∧ b < N ∧ t < N ∧ a ≠ b ∧ a ≠ t ∧ b ≠ t then
    codeNat 2 ++ codeNat a ++ codeNat b ++ codeNat t
  else codeNat 0 ++ codeNat dv
def cQ (addr : List ℕ) (t : ℕ) : List Bool :=
  codeNat 3 ++ codeNat addr.length ++ (addr.map codeNat).flatten ++ codeNat t

section
variable {N : ℕ}

theorem do_val (l : List (Fin N)) : (do let a ← l; pure (a : ℕ) : List ℕ) = l.map Fin.val := by
  induction l with
  | nil => rfl
  | cons x l ih => simp_all

theorem code_gX (d : Fin N) (t : ℕ) : (gX d t).code = cX N d.val t := by
  unfold gX finOr cX; split_ifs <;> simp [StoqGate.code]

theorem code_gCnot (d : Fin N) (c t : ℕ) : (gCnot d c t).code = cC N d.val c t := by
  unfold gCnot cC; split_ifs <;> simp [StoqGate.code]

theorem code_gToff (d : Fin N) (a b t : ℕ) : (gToff d a b t).code = cT N d.val a b t := by
  unfold gToff cT; split_ifs <;> simp [StoqGate.code]

theorem code_gQuery (d : Fin N) (addr : List ℕ) (t : ℕ)
    (h1 : ∀ a ∈ addr, a < N) (h2 : t < N) (h3 : addr.Nodup) (h4 : t ∉ addr) :
    (gQuery d addr t).code = cQ addr t := by
  have h : (∀ a ∈ addr, a < N) ∧ t < N ∧ addr.Nodup ∧ t ∉ addr := ⟨h1, h2, h3, h4⟩
  have hm : (do let a ← addr.pmap (fun a ha => (⟨a, ha⟩ : Fin N)) h.1; pure (a : ℕ) : List ℕ) =
      addr := by
    rw [do_val, List.map_pmap]; simp [List.pmap_eq_map]
  rw [gQuery, dif_pos h]
  unfold StoqGate.code cQ
  simp only [List.length_pmap]
  rw [hm]

def accL (acc : Lit) (a j : ℕ) : Lit := if j = 0 then acc else (a + j - 1, true)

theorem mandAux_unroll (d : Fin N) (t : ℕ) (k : ℕ) :
    ∀ (acc : Lit) (a : ℕ) (L : ℕ → Lit),
    mandAux d acc ((List.range k).map L) t a =
      (List.range k).flatMap (fun j => tofLit d (accL acc a j) (L j) (a + j)) ++
        cnotLit d (accL acc a k) t ++
        (List.range k).flatMap (fun i => tofLit d (accL acc a (k - 1 - i)) (L (k - 1 - i))
          (a + (k - 1 - i))) := by
  induction k with
  | zero => intro acc a L; simp [mandAux, accL]
  | succ k ih =>
    intro acc a L
    conv_lhs => rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [mandAux]
    rw [ih (a, true) (a + 1) (L ∘ Nat.succ)]
    have eA : ∀ j, accL (a, true) (a + 1) j = accL acc a (j + 1) := by
      intro j; unfold accL
      rw [if_neg (show j + 1 ≠ 0 by omega)]
      by_cases h : j = 0
      · rw [if_pos h]; subst h; rfl
      · rw [if_neg h]; exact Prod.ext (by simp only; omega) rfl
    have hT : ∀ j, tofLit d (accL (a, true) (a + 1) j) ((L ∘ Nat.succ) j) (a + 1 + j) =
        tofLit d (accL acc a (j + 1)) (L (j + 1)) (a + (j + 1)) := by
      intro j; rw [eA j]; simp only [Function.comp, Nat.succ_eq_add_one]; congr 1; omega
    have hR : ∀ i ∈ List.range k, tofLit d (accL (a, true) (a + 1) (k - 1 - i)) ((L ∘ Nat.succ) (k - 1 - i))
        (a + 1 + (k - 1 - i)) =
        tofLit d (accL acc a (k + 1 - 1 - i)) (L (k + 1 - 1 - i)) (a + (k + 1 - 1 - i)) := by
      intro i hi
      simp only [List.mem_range] at hi
      rw [hT (k - 1 - i), show k - 1 - i + 1 = k + 1 - 1 - i by omega]
    rw [List.flatMap_congr hR, eA k]
    simp only [hT]
    have hF : (List.range (k + 1)).flatMap (fun j => tofLit d (accL acc a j) (L j) (a + j)) =
        tofLit d acc (L 0) a ++
          (List.range k).flatMap (fun j => tofLit d (accL acc a (j + 1)) (L (j + 1)) (a + (j + 1))) := by
      rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      simp [accL, Function.comp_def]
    have hB : (List.range (k + 1)).flatMap (fun i => tofLit d (accL acc a (k + 1 - 1 - i))
        (L (k + 1 - 1 - i)) (a + (k + 1 - 1 - i))) =
        (List.range k).flatMap (fun i => tofLit d (accL acc a (k + 1 - 1 - i))
          (L (k + 1 - 1 - i)) (a + (k + 1 - 1 - i))) ++ tofLit d acc (L 0) a := by
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
        show k + 1 - 1 - k = 0 by omega]
      simp [accL]
    rw [hF, hB]
    simp only [List.append_assoc]

end

end G34

set_option autoImplicit false

namespace G34
open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation
open OAI.RationalHitting.StackLanguage (BitWord)

def cw {N : ℕ} (L : List (StoqGate N)) : List BitWord := L.map (fun g => ⟨g.code⟩)

theorem cw_append {N : ℕ} (L1 L2 : List (StoqGate N)) : cw (L1 ++ L2) = cw L1 ++ cw L2 := by
  simp [cw]

theorem cw_flatMap {N : ℕ} {α : Type} (L : List α) (B : α → List (StoqGate N)) :
    cw (L.flatMap B) = L.flatMap (fun a => cw (B a)) := by
  simp [cw, List.map_flatMap]

theorem cw_reverse {N : ℕ} (L : List (StoqGate N)) : cw L.reverse = (cw L).reverse := by
  simp [cw, List.map_reverse]

def negW (N dv w : ℕ) (p : Bool) : List BitWord := if p then [] else [⟨cX N dv w⟩]
def tofW (N dv w1 : ℕ) (p1 : Bool) (w2 : ℕ) (p2 : Bool) (a : ℕ) : List BitWord :=
  negW N dv w1 p1 ++ negW N dv w2 p2 ++ [⟨cT N dv w1 w2 a⟩] ++ negW N dv w1 p1 ++ negW N dv w2 p2
def cnotW (N dv w : ℕ) (p : Bool) (t : ℕ) : List BitWord :=
  negW N dv w p ++ [⟨cC N dv w t⟩] ++ negW N dv w p

section
variable {N : ℕ}

theorem cw_negX (d : Fin N) (l : Lit) : cw (negX d l) = negW N d.val l.1 l.2 := by
  unfold negX negW cw; split_ifs <;> simp [code_gX]

theorem cw_tofLit (d : Fin N) (l1 l2 : Lit) (a : ℕ) :
    cw (tofLit d l1 l2 a) = tofW N d.val l1.1 l1.2 l2.1 l2.2 a := by
  unfold tofLit tofW
  simp only [cw_append, cw_negX]
  simp [cw, code_gToff]

theorem cw_cnotLit (d : Fin N) (l : Lit) (t : ℕ) :
    cw (cnotLit d l t) = cnotW N d.val l.1 l.2 t := by
  unfold cnotLit cnotW
  simp only [cw_append, cw_negX]
  simp [cw, code_gCnot]

def accW (b0 a j : ℕ) : ℕ := if j = 0 then b0 else a + j - 1
def accP (p0 : Bool) (j : ℕ) : Bool := if j = 0 then p0 else true

def mandRegW (N dv K b0 : ℕ) (p : ℕ → Bool) (t a : ℕ) : List BitWord :=
  if K = 0 then [⟨cX N dv t⟩] else
    (List.range (K - 1)).flatMap (fun j =>
      tofW N dv (accW b0 a j) (accP (p 0) j) (b0 + 1 + j) (p (j + 1)) (a + j)) ++
    cnotW N dv (accW b0 a (K - 1)) (accP (p 0) (K - 1)) t ++
    (List.range (K - 1)).flatMap (fun i =>
      tofW N dv (accW b0 a (K - 2 - i)) (accP (p 0) (K - 2 - i)) (b0 + 1 + (K - 2 - i))
        (p (K - 2 - i + 1)) (a + (K - 2 - i)))

theorem cw_mandReg (d : Fin N) (K b0 : ℕ) (p : ℕ → Bool) (t a : ℕ) :
    cw (mand d ((List.range K).map (fun r => (b0 + r, p r))) t a) =
      mandRegW N d.val K b0 p t a := by
  unfold mandRegW
  cases K with
  | zero => simp [mand, cw, code_gX]
  | succ k =>
    rw [if_neg (by omega), List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [mand]
    rw [show ((fun r => (b0 + r, p r)) ∘ Nat.succ) = (fun r => ((b0 + 1 + r, p (r + 1)) : Lit)) by
      funext r; simp [Nat.succ_eq_add_one]; omega]
    rw [mandAux_unroll, cw_append, cw_append, cw_flatMap, cw_flatMap, cw_cnotLit]
    simp only [cw_tofLit, Nat.add_sub_cancel, Nat.add_zero]
    have hA : ∀ j, accL (b0, p 0) a j = (accW b0 a j, accP (p 0) j) := by
      intro j; unfold accL accW accP; split_ifs <;> rfl
    simp only [hA, show k + 1 - 2 = k - 1 by omega]

end

end G34

set_option autoImplicit false

namespace G34
open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation
open OAI.RationalHitting.StackLanguage (BitWord)

section pieces
variable (m d e : ℕ)

def addrC (b0 i0 j : ℕ) : List Bool := ((addr m e (fun k => b0 + k) i0 j).map codeNat).flatten

theorem addrC_eq (b0 i0 j : ℕ) : addrC m e b0 i0 j =
    (List.range m).flatMap (fun k => codeNat (4 * m + e + 11 + k)) ++ codeNat (3 * m + e + 8) ++
    (List.range m).flatMap (fun k => codeNat (b0 + k)) ++
    (List.range i0).flatMap (fun k => codeNat (4 * m + e + 11 + (m + k))) ++
    codeNat (3 * m + e + 9) ++
    (List.range j).flatMap (fun k => codeNat (4 * m + e + 11 + (m + i0 + k))) ++
    codeNat (3 * m + e + 10) := by
  simp [addrC, addr, wO, wZ, List.flatMap_def, List.map_map, Function.comp_def]

theorem addr_length' (b0 i0 j : ℕ) : (addr m e (fun k => b0 + k) i0 j).length = 2 * m + i0 + j + 3 := by
  simp [addr]; ring

def qW (b0 i0 j t : ℕ) : BitWord := ⟨codeNat 3 ++ codeNat (2 * m + i0 + j + 3) ++ addrC m e b0 i0 j ++ codeNat t⟩

theorem code_query (b0 i0 j t : ℕ) (h1 : ∀ a ∈ addr m e (fun k => b0 + k) i0 j, a < NN m d e)
    (h2 : t < NN m d e) (h3 : (addr m e (fun k => b0 + k) i0 j).Nodup)
    (h4 : t ∉ addr m e (fun k => b0 + k) i0 j) :
    (⟨(gQuery (dflt m d e) (addr m e (fun k => b0 + k) i0 j) t).code⟩ : BitWord) = qW m e b0 i0 j t := by
  rw [code_gQuery _ _ _ h1 h2 h3 h4]; unfold cQ qW addrC; rw [addr_length']

abbrev Nn := NN m d e
abbrev dv := wC m d e

def onesW : List BitWord := (List.range (2 * m + d)).map (fun k => ⟨cX (Nn m d e) (dv m d e) (wO m e k)⟩)

def innerYW (i0 : ℕ) : List BitWord :=
  (List.range m).flatMap (fun j => [qW m e m i0 j (wS m e),
    ⟨cT (Nn m d e) (dv m d e) (wEq m e) (wS m e) (wY m j)⟩, qW m e m i0 j (wS m e)])

def eqW (i0 : ℕ) : List BitWord :=
  mandRegW (Nn m d e) (dv m d e) e (7 * m + 2 * e + d + 14) (fun r => i0.testBit r) (wEq m e) (aB m d e)

def iterYW (i0 : ℕ) : List BitWord :=
  eqW m d e i0 ++ innerYW m d e i0 ++ [⟨cC (Nn m d e) (dv m d e) (wEq m e) (wV m e)⟩] ++ eqW m d e i0

def loopYW : List BitWord := (List.range d).flatMap (iterYW m d e)

def xorXYW : List BitWord := (List.range m).map (fun k => ⟨cC (Nn m d e) (dv m d e) (wX m k) (wY m k)⟩)

def sameW : List BitWord :=
  xorXYW m d e ++ mandRegW (Nn m d e) (dv m d e) m (2 * m) (fun _ => false) (wSm m e) (aB m d e) ++
    xorXYW m d e

def flW : List BitWord :=
  [⟨cX (Nn m d e) (dv m d e) (wFl m e)⟩] ++
    mandRegW (Nn m d e) (dv m d e) 2 (wV m e) (fun r => decide (r = 0)) (wFl m e) (aB m d e)

def qRW (j0 : ℕ) : List BitWord := (List.range m).map (fun j => qW m e (2 * m) j0 j (wR m e j))

def xorXRW : List BitWord := (List.range m).map (fun k => ⟨cC (Nn m d e) (dv m d e) (wX m k) (wR m e k)⟩)

def kRW (j0 : ℕ) : List BitWord :=
  qRW m e j0 ++ xorXRW m d e ++
    mandRegW (Nn m d e) (dv m d e) m (3 * m + e + 11) (fun _ => false) (wEqx m e) (aB m d e)

def setJW (j0 : ℕ) : List BitWord :=
  (List.range e).flatMap (fun r => if j0.testBit r then [⟨cC (Nn m d e) (dv m d e) (wEqx m e) (wJ m r)⟩] else [])

def iterRW (j0 : ℕ) : List BitWord := kRW m d e j0 ++ setJW m d e j0 ++ (kRW m d e j0).reverse

def loopRW : List BitWord := (List.range d).flatMap (iterRW m d e)

def compW : List BitWord := onesW m d e ++ loopYW m d e ++ sameW m d e ++ flW m d e ++ loopRW m d e

def tGW : List BitWord :=
  tofW (Nn m d e) (dv m d e) (wC m d e) true (wFl m e) false (aB m d e) ++
    cnotW (Nn m d e) (dv m d e) (aB m d e) true (wT m e) ++
    tofW (Nn m d e) (dv m d e) (wC m d e) true (wFl m e) false (aB m d e)

def fredW (a b : ℕ) : List BitWord :=
  [⟨cC (Nn m d e) (dv m d e) b a⟩, ⟨cT (Nn m d e) (dv m d e) (wT m e) a b⟩, ⟨cC (Nn m d e) (dv m d e) b a⟩]

def actW : List BitWord :=
  tGW m d e ++ (List.range m).flatMap (fun k => fredW m d e (wX m k) (wY m k)) ++
    (List.range e).flatMap (fun r => fredW m d e (wI m d e r) (wJ m r)) ++
    [⟨cT (Nn m d e) (dv m d e) (wC m d e) (wFl m e) (wB m e)⟩] ++ tGW m d e

def gatesW : List BitWord := compW m d e ++ actW m d e ++ (compW m d e).reverse

theorem cw_onesG : cw (onesG m d e) = onesW m d e := by
  simp [cw, onesG, onesW, code_gX, dflt]

theorem cw_innerY (i0 : ℕ) (hi : i0 < d) : cw (innerY m d e i0) = innerYW m d e i0 := by
  unfold innerY innerYW
  rw [cw_flatMap]
  apply List.flatMap_congr
  intro j hj
  simp only [List.mem_range] at hj
  have hq : (⟨(qY m d e i0 j).code⟩ : BitWord) = qW m e m i0 j (wS m e) :=
    code_query m d e m i0 j (wS m e) (addr_lt m d e m i0 j (by omega) hi hj)
      (by unfold wS NN; omega) (addr_nodup m e m i0 j (by omega))
      (not_mem_addr m d e m i0 j (wS m e) (by omega) (by unfold wS; omega) (by unfold wS; omega) hi hj)
  simp only [cw, List.map_cons, List.map_nil, hq, code_gToff, dflt]

theorem eqL_reg (i0 : ℕ) : eqL m d e i0 =
    (List.range e).map (fun r => (7 * m + 2 * e + d + 14 + r, i0.testBit r)) := rfl

theorem cw_iterY (i0 : ℕ) (hi : i0 < d) : cw (iterY m d e i0) = iterYW m d e i0 := by
  unfold iterY iterYW eqW
  rw [cw_append, cw_append, cw_append, eqL_reg, cw_mandReg, cw_innerY m d e i0 hi]
  simp [cw, code_gCnot, dflt]

theorem cw_loopY : cw (loopY m d e) = loopYW m d e := by
  unfold loopY loopYW; rw [cw_flatMap]
  apply List.flatMap_congr; intro i0 hi; exact cw_iterY m d e i0 (List.mem_range.1 hi)

theorem cw_sameG : cw (sameG m d e) = sameW m d e := by
  unfold sameG sameW xorXY xorXYW
  rw [cw_append, cw_append, show zL m (wY m) = (List.range m).map (fun r => (2 * m + r, false)) from rfl,
    cw_mandReg]
  simp [cw, List.map_map, Function.comp_def, code_gCnot, dflt]

theorem cw_flG : cw (flG m d e) = flW m d e := by
  unfold flG flW
  rw [cw_append, show [(wV m e, true), (wSm m e, false)] =
    (List.range 2).map (fun r => (wV m e + r, decide (r = 0))) by simp [wV, wSm, List.range_succ],
    cw_mandReg]
  simp [cw, code_gX, dflt]

theorem cw_kR (j0 : ℕ) (hj0 : j0 < d) : cw (kR m d e j0) = kRW m d e j0 := by
  unfold kR kRW qR qRW xorXR xorXRW
  rw [cw_append, cw_append, show zL m (wR m e) = (List.range m).map (fun r => (3 * m + e + 11 + r, false))
    from rfl, cw_mandReg]
  congr 2
  · simp only [cw, List.map_map]
    apply List.map_congr_left; intro j hj
    simp only [List.mem_range] at hj
    exact code_query m d e (2 * m) j0 j (wR m e j) (addr_lt m d e (2 * m) j0 j (by omega) hj0 hj)
      (by unfold wR NN; omega) (addr_nodup m e (2 * m) j0 j (by omega))
      (not_mem_addr' m d e (2 * m) j0 j (wR m e j) (by omega) (by unfold wR; omega)
        (by unfold wR; omega) (by unfold wR; omega) hj0 hj)
  · simp [cw, code_gCnot, dflt]

theorem cw_setJ (j0 : ℕ) : cw (setJ m d e j0) = setJW m d e j0 := by
  unfold setJ setJW; rw [cw_flatMap]
  apply List.flatMap_congr; intro r _
  split_ifs <;> simp [cw, code_gCnot, dflt]

theorem cw_loopR : cw (loopR m d e) = loopRW m d e := by
  unfold loopR loopRW; rw [cw_flatMap]
  apply List.flatMap_congr; intro j0 hj
  have hj0 := List.mem_range.1 hj
  unfold iterR iterRW
  rw [cw_append, cw_append, cw_reverse, cw_kR m d e j0 hj0, cw_setJ]

theorem cw_compG : cw (compG m d e) = compW m d e := by
  unfold compG compW
  rw [cw_append, cw_append, cw_append, cw_append, cw_onesG, cw_loopY, cw_sameG, cw_flG, cw_loopR]

theorem cw_tG : cw (tG m d e) = tGW m d e := by
  unfold tG tGW
  simp only [mand, mandAux, cw_append, cw_tofLit, cw_cnotLit, dflt]

theorem cw_actG : cw (actG m d e) = actW m d e := by
  unfold actG actW
  rw [cw_append, cw_append, cw_append, cw_append, cw_tG, cw_flatMap, cw_flatMap]
  simp [cw, fred, fredW, code_gCnot, code_gToff, dflt]

theorem cw_gates : cw (gates m d e) = gatesW m d e := by
  unfold gates gatesW
  rw [cw_append, cw_append, cw_reverse, cw_compG, cw_actG]

theorem code_circE : (circE m d e).code =
    codeNat m ++ codeNat m ++ codeNat (nZ m d e) ++ codeNat (e + 1) ++ codeNat (wC m d e) ++
      codeNat (gatesW m d e).length ++ (gatesW m d e).flatMap BitWord.val := by
  unfold StoqCircuit.code
  have h1 : (circE m d e).gates.map StoqGate.code = (cw (gates m d e)).map BitWord.val := by
    simp only [cw, List.map_map]; rfl
  have h2 : (circE m d e).gates.length = (gatesW m d e).length := by
    rw [← cw_gates]; simp only [cw, List.length_map]; rfl
  rw [h1, h2, cw_gates, ← List.flatMap_def]
  rfl

end pieces

end G34

set_option autoImplicit false

namespace G34
open SignFreeOracle.Separation
open OAI.RationalHitting.StackLanguage (BitWord Unary Coding)

section
variable {A : Type} [Coding A]

theorem P_lift {B : Type} [Coding B] {f : A → B} (hf : PP f) : PP (fun y : A × Unary => f y.1) :=
  hf.comp P_fst

theorem P_cX {N dv t : A → Unary} (hN : PP N) (hdv : PP dv) (ht : PP t) :
    PP (fun x => (⟨cX (N x).val (dv x).val (t x).val⟩ : BitWord)) := by
  have h := P_wapp (P_cn (P_uc (A := A) 0)) (P_cn (P_cond (P_lt ht hN) ht hdv))
  refine h.of_eq (fun x => ?_)
  unfold cX; congr 2; split_ifs with h1 h2 h2 <;> simp_all

theorem P_cC {N dv c t : A → Unary} (hN : PP N) (hdv : PP dv) (hc : PP c) (ht : PP t) :
    PP (fun x => (⟨cC (N x).val (dv x).val (c x).val (t x).val⟩ : BitWord)) := by
  have h := P_cond (P_and (P_lt hc hN) (P_and (P_lt ht hN) (P_not (P_eq hc ht))))
    (P_wapp (P_wapp (P_cn (P_uc (A := A) 1)) (P_cn hc)) (P_cn ht))
    (P_wapp (P_cn (P_uc (A := A) 0)) (P_cn hdv))
  refine h.of_eq (fun x => ?_)
  unfold cC
  by_cases hh : (c x).val < (N x).val ∧ (t x).val < (N x).val ∧ (c x).val ≠ (t x).val
  · rw [if_pos hh, if_pos (by simp [hh])]
  · rw [if_neg hh, if_neg (by simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not]; exact hh)]

theorem P_cT {N dv a b t : A → Unary} (hN : PP N) (hdv : PP dv) (ha : PP a) (hb : PP b)
    (ht : PP t) :
    PP (fun x => (⟨cT (N x).val (dv x).val (a x).val (b x).val (t x).val⟩ : BitWord)) := by
  have h := P_cond (P_and (P_lt ha hN) (P_and (P_lt hb hN) (P_and (P_lt ht hN)
      (P_and (P_not (P_eq ha hb)) (P_and (P_not (P_eq ha ht)) (P_not (P_eq hb ht)))))))
    (P_wapp (P_wapp (P_wapp (P_cn (P_uc (A := A) 2)) (P_cn ha)) (P_cn hb)) (P_cn ht))
    (P_wapp (P_cn (P_uc (A := A) 0)) (P_cn hdv))
  refine h.of_eq (fun x => ?_)
  unfold cT
  by_cases hh : (a x).val < (N x).val ∧ (b x).val < (N x).val ∧ (t x).val < (N x).val ∧
      (a x).val ≠ (b x).val ∧ (a x).val ≠ (t x).val ∧ (b x).val ≠ (t x).val
  · rw [if_pos hh, if_pos (by simp [hh])]
  · rw [if_neg hh, if_neg (by simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not]; exact hh)]

theorem P_negW {N dv w : A → Unary} {p : A → Bool} (hN : PP N) (hdv : PP dv) (hw : PP w) (hp : PP p) :
    PP (fun x => negW (N x).val (dv x).val (w x).val (p x)) := by
  have h := P_cond hp (P_lnil (A := A) (B := BitWord)) (P_lsing (P_cX hN hdv hw))
  exact h.of_eq (fun x => by unfold negW; rfl)

theorem P_tofW {N dv w1 w2 a : A → Unary} {p1 p2 : A → Bool} (hN : PP N) (hdv : PP dv)
    (hw1 : PP w1) (hp1 : PP p1) (hw2 : PP w2) (hp2 : PP p2) (ha : PP a) :
    PP (fun x => tofW (N x).val (dv x).val (w1 x).val (p1 x) (w2 x).val (p2 x) (a x).val) := by
  have n1 := P_negW hN hdv hw1 hp1
  have n2 := P_negW hN hdv hw2 hp2
  have h := P_lapp (P_lapp (P_lapp (P_lapp n1 n2) (P_lsing (P_cT hN hdv hw1 hw2 ha))) n1) n2
  exact h.of_eq (fun x => by unfold tofW; rfl)

theorem P_cnotW {N dv w t : A → Unary} {p : A → Bool} (hN : PP N) (hdv : PP dv)
    (hw : PP w) (hp : PP p) (ht : PP t) :
    PP (fun x => cnotW (N x).val (dv x).val (w x).val (p x) (t x).val) := by
  have n1 := P_negW hN hdv hw hp
  have h := P_lapp (P_lapp n1 (P_lsing (P_cC hN hdv hw ht))) n1
  exact h.of_eq (fun x => by unfold cnotW; rfl)

theorem P_mandRegW {N dv K b0 t a : A → Unary} {p : A × Unary → Bool} (hN : PP N) (hdv : PP dv)
    (hK : PP K) (hb0 : PP b0) (hp : PP p) (ht : PP t) (ha : PP a) :
    PP (fun x => mandRegW (N x).val (dv x).val (K x).val (b0 x).val (fun r => p (x, ⟨r⟩))
      (t x).val (a x).val) := by

  have hj : PP (fun y : A × Unary => y.2) := P_snd
  have hN' := P_lift hN; have hdv' := P_lift hdv; have hb0' := P_lift hb0; have ha' := P_lift ha
  have hK' := P_lift hK
  have hp0 : PP (fun y : A × Unary => p (y.1, ⟨0⟩)) := hp.comp (P_fst.pair (P_uc 0))
  have hj0 : PP (fun y : A × Unary => decide (y.2.val = 0)) := P_eq hj (P_uc 0)
  have hAW : ∀ {g : A × Unary → Unary}, PP g → PP (fun y : A × Unary =>
      (⟨accW (b0 y.1).val (a y.1).val (g y).val⟩ : Unary)) := by
    intro g hg
    exact (P_cond (P_eq hg (P_uc 0)) hb0' (P_sub (P_add ha' hg) (P_uc 1))).of_eq
      (fun y => by unfold accW; split_ifs <;> simp_all)
  have hAP : ∀ {g : A × Unary → Unary}, PP g → PP (fun y : A × Unary =>
      accP (p (y.1, ⟨0⟩)) (g y).val) := by
    intro g hg
    exact (P_cond (P_eq hg (P_uc 0)) hp0 (OAI.RationalHitting.StackLanguage.Poly.const true)).of_eq
      (fun y => by unfold accP; split_ifs <;> simp_all)
  have hpg : ∀ {g : A × Unary → Unary}, PP g → PP (fun y : A × Unary => p (y.1, ⟨(g y).val + 1⟩)) := by
    intro g hg; exact hp.comp (P_fst.pair (P_add hg (P_uc 1)))

  have hF := P_fmap (n := fun x => (⟨(K x).val - 1⟩ : Unary)) (P_sub hK (P_uc 1))
    (P_tofW hN' hdv' (hAW hj) (hAP hj) (P_add (P_add hb0' (P_uc 1)) hj) (hpg hj) (P_add ha' hj))

  have hi2 : PP (fun y : A × Unary => (⟨(K y.1).val - 2 - y.2.val⟩ : Unary)) :=
    P_sub (P_sub hK' (P_uc 2)) hj
  have hB := P_fmap (n := fun x => (⟨(K x).val - 1⟩ : Unary)) (P_sub hK (P_uc 1))
    (P_tofW hN' hdv' (hAW hi2) (hAP hi2) (P_add (P_add hb0' (P_uc 1)) hi2) (hpg hi2) (P_add ha' hi2))

  have hk1 : PP (fun x : A => (⟨(K x).val - 1⟩ : Unary)) := P_sub hK (P_uc 1)
  have hAWk : PP (fun x : A => (⟨accW (b0 x).val (a x).val ((K x).val - 1)⟩ : Unary)) :=
    (P_cond (P_eq hk1 (P_uc 0)) hb0 (P_sub (P_add ha hk1) (P_uc 1))).of_eq
      (fun x => by unfold accW; split_ifs <;> simp_all)
  have hAPk : PP (fun x : A => accP (p (x, ⟨0⟩)) ((K x).val - 1)) :=
    (P_cond (P_eq hk1 (P_uc 0)) (hp.comp (OAI.RationalHitting.StackLanguage.Poly.id.pair (P_uc 0)))
      (OAI.RationalHitting.StackLanguage.Poly.const true)).of_eq
      (fun x => by unfold accP; split_ifs <;> simp_all)
  have hC := P_cnotW hN hdv hAWk hAPk ht
  have h := P_cond (P_eq hK (P_uc 0)) (P_lsing (P_cX hN hdv ht)) (P_lapp (P_lapp hF hC) hB)
  refine h.of_eq (fun x => ?_)
  unfold mandRegW
  by_cases hk : (K x).val = 0
  · rw [if_pos (by simp [hk]), if_pos hk]
  · rw [if_neg (by simp [hk]), if_neg hk]

end

end G34

set_option autoImplicit false

namespace G34
open SignFreeOracle.Separation
open OAI.RationalHitting.StackLanguage (BitWord Unary Coding)

section
variable {A : Type} [Coding A] {M D : A → Unary}

theorem P_eD (hD : PP D) : PP (fun x => (⟨eD (D x).val⟩ : Unary)) := by
  have h := P_cond (P_lt hD (P_uc 2)) (P_uc 0)
    (P_add (OAI.RationalHitting.StackLanguage.Poly.unaryLogTwo.comp (P_sub hD (P_uc 1))) (P_uc 1))
  refine h.of_eq (fun x => ?_)
  unfold eD
  by_cases h1 : (D x).val < 2
  · rw [if_pos (by simp [h1]), if_pos (by omega)]
  · rw [if_neg (by simp [h1]), if_neg (by omega), Nat.log2_eq_log_two]

theorem P_aff (hM : PP M) (hD : PP D) (a b c k : ℕ) :
    PP (fun x => (⟨a * (M x).val + b * eD (D x).val + c * (D x).val + k⟩ : Unary)) :=
  P_add (P_add (P_add (P_mul (P_uc a) hM) (P_mul (P_uc b) (P_eD hD))) (P_mul (P_uc c) hD)) (P_uc k)

theorem P_affI (hM : PP M) (hD : PP D) (a b c k : ℕ) {I : A → Unary} (hI : PP I) :
    PP (fun x => (⟨a * (M x).val + b * eD (D x).val + c * (D x).val + k + (I x).val⟩ : Unary)) :=
  P_add (P_aff hM hD a b c k) hI

theorem P_NN (hM : PP M) (hD : PP D) :
    PP (fun x => (⟨NN (M x).val (D x).val (eD (D x).val)⟩ : Unary)) :=
  (P_aff hM hD 7 3 1 14).of_eq (fun x => by congr 1; unfold NN; ring)

theorem P_wC (hM : PP M) (hD : PP D) :
    PP (fun x => (⟨wC (M x).val (D x).val (eD (D x).val)⟩ : Unary)) :=
  (P_aff hM hD 7 2 1 13).of_eq (fun x => by congr 1; unfold wC; ring)

end

end G34

set_option autoImplicit false

namespace G34
open SignFreeOracle.Separation
open OAI.RationalHitting.StackLanguage (BitWord Unary Coding)

section
variable {A : Type} [Coding A] {M D : A → Unary}

theorem P_wrange {n : A → Unary} {f : A × Unary → BitWord} (hn : PP n) (hf : PP f) :
    PP (fun a => (⟨(List.range (n a).val).flatMap (fun i => (f (a, ⟨i⟩)).val)⟩ : BitWord)) :=
  OAI.RationalHitting.StackLanguage.Poly.wordRange (n := fun a => (n a).val) hn hf

variable (hM : PP M) (hD : PP D)
include hM hD

theorem P_wO {I : A → Unary} (hI : PP I) :
    PP (fun x => (⟨wO (M x).val (eD (D x).val) (I x).val⟩ : Unary)) :=
  (P_affI hM hD 4 1 0 11 hI).of_eq (fun x => by congr 1; unfold wO; ring)
theorem P_wZ (s : ℕ) : PP (fun x => (⟨wZ (M x).val (eD (D x).val) s⟩ : Unary)) :=
  (P_aff hM hD 3 1 0 (8 + s)).of_eq (fun x => by congr 1; unfold wZ; ring)
theorem P_wS : PP (fun x => (⟨wS (M x).val (eD (D x).val)⟩ : Unary)) :=
  (P_aff hM hD 3 1 0 3).of_eq (fun x => by congr 1; unfold wS; ring)
theorem P_wEq : PP (fun x => (⟨wEq (M x).val (eD (D x).val)⟩ : Unary)) :=
  (P_aff hM hD 3 1 0 4).of_eq (fun x => by congr 1; unfold wEq; ring)
theorem P_wEqx : PP (fun x => (⟨wEqx (M x).val (eD (D x).val)⟩ : Unary)) :=
  (P_aff hM hD 3 1 0 5).of_eq (fun x => by congr 1; unfold wEqx; ring)
theorem P_wT : PP (fun x => (⟨wT (M x).val (eD (D x).val)⟩ : Unary)) :=
  (P_aff hM hD 3 1 0 6).of_eq (fun x => by congr 1; unfold wT; ring)
theorem P_wB : PP (fun x => (⟨wB (M x).val (eD (D x).val)⟩ : Unary)) :=
  (P_aff hM hD 3 1 0 7).of_eq (fun x => by congr 1; unfold wB; ring)
theorem P_wV : PP (fun x => (⟨wV (M x).val (eD (D x).val)⟩ : Unary)) :=
  (P_aff hM hD 3 1 0 0).of_eq (fun x => by congr 1; unfold wV; ring)
theorem P_wSm : PP (fun x => (⟨wSm (M x).val (eD (D x).val)⟩ : Unary)) :=
  (P_aff hM hD 3 1 0 1).of_eq (fun x => by congr 1; unfold wSm; ring)
theorem P_wFl : PP (fun x => (⟨wFl (M x).val (eD (D x).val)⟩ : Unary)) :=
  (P_aff hM hD 3 1 0 2).of_eq (fun x => by congr 1; unfold wFl; ring)
theorem P_wX {I : A → Unary} (hI : PP I) : PP (fun x => (⟨wX (M x).val (I x).val⟩ : Unary)) :=
  (P_affI hM hD 1 0 0 0 hI).of_eq (fun x => by congr 1; unfold wX; ring)
theorem P_wY {I : A → Unary} (hI : PP I) : PP (fun x => (⟨wY (M x).val (I x).val⟩ : Unary)) :=
  (P_affI hM hD 2 0 0 0 hI).of_eq (fun x => by congr 1; unfold wY; ring)
theorem P_wJ {I : A → Unary} (hI : PP I) : PP (fun x => (⟨wJ (M x).val (I x).val⟩ : Unary)) :=
  (P_affI hM hD 3 0 0 0 hI).of_eq (fun x => by congr 1; unfold wJ; ring)
theorem P_wR {I : A → Unary} (hI : PP I) :
    PP (fun x => (⟨wR (M x).val (eD (D x).val) (I x).val⟩ : Unary)) :=
  (P_affI hM hD 3 1 0 11 hI).of_eq (fun x => by congr 1; unfold wR; ring)
theorem P_aB : PP (fun x => (⟨aB (M x).val (D x).val (eD (D x).val)⟩ : Unary)) :=
  (P_aff hM hD 6 1 1 11).of_eq (fun x => by congr 1; unfold aB; ring)
theorem P_wI {I : A → Unary} (hI : PP I) :
    PP (fun x => (⟨wI (M x).val (D x).val (eD (D x).val) (I x).val⟩ : Unary)) :=
  (P_affI hM hD 7 2 1 14 hI).of_eq (fun x => by congr 1; unfold wI; ring)
theorem P_lin (a b c k : ℕ) :
    PP (fun x => (⟨a * (M x).val + b * eD (D x).val + c * (D x).val + k⟩ : Unary)) := P_aff hM hD a b c k

end

section pieces
variable (m d e : ℕ)

theorem addrC_eq' (b0 i0 j : ℕ) : addrC m e b0 i0 j =
    (List.range m).flatMap (fun k => codeNat (wO m e k)) ++ codeNat (wZ m e 0) ++
    (List.range m).flatMap (fun k => codeNat (b0 + k)) ++
    (List.range i0).flatMap (fun k => codeNat (wO m e (m + k))) ++
    codeNat (wZ m e 1) ++
    (List.range j).flatMap (fun k => codeNat (wO m e (m + i0 + k))) ++
    codeNat (wZ m e 2) := by
  simp [addrC, addr, List.flatMap_def, List.map_map, Function.comp_def]

end pieces

section
variable {A : Type} [Coding A] {M D : A → Unary} (hM : PP M) (hD : PP D)
include hM hD

theorem P_addrC {B0 I0 J : A → Unary} (hB0 : PP B0) (hI0 : PP I0) (hJ : PP J) :
    PP (fun x => (⟨addrC (M x).val (eD (D x).val) (B0 x).val (I0 x).val (J x).val⟩ : BitWord)) := by
  have hM' := P_lift (A := A) hM; have hD' := P_lift (A := A) hD
  have hs : PP (fun y : A × Unary => y.2) := P_snd
  have r1 := P_wrange (n := M) hM (P_cn (P_wO hM' hD' hs))
  have r2 := P_wrange (n := M) hM (P_cn (P_add (P_lift hB0) hs))
  have r3 := P_wrange (n := I0) hI0 (P_cn (P_wO hM' hD' (P_add hM' hs)))
  have r4 := P_wrange (n := J) hJ (P_cn (P_wO hM' hD' (P_add (P_add hM' (P_lift hI0)) hs)))
  have h := P_wapp (P_wapp (P_wapp (P_wapp (P_wapp (P_wapp r1 (P_cn (P_wZ hM hD 0))) r2) r3)
    (P_cn (P_wZ hM hD 1))) r4) (P_cn (P_wZ hM hD 2))
  exact h.of_eq (fun x => by rw [addrC_eq'])

theorem P_qW {B0 I0 J T : A → Unary} (hB0 : PP B0) (hI0 : PP I0) (hJ : PP J) (hT : PP T) :
    PP (fun x => qW (M x).val (eD (D x).val) (B0 x).val (I0 x).val (J x).val (T x).val) := by
  have h := P_wapp (P_wapp (P_wapp (P_cn (P_uc (A := A) 3))
    (P_cn (P_add (P_add (P_add (P_mul (P_uc 2) hM) hI0) hJ) (P_uc 3)))) (P_addrC hM hD hB0 hI0 hJ))
    (P_cn hT)
  exact h.of_eq (fun x => rfl)

end

end G34

set_option autoImplicit false

namespace G34
open SignFreeOracle.Separation
open OAI.RationalHitting.StackLanguage (BitWord Unary Coding)

section
variable {A : Type} [Coding A] {M D : A → Unary} (hM : PP M) (hD : PP D)
include hM hD

theorem P_onesW : PP (fun x => onesW (M x).val (D x).val (eD (D x).val)) := by
  have hM' := P_lift (A := A) hM; have hD' := P_lift (A := A) hD
  have h := P_tab (n := fun x => (⟨2 * (M x).val + (D x).val⟩ : Unary))
    (P_add (P_mul (P_uc 2) hM) hD)
    (P_cX (P_NN hM' hD') (P_wC hM' hD') (P_wO hM' hD' P_snd))
  exact h.of_eq (fun x => rfl)

theorem P_innerYW {I0 : A → Unary} (hI0 : PP I0) :
    PP (fun x => innerYW (M x).val (D x).val (eD (D x).val) (I0 x).val) := by
  have hM' := P_lift (A := A) hM; have hD' := P_lift (A := A) hD
  have hq := P_qW hM' hD' hM' (P_lift hI0) P_snd (P_wS hM' hD')
  have h := P_fmap (n := M) hM (P_lapp (P_lsing hq) (P_lapp (P_lsing
    (P_cT (P_NN hM' hD') (P_wC hM' hD') (P_wEq hM' hD') (P_wS hM' hD') (P_wY hM' hD' P_snd)))
    (P_lsing hq)))
  exact h.of_eq (fun x => rfl)

theorem P_eqW {I0 : A → Unary} (hI0 : PP I0) :
    PP (fun x => eqW (M x).val (D x).val (eD (D x).val) (I0 x).val) := by
  have hb := P_add (P_add (P_add (P_mul (P_uc 7) hM) (P_mul (P_uc 2) (P_eD hD))) hD) (P_uc (A := A) 14)
  have h := P_mandRegW (p := fun y : A × Unary => (I0 y.1).val.testBit y.2.val)
    (P_NN hM hD) (P_wC hM hD) (P_eD hD) hb (P_testBit (P_lift hI0) P_snd) (P_wEq hM hD) (P_aB hM hD)
  exact h.of_eq (fun x => rfl)

theorem P_iterYW {I0 : A → Unary} (hI0 : PP I0) :
    PP (fun x => iterYW (M x).val (D x).val (eD (D x).val) (I0 x).val) := by
  have h := P_lapp (P_lapp (P_lapp (P_eqW hM hD hI0) (P_innerYW hM hD hI0))
    (P_lsing (P_cC (P_NN hM hD) (P_wC hM hD) (P_wEq hM hD) (P_wV hM hD)))) (P_eqW hM hD hI0)
  exact h.of_eq (fun x => rfl)

theorem P_loopYW : PP (fun x => loopYW (M x).val (D x).val (eD (D x).val)) := by
  have h := P_fmap (n := D) hD (P_iterYW (P_lift (A := A) hM) (P_lift hD) P_snd)
  exact h.of_eq (fun x => rfl)

theorem P_xorXYW : PP (fun x => xorXYW (M x).val (D x).val (eD (D x).val)) := by
  have hM' := P_lift (A := A) hM; have hD' := P_lift (A := A) hD
  have h := P_tab (n := M) hM (P_cC (P_NN hM' hD') (P_wC hM' hD') (P_wX hM' hD' P_snd)
    (P_wY hM' hD' P_snd))
  exact h.of_eq (fun x => rfl)

theorem P_sameW : PP (fun x => sameW (M x).val (D x).val (eD (D x).val)) := by
  have hmr := P_mandRegW (p := fun _ : A × Unary => false) (P_NN hM hD) (P_wC hM hD) hM
    (P_mul (P_uc 2) hM) (OAI.RationalHitting.StackLanguage.Poly.const false) (P_wSm hM hD) (P_aB hM hD)
  have h := P_lapp (P_lapp (P_xorXYW hM hD) hmr) (P_xorXYW hM hD)
  exact h.of_eq (fun x => rfl)

theorem P_flW : PP (fun x => flW (M x).val (D x).val (eD (D x).val)) := by
  have hmr := P_mandRegW (p := fun y : A × Unary => decide (y.2.val = 0)) (P_NN hM hD) (P_wC hM hD)
    (P_uc 2) (P_wV hM hD) (P_eq P_snd (P_uc 0)) (P_wFl hM hD) (P_aB hM hD)
  have h := P_lapp (P_lsing (P_cX (P_NN hM hD) (P_wC hM hD) (P_wFl hM hD))) hmr
  exact h.of_eq (fun x => rfl)

theorem P_kRW {J0 : A → Unary} (hJ0 : PP J0) :
    PP (fun x => kRW (M x).val (D x).val (eD (D x).val) (J0 x).val) := by
  have hM' := P_lift (A := A) hM; have hD' := P_lift (A := A) hD
  have hq := P_tab (n := M) hM (P_qW hM' hD' (P_mul (P_uc 2) hM') (P_lift hJ0) P_snd
    (P_wR hM' hD' P_snd))
  have hx := P_tab (n := M) hM (P_cC (P_NN hM' hD') (P_wC hM' hD') (P_wX hM' hD' P_snd)
    (P_wR hM' hD' P_snd))
  have hb := P_add (P_add (P_mul (P_uc 3) hM) (P_eD hD)) (P_uc (A := A) 11)
  have hmr := P_mandRegW (p := fun _ : A × Unary => false) (P_NN hM hD) (P_wC hM hD) hM
    hb (OAI.RationalHitting.StackLanguage.Poly.const false) (P_wEqx hM hD) (P_aB hM hD)
  have h := P_lapp (P_lapp hq hx) hmr
  exact h.of_eq (fun x => rfl)

theorem P_setJW {J0 : A → Unary} (hJ0 : PP J0) :
    PP (fun x => setJW (M x).val (D x).val (eD (D x).val) (J0 x).val) := by
  have hM' := P_lift (A := A) hM; have hD' := P_lift (A := A) hD
  have h := P_fmap (n := fun x => (⟨eD (D x).val⟩ : Unary)) (P_eD hD)
    (P_cond (P_testBit (P_lift hJ0) P_snd)
      (P_lsing (P_cC (P_NN hM' hD') (P_wC hM' hD') (P_wEqx hM' hD') (P_wJ hM' hD' P_snd)))
      P_lnil)
  exact h.of_eq (fun x => rfl)

theorem P_iterRW {J0 : A → Unary} (hJ0 : PP J0) :
    PP (fun x => iterRW (M x).val (D x).val (eD (D x).val) (J0 x).val) := by
  have hk := P_kRW hM hD hJ0
  have h := P_lapp (P_lapp hk (P_setJW hM hD hJ0)) (P_rev' hk)
  exact h.of_eq (fun x => rfl)

theorem P_loopRW : PP (fun x => loopRW (M x).val (D x).val (eD (D x).val)) := by
  have h := P_fmap (n := D) hD (P_iterRW (P_lift (A := A) hM) (P_lift hD) P_snd)
  exact h.of_eq (fun x => rfl)

theorem P_compW : PP (fun x => compW (M x).val (D x).val (eD (D x).val)) := by
  have h := P_lapp (P_lapp (P_lapp (P_lapp (P_onesW hM hD) (P_loopYW hM hD)) (P_sameW hM hD))
    (P_flW hM hD)) (P_loopRW hM hD)
  exact h.of_eq (fun x => rfl)

theorem P_tGW : PP (fun x => tGW (M x).val (D x).val (eD (D x).val)) := by
  have ht := P_tofW (p1 := fun _ => true) (p2 := fun _ => false) (P_NN hM hD) (P_wC hM hD)
    (P_wC hM hD) (OAI.RationalHitting.StackLanguage.Poly.const true) (P_wFl hM hD)
    (OAI.RationalHitting.StackLanguage.Poly.const false) (P_aB hM hD)
  have hc := P_cnotW (p := fun _ => true) (P_NN hM hD) (P_wC hM hD) (P_aB hM hD)
    (OAI.RationalHitting.StackLanguage.Poly.const true) (P_wT hM hD)
  have h := P_lapp (P_lapp ht hc) ht
  exact h.of_eq (fun x => rfl)

theorem P_fredW {Wa Wb : A → Unary} (ha : PP Wa) (hb : PP Wb) :
    PP (fun x => fredW (M x).val (D x).val (eD (D x).val) (Wa x).val (Wb x).val) := by
  have hc := P_cC (P_NN hM hD) (P_wC hM hD) hb ha
  have h := P_lapp (P_lsing hc) (P_lapp (P_lsing (P_cT (P_NN hM hD) (P_wC hM hD) (P_wT hM hD) ha hb))
    (P_lsing hc))
  exact h.of_eq (fun x => rfl)

theorem P_actW : PP (fun x => actW (M x).val (D x).val (eD (D x).val)) := by
  have hM' := P_lift (A := A) hM; have hD' := P_lift (A := A) hD
  have h1 := P_fmap (n := M) hM (P_fredW hM' hD' (P_wX hM' hD' P_snd) (P_wY hM' hD' P_snd))
  have h2 := P_fmap (n := fun x => (⟨eD (D x).val⟩ : Unary)) (P_eD hD)
    (P_fredW hM' hD' (P_wI hM' hD' P_snd) (P_wJ hM' hD' P_snd))
  have h := P_lapp (P_lapp (P_lapp (P_lapp (P_tGW hM hD) h1) h2)
    (P_lsing (P_cT (P_NN hM hD) (P_wC hM hD) (P_wC hM hD) (P_wFl hM hD) (P_wB hM hD)))) (P_tGW hM hD)
  exact h.of_eq (fun x => rfl)

theorem P_gatesW : PP (fun x => gatesW (M x).val (D x).val (eD (D x).val)) := by
  have hc := P_compW hM hD
  have h := P_lapp (P_lapp hc (P_actW hM hD)) (P_rev' hc)
  exact h.of_eq (fun x => rfl)

theorem P_code : PP (fun x => (⟨(circE (M x).val (D x).val (eD (D x).val)).code⟩ : BitWord)) := by
  have hg := P_gatesW hM hD
  have hz := P_add (P_add (P_add (P_mul (P_uc 5) hM) (P_mul (P_uc 2) (P_eD hD))) hD) (P_uc (A := A) 13)
  have h := P_wapp (P_wapp (P_wapp (P_wapp (P_wapp (P_wapp (P_cn hM) (P_cn hM)) (P_cn hz))
    (P_cn (P_add (P_eD hD) (P_uc 1)))) (P_cn (P_wC hM hD))) (P_cn (P_len hg))) (P_concat hg)
  exact h.of_eq (fun x => by rw [code_circE]; rfl)

end

end G34

set_option autoImplicit false

namespace G34
open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation
open OAI.RationalHitting.StackLanguage (BitWord Unary Coding)

theorem flat_rep (n : ℕ) :
    (List.replicate n true).flatMap (fun b => [true, b]) = List.replicate (2 * n) true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.flatMap_cons, ih, show 2 * (n + 1) = (2 * n) + 1 + 1 by ring,
      List.replicate_succ, List.replicate_succ]; rfl

theorem tup_eq (m d : ℕ) : tup [List.replicate m true, List.replicate d true] =
    List.replicate (2 * m) true ++ [false, false] ++ (List.replicate (2 * d) true ++ [false, false]) := by
  simp only [tup, List.flatMap_cons, List.flatMap_nil, List.append_nil, flat_rep, List.append_assoc]

theorem tup_lead (m d : ℕ) :
    ((tup [List.replicate m true, List.replicate d true]).takeWhile id).length = 2 * m := by
  rw [tup_eq]
  induction (2 * m) with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, List.cons_append, List.cons_append, List.takeWhile_cons]; simp [ih]

theorem tup_count (m d : ℕ) :
    (tup [List.replicate m true, List.replicate d true]).count true = 2 * m + 2 * d := by
  rw [tup_eq]; simp [List.count_replicate]

theorem tup_length' (m d : ℕ) :
    (tup [List.replicate m true, List.replicate d true]).length = 2 * (m + d) + 4 := by
  rw [tup_eq]; simp; ring

def pM (w : BitWord) : Unary := ⟨(w.val.takeWhile id).length / 2⟩
def pD (w : BitWord) : Unary := ⟨w.val.count true / 2 - (w.val.takeWhile id).length / 2⟩

theorem P_pM : PP pM := (P_div P_leadTrue (P_uc 2)).of_eq (fun _ => rfl)
theorem P_pD : PP pD := (P_sub (P_div P_countTrue (P_uc 2)) (P_div P_leadTrue (P_uc 2))).of_eq (fun _ => rfl)

def codeF (s : Str) : Str := (circE (pM ⟨s⟩).val (pD ⟨s⟩).val (eD (pD ⟨s⟩).val)).code

theorem codeF_tup (m d : ℕ) :
    codeF (tup [List.replicate m true, List.replicate d true]) = (circE m d (eD d)).code := by
  have h1 : (pM ⟨tup [List.replicate m true, List.replicate d true]⟩).val = m := by
    show _ / 2 = m; rw [tup_lead]; omega
  have h2 : (pD ⟨tup [List.replicate m true, List.replicate d true]⟩).val = d := by
    show _ / 2 - _ / 2 = d; rw [tup_lead, tup_count]; omega
  unfold codeF; rw [h1, h2]

theorem uniform_circE : UniformStoqParameters (fun m d => circE m d (eD d)) := by
  have hP : OAI.RationalHitting.StackLanguage.Poly (fun w : BitWord => (⟨codeF w.val⟩ : BitWord)) :=
    (P_code P_pM P_pD).of_eq (fun _ => rfl)
  obtain ⟨M, p, h⟩ := SignFreeOracle.OTMKit.otm_of_poly codeF hP
  refine ⟨M, p.comp (2 * Polynomial.X + 4), fun m d => ?_⟩
  have hev : (p.comp (2 * Polynomial.X + 4)).eval (m + d) =
      p.eval (tup [List.replicate m true, List.replicate d true]).length := by
    rw [tup_length', Polynomial.eval_comp]; simp
  rw [hev]
  obtain ⟨h1, h2⟩ := h (fun _ => false) (tup [List.replicate m true, List.replicate d true])
  exact ⟨h1, by rw [h2, codeF_tup]⟩

end G34

set_option autoImplicit false

namespace G34
open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation
open OAI.RationalHitting.StackLanguage (BitWord Unary Coding)

instance instInhabitedUnaryG34 : Inhabited Unary := ⟨⟨0⟩⟩

abbrev Win := Unary × List Unary × Unary
abbrev SS := Unary × Win × Win
abbrev R5 := Unary × Unary × Unary × Unary × Unary

def gU (w : List Unary) (i : ℕ) : Unary := (w.drop i).headD ⟨0⟩

def setL (w : List Unary) (i : ℕ) (v : Unary) : List Unary :=
  (List.range w.length).map (fun t => if decide (t = i) then v else gU w t)

def mvW (W : Win) (v : Unary) (mv : Unary) : Win :=
  if decide (mv.val = 0) then
    (if decide (W.2.2.val = 0) then (⟨W.1.val + 1⟩, ⟨0⟩ :: setL W.2.1 W.2.2.val v, ⟨0⟩)
     else (W.1, setL W.2.1 W.2.2.val v, ⟨W.2.2.val - 1⟩))
  else if decide (mv.val = 1) then (W.1, setL W.2.1 W.2.2.val v, W.2.2)
  else if decide (W.2.2.val + 1 = W.2.1.length) then
    (W.1, setL W.2.1 W.2.2.val v ++ [⟨0⟩], ⟨W.2.2.val + 1⟩)
  else (W.1, setL W.2.1 W.2.2.val v, ⟨W.2.2.val + 1⟩)

section M
variable (M : OTM)

def encR (r : Fin (M.k + 6) × Fin (M.g + 3) × Fin 3 × Fin (M.g + 3) × Fin 3) : R5 :=
  (⟨r.1.val⟩, ⟨r.2.1.val⟩, ⟨r.2.2.1.val⟩, ⟨r.2.2.2.1.val⟩, ⟨r.2.2.2.2.val⟩)

def r5d : R5 := (⟨0⟩, ⟨0⟩, ⟨1⟩, ⟨0⟩, ⟨1⟩)

theorem tbl_b1 (n : ℕ) (h : n < (M.k + 6) * (M.g + 3) * (M.g + 3)) :
    n / ((M.g + 3) * (M.g + 3)) < M.k + 6 := by
  rw [Nat.div_lt_iff_lt_mul (by positivity)]; rw [← Nat.mul_assoc]; exact h

def tblF (n : ℕ) : R5 :=
  if h : n < (M.k + 6) * (M.g + 3) * (M.g + 3) then
    encR M (M.δ ⟨n / ((M.g + 3) * (M.g + 3)), tbl_b1 M n h⟩ ⟨n / (M.g + 3) % (M.g + 3), Nat.mod_lt _ (by omega)⟩
      ⟨n % (M.g + 3), Nat.mod_lt _ (by omega)⟩)
  else r5d

def tbl : List R5 := (List.range ((M.k + 6) * (M.g + 3) * (M.g + 3))).map (tblF M)

def look (q a b : ℕ) : R5 := ((tbl M).drop ((q * (M.g + 3) + a) * (M.g + 3) + b)).headD r5d

def sstep (s : SS) : SS :=
  if decide (s.1.val = 1) then s
  else if decide (s.1.val = 2) then s
  else if decide (s.1.val = 3) then (⟨5⟩, s.2)
  else
    let r := look M s.1.val (gU s.2.1.2.1 s.2.1.2.2.val).val (gU s.2.2.2.1 s.2.2.2.2.val).val
    (r.1, mvW s.2.1 r.2.1 r.2.2.1, mvW s.2.2 r.2.2.2.1 r.2.2.2.2)

end M

section P
variable {A : Type} [Coding A]

theorem P_gU {W : A → List Unary} {I : A → Unary} (hW : PP W) (hI : PP I) :
    PP (fun a => gU (W a) (I a).val) :=
  (OAI.RationalHitting.StackLanguage.Poly.listGetD (⟨0⟩ : Unary)).comp (hI.pair hW)

theorem P_setL {W : A → List Unary} {I V : A → Unary} (hW : PP W) (hI : PP I) (hV : PP V) :
    PP (fun a => setL (W a) (I a).val (V a)) := by
  have h := P_tab (n := fun a => (⟨(W a).length⟩ : Unary)) (P_len hW)
    (P_cond (P_eq P_snd (P_lift hI)) (P_lift hV) (P_gU (P_lift hW) P_snd))
  exact h.of_eq (fun a => rfl)

theorem P_tr3 {B C D : Type} [Coding B] [Coding C] [Coding D] {X : A → B} {Y : A → C} {Z : A → D}
    (hx : PP X) (hy : PP Y) (hz : PP Z) : PP (fun a => (X a, Y a, Z a)) :=
  OAI.RationalHitting.StackLanguage.Poly.pair hx (OAI.RationalHitting.StackLanguage.Poly.pair hy hz)

theorem P_mvW {W : A → Win} {V Mv : A → Unary} (hW : PP W) (hV : PP V) (hMv : PP Mv) :
    PP (fun a => mvW (W a) (V a) (Mv a)) := by
  have hO : PP (fun a => (W a).1) := OAI.RationalHitting.StackLanguage.Poly.fst.comp hW
  have hL : PP (fun a => (W a).2.1) :=
    OAI.RationalHitting.StackLanguage.Poly.fst.comp (OAI.RationalHitting.StackLanguage.Poly.snd.comp hW)
  have hI : PP (fun a => (W a).2.2) :=
    OAI.RationalHitting.StackLanguage.Poly.snd.comp (OAI.RationalHitting.StackLanguage.Poly.snd.comp hW)
  have hS := P_setL hL hI hV
  have hz : PP (fun _ : A => (⟨0⟩ : Unary)) := P_uc 0
  have h := P_cond (P_eq hMv (P_uc 0))
    (P_cond (P_eq hI (P_uc 0))
      (P_tr3 (P_add hO (P_uc 1)) (OAI.RationalHitting.StackLanguage.Poly.listCons.comp
        (OAI.RationalHitting.StackLanguage.Poly.pair hz hS)) hz)
      (P_tr3 hO hS (P_sub hI (P_uc 1))))
    (P_cond (P_eq hMv (P_uc 1)) (P_tr3 hO hS hI)
      (P_cond (P_eq (P_add hI (P_uc 1)) (P_len hL))
        (P_tr3 hO (P_lapp hS (P_lsing hz)) (P_add hI (P_uc 1)))
        (P_tr3 hO hS (P_add hI (P_uc 1)))))
  exact h.of_eq (fun a => rfl)

theorem P_look (M : OTM) {Q X Y : A → Unary} (hQ : PP Q) (hX : PP X) (hY : PP Y) :
    PP (fun a => look M (Q a).val (X a).val (Y a).val) := by
  have hidx := P_add (P_mul (P_add (P_mul hQ (P_uc (M.g + 3))) hX) (P_uc (M.g + 3))) hY
  have h := (OAI.RationalHitting.StackLanguage.Poly.listGetD r5d).comp
    (hidx.pair (OAI.RationalHitting.StackLanguage.Poly.const (tbl M)))
  exact h.of_eq (fun a => rfl)

theorem P_sstep (M : OTM) : PP (sstep M) := by
  have hq : PP (fun s : SS => s.1) := OAI.RationalHitting.StackLanguage.Poly.fst
  have h2 : PP (fun s : SS => s.2) := OAI.RationalHitting.StackLanguage.Poly.snd
  have hW1 : PP (fun s : SS => s.2.1) := OAI.RationalHitting.StackLanguage.Poly.fst.comp h2
  have hW2 : PP (fun s : SS => s.2.2) := OAI.RationalHitting.StackLanguage.Poly.snd.comp h2
  have g1 : PP (fun s : SS => gU s.2.1.2.1 s.2.1.2.2.val) :=
    P_gU (OAI.RationalHitting.StackLanguage.Poly.fst.comp (OAI.RationalHitting.StackLanguage.Poly.snd.comp hW1))
      (OAI.RationalHitting.StackLanguage.Poly.snd.comp (OAI.RationalHitting.StackLanguage.Poly.snd.comp hW1))
  have g2 : PP (fun s : SS => gU s.2.2.2.1 s.2.2.2.2.val) :=
    P_gU (OAI.RationalHitting.StackLanguage.Poly.fst.comp (OAI.RationalHitting.StackLanguage.Poly.snd.comp hW2))
      (OAI.RationalHitting.StackLanguage.Poly.snd.comp (OAI.RationalHitting.StackLanguage.Poly.snd.comp hW2))
  have hl := P_look M hq g1 g2
  have p1 := OAI.RationalHitting.StackLanguage.Poly.fst.comp hl
  have p2 := OAI.RationalHitting.StackLanguage.Poly.fst.comp (OAI.RationalHitting.StackLanguage.Poly.snd.comp hl)
  have p3 := OAI.RationalHitting.StackLanguage.Poly.fst.comp (OAI.RationalHitting.StackLanguage.Poly.snd.comp
    (OAI.RationalHitting.StackLanguage.Poly.snd.comp hl))
  have p4 := OAI.RationalHitting.StackLanguage.Poly.fst.comp (OAI.RationalHitting.StackLanguage.Poly.snd.comp
    (OAI.RationalHitting.StackLanguage.Poly.snd.comp (OAI.RationalHitting.StackLanguage.Poly.snd.comp hl)))
  have p5 := OAI.RationalHitting.StackLanguage.Poly.snd.comp (OAI.RationalHitting.StackLanguage.Poly.snd.comp
    (OAI.RationalHitting.StackLanguage.Poly.snd.comp (OAI.RationalHitting.StackLanguage.Poly.snd.comp hl)))
  have hid : PP (fun s : SS => s) := OAI.RationalHitting.StackLanguage.Poly.id
  have h := P_cond (P_eq hq (P_uc 1)) hid (P_cond (P_eq hq (P_uc 2)) hid
    (P_cond (P_eq hq (P_uc 3)) (OAI.RationalHitting.StackLanguage.Poly.pair (P_uc 5) h2)
      (OAI.RationalHitting.StackLanguage.Poly.pair p1
        (OAI.RationalHitting.StackLanguage.Poly.pair (P_mvW hW1 p2 p3) (P_mvW hW2 p4 p5)))))
  exact h.of_eq (fun s => rfl)

end P

end G34

set_option autoImplicit false

namespace G34
open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation
open OAI.RationalHitting.StackLanguage (BitWord Unary Coding code pairCode listCode codeWord unaryCode)
open OAI.RationalHitting (TimeBound)

theorem cl_unary (u : Unary) : (code u).length = u.val := by
  show (unaryCode u.val).length = u.val; simp

theorem cl_list (l : List Unary) : (code l).length = (l.map (fun u => 2 * u.val + 1)).sum := by
  show (listCode code l).length = _
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [OAI.RationalHitting.StackLanguage.listCode_cons, List.length_append,
      OAI.RationalHitting.StackLanguage.codeWord_length, ih, cl_unary]; simp

theorem cl_pair {B C : Type} [Coding B] [Coding C] (p : B × C) :
    (code p).length = 2 * (code p.1).length + 1 + (code p.2).length := by
  show (pairCode code code p).length = _; simp

theorem gU_eq (w : List Unary) (t : ℕ) (ht : t < w.length) : gU w t = w[t] := by
  unfold gU
  rw [List.headD_eq_head?_getD, List.head?_drop, List.getElem?_eq_getElem ht]; rfl

theorem gU_ge (w : List Unary) (t : ℕ) (ht : w.length ≤ t) : gU w t = ⟨0⟩ := by
  unfold gU; rw [List.drop_eq_nil_of_le ht]; rfl

theorem setL_eq (w : List Unary) (i : ℕ) (v : Unary) : setL w i v = w.set i v := by
  apply List.ext_getElem
  · simp [setL]
  · intro t h1 h2
    simp only [setL, List.getElem_map, List.getElem_range, List.getElem_set]
    have ht : t < w.length := by simpa [setL] using h1
    by_cases hti : t = i
    · subst hti; simp
    · simp [hti, Ne.symm hti, gU_eq w t ht]

theorem sum_set (w : List Unary) (i : ℕ) (v : Unary) :
    ((w.set i v).map (fun u => 2 * u.val + 1)).sum ≤ (w.map (fun u => 2 * u.val + 1)).sum + 2 * v.val := by
  induction w generalizing i with
  | nil => simp
  | cons a l ih =>
    cases i with
    | zero => simp; omega
    | succ i => simp only [List.set_cons_succ, List.map_cons, List.sum_cons]; have := ih i; omega

theorem cl_win (W : Win) : (code W).length =
    2 * W.1.val + 1 + (2 * (W.2.1.map (fun u => 2 * u.val + 1)).sum + 1 + W.2.2.val) := by
  rw [cl_pair, cl_unary, cl_pair, cl_list, cl_unary]

theorem cl_SS (s : SS) : (code s).length =
    2 * s.1.val + 1 + (2 * (code s.2.1).length + 1 + (code s.2.2).length) := by
  rw [cl_pair, cl_unary, cl_pair]

theorem cl_mvW (W : Win) (v mv : Unary) :
    (code (mvW W v mv)).length ≤ (code W).length + 4 * v.val + 8 := by
  have hs := sum_set W.2.1 W.2.2.val v
  rw [cl_win, cl_win]
  unfold mvW
  split_ifs <;> simp only [setL_eq, List.map_cons, List.sum_cons, List.map_append, List.sum_append,
    List.map_nil, List.sum_nil] <;> omega

section M
variable (M : OTM)

abbrev BB : ℕ := M.k + M.g + 10

theorem tbl_bound (x : R5) (hx : x ∈ tbl M) :
    x.1.val ≤ BB M ∧ x.2.1.val ≤ BB M ∧ x.2.2.1.val ≤ BB M ∧ x.2.2.2.1.val ≤ BB M ∧ x.2.2.2.2.val ≤ BB M := by
  unfold tbl at hx
  obtain ⟨n, -, rfl⟩ := List.mem_map.1 hx
  unfold tblF; split_ifs
  · simp only [encR, BB]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · simp [r5d]

theorem look_bound (q a b : ℕ) :
    (look M q a b).1.val ≤ BB M ∧ (look M q a b).2.1.val ≤ BB M ∧ (look M q a b).2.2.1.val ≤ BB M ∧
      (look M q a b).2.2.2.1.val ≤ BB M ∧ (look M q a b).2.2.2.2.val ≤ BB M := by
  unfold look
  rw [List.headD_eq_head?_getD]
  cases h : ((tbl M).drop ((q * (M.g + 3) + a) * (M.g + 3) + b)).head? with
  | none => simp [r5d]
  | some x =>
    simp only [Option.getD_some]
    exact tbl_bound M x (List.mem_of_mem_drop (List.mem_of_mem_head? h))

theorem cl_sstep (s : SS) : (code (sstep M s)).length ≤ (code s).length + 14 * BB M + 30 := by
  have hl := look_bound M s.1.val (gU s.2.1.2.1 s.2.1.2.2.val).val (gU s.2.2.2.1 s.2.2.2.2.val).val
  unfold sstep
  split_ifs
  · omega
  · omega
  · rw [cl_SS, cl_SS s]; dsimp only; omega
  · rw [cl_SS, cl_SS s]
    dsimp only
    have h1 := cl_mvW s.2.1 (look M s.1.val (gU s.2.1.2.1 s.2.1.2.2.val).val (gU s.2.2.2.1 s.2.2.2.2.val).val).2.1
      (look M s.1.val (gU s.2.1.2.1 s.2.1.2.2.val).val (gU s.2.2.2.1 s.2.2.2.2.val).val).2.2.1
    have h2 := cl_mvW s.2.2 (look M s.1.val (gU s.2.1.2.1 s.2.1.2.2.val).val (gU s.2.2.2.1 s.2.2.2.2.val).val).2.2.2.1
      (look M s.1.val (gU s.2.1.2.1 s.2.1.2.2.val).val (gU s.2.2.2.1 s.2.2.2.2.val).val).2.2.2.2
    omega

theorem cl_iter (s : SS) (i : ℕ) : (code ((sstep M)^[i] s)).length ≤ (code s).length + i * (14 * BB M + 30) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have := cl_sstep M ((sstep M)^[i] s); rw [Nat.succ_mul]; omega

theorem P_iter : PP (fun a : Unary × SS => (sstep M)^[a.1.val] a.2) := by
  refine OAI.RationalHitting.StackLanguage.Poly.iterate (P_sstep M)
    (TimeBound.mul (TimeBound.const (14 * BB M + 30)) TimeBound.variable) ?_
  intro n a i hi
  have h := cl_iter M a i
  have hp : (pairCode OAI.RationalHitting.StackLanguage.unaryCode code (n, a)).length =
      2 * n + 1 + (code a).length := by simp
  rw [hp]
  simp only [TimeBound.eval]
  have hC : 1 ≤ 14 * BB M + 30 := by omega
  calc (code ((sstep M)^[i] a)).length ≤ (code a).length + i * (14 * BB M + 30) := h
    _ ≤ (14 * BB M + 30) * (code a).length + (14 * BB M + 30) * (2 * n + 2) := by
        have e1 : (code a).length ≤ (14 * BB M + 30) * (code a).length := Nat.le_mul_of_pos_left _ hC
        have e2 : i * (14 * BB M + 30) ≤ (14 * BB M + 30) * (2 * n + 2) := by
          rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
        omega
    _ = (14 * BB M + 30) * (2 * n + 1 + (code a).length + 1) := by ring

end M

end G34

set_option autoImplicit false

namespace G34
open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation
open OAI.RationalHitting.StackLanguage (BitWord Unary Coding)

theorem gU_setL (w : List Unary) (i t : ℕ) (v : Unary) (hi : i < w.length) :
    gU (setL w i v) t = if t = i then v else gU w t := by
  rw [setL_eq]
  by_cases ht : t < w.length
  · rw [gU_eq _ _ (by simpa using ht), gU_eq _ _ ht, List.getElem_set]
    by_cases h : t = i
    · subst h; simp
    · simp [h, Ne.symm h]
  · rw [gU_ge _ _ (by simpa using ht), gU_ge _ _ (by omega), if_neg (by omega)]

theorem gU_cons_zero (w : List Unary) : gU (⟨0⟩ :: w) 0 = ⟨0⟩ := rfl
theorem gU_cons_succ (w : List Unary) (a : Unary) (t : ℕ) : gU (a :: w) (t + 1) = gU w t := rfl

theorem gU_append_lt (w : List Unary) (t : ℕ) (ht : t < w.length) : gU (w ++ [⟨0⟩]) t = gU w t := by
  rw [gU_eq _ _ (by simp <;> omega), gU_eq _ _ ht, List.getElem_append_left]

theorem gU_append_eq (w : List Unary) : gU (w ++ [⟨0⟩]) w.length = ⟨0⟩ := by
  rw [gU_eq _ _ (by simp)]; simp

theorem setL_length (w : List Unary) (i : ℕ) (v : Unary) : (setL w i v).length = w.length := by
  simp [setL]

def TRel {g : ℕ} (tape : ℤ → Fin (g + 3)) (h lo hi : ℤ) (W : Win) : Prop :=
  lo = -(W.1.val : ℤ) ∧ hi = -(W.1.val : ℤ) + W.2.1.length - 1 ∧ h = -(W.1.val : ℤ) + W.2.2.val ∧
    W.2.2.val < W.2.1.length ∧ W.1.val < W.2.1.length ∧
    ∀ t : ℤ, (tape t).val = if 0 ≤ t + W.1.val ∧ t + W.1.val < W.2.1.length then
      (gU W.2.1 (t + W.1.val).toNat).val else 0

theorem TRel_read {g : ℕ} (tape : ℤ → Fin (g + 3)) (h lo hi : ℤ) (W : Win) (hR : TRel tape h lo hi W) :
    (tape h).val = (gU W.2.1 W.2.2.val).val := by
  obtain ⟨-, -, hh, hi, -, ht⟩ := hR
  rw [ht h, if_pos (by omega)]; congr 3; omega

theorem TRel_step {g : ℕ} (tape : ℤ → Fin (g + 3)) (h lo hi : ℤ) (W : Win) (hR : TRel tape h lo hi W)
    (a : Fin (g + 3)) (mv : Fin 3) :
    TRel (Function.update tape h a) (h + (mv.val : ℤ) - 1) (min lo (h + (mv.val : ℤ) - 1))
      (max hi (h + (mv.val : ℤ) - 1)) (mvW W ⟨a.val⟩ ⟨mv.val⟩) := by
  obtain ⟨o, w, i⟩ := W
  obtain ⟨hlo, hhi, hh, hil, hol, ht⟩ := hR
  simp only at hlo hhi hh hil hol ht
  have hup : ∀ t : ℤ, (Function.update tape h a t).val =
      if 0 ≤ t + o.val ∧ t + o.val < w.length then (gU (setL w i.val ⟨a.val⟩) (t + o.val).toNat).val
      else 0 := by
    intro t
    by_cases hth : t = h
    · subst hth; rw [Function.update_self, if_pos (by omega), gU_setL _ _ _ _ hil, if_pos (by omega)]
    · rw [Function.update_of_ne hth, ht t]
      split_ifs with h1
      · rw [gU_setL _ _ _ _ hil, if_neg (by omega)]
      · rfl
  have hmv := mv.isLt
  unfold mvW
  rcases (show mv.val = 0 ∨ mv.val = 1 ∨ mv.val = 2 by omega) with h0 | h0 | h0
  · simp only [h0, decide_true, if_true]
    by_cases hi0 : i.val = 0
    · simp only [hi0, decide_true, if_true]
      refine ⟨by simp <;> omega, by simp [setL_length] <;> omega, by simp <;> omega, by simp, by simp [setL_length] <;> omega, ?_⟩
      intro t
      rw [hup t]
      simp only [List.length_cons, setL_length]
      by_cases hc : 0 ≤ t + o.val ∧ t + o.val < w.length
      · rw [if_pos hc, if_pos (by push_cast; omega)]
        rw [show (t + ((o.val + 1 : ℕ) : ℤ)).toNat = (t + o.val).toNat + 1 by push_cast; omega, gU_cons_succ,
          hi0]
      · rw [if_neg hc]
        by_cases hc2 : t + o.val = -1
        · rw [if_pos (by push_cast; omega), show (t + ((o.val + 1 : ℕ) : ℤ)).toNat = 0 by push_cast; omega]
          rfl
        · rw [if_neg (by push_cast; omega)]
    · simp only [hi0, decide_false, Bool.false_eq_true, if_false]
      refine ⟨by simp <;> omega, by simp [setL_length] <;> omega, by simp <;> omega, by simp [setL_length] <;> omega,
        by simp [setL_length] <;> omega, ?_⟩
      intro t; rw [hup t]; simp only [setL_length]
  · simp only [h0, decide_true, if_true, show (1 : ℕ) ≠ 0 by omega, decide_false, Bool.false_eq_true, if_false]
    refine ⟨by simp <;> omega, by simp [setL_length] <;> omega, by simp <;> omega, by simp [setL_length] <;> omega,
      by simp [setL_length] <;> omega, ?_⟩
    intro t; rw [hup t]; simp only [setL_length]
  · simp only [h0, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, decide_false, Bool.false_eq_true,
      if_false, setL_length]
    by_cases hend : i.val + 1 = w.length
    · simp only [hend, decide_true, if_true]
      refine ⟨by simp <;> omega, by simp [setL_length] <;> omega, by simp <;> omega, by simp [setL_length] <;> omega,
        by simp [setL_length] <;> omega, ?_⟩
      intro t; rw [hup t]
      simp only [List.length_append, setL_length, List.length_singleton]
      by_cases hc : 0 ≤ t + o.val ∧ t + o.val < w.length
      · rw [if_pos hc, if_pos (by omega), gU_append_lt _ _ (by rw [setL_length]; omega)]
      · rw [if_neg hc]
        by_cases hc2 : t + o.val = w.length
        · rw [if_pos (by omega), show (t + o.val).toNat = (setL w i.val ⟨a.val⟩).length by
            rw [setL_length]; omega, gU_append_eq]
        · rw [if_neg (by omega)]
    · simp only [hend, decide_false, Bool.false_eq_true, if_false]
      refine ⟨by simp <;> omega, by simp [setL_length] <;> omega, by simp <;> omega, by simp [setL_length] <;> omega,
        by simp [setL_length] <;> omega, ?_⟩
      intro t; rw [hup t]; simp only [setL_length]

end G34

set_option autoImplicit false

namespace G34
open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation
open OAI.RationalHitting.StackLanguage (BitWord Unary Coding)

section M
variable (M : OTM)

theorem look_eq (q a b : ℕ) (hq : q < M.k + 6) (ha : a < M.g + 3) (hb : b < M.g + 3) :
    look M q a b = encR M (M.δ ⟨q, hq⟩ ⟨a, ha⟩ ⟨b, hb⟩) := by
  set G := M.g + 3 with hG
  have hidx : (q * G + a) * G + b < (M.k + 6) * G * G := by
    have h1 : q * G + a < (M.k + 6) * G := by nlinarith
    nlinarith
  unfold look
  rw [List.headD_eq_head?_getD, List.head?_drop]
  unfold tbl
  rw [List.getElem?_map, List.getElem?_range hidx]
  simp only [Option.map_some, Option.getD_some]
  unfold tblF
  rw [dif_pos hidx]
  have e1 : ((q * G + a) * G + b) % G = b := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right]; exact Nat.mod_eq_of_lt hb
  have e2 : ((q * G + a) * G + b) / G = q * G + a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hb, Nat.zero_add]
  have e3 : (q * G + a) % G = a := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right]; exact Nat.mod_eq_of_lt ha
  have e4 : (q * G + a) / G = q := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ha, Nat.zero_add]
  have e5 : ((q * G + a) * G + b) / (G * G) = q := by rw [← Nat.div_div_eq_div_mul, e2, e4]
  congr 1
  congr 1 <;> apply Fin.ext <;> simp only [← hG] <;> simp only [e5, e2, e3, e1]

def Rel (c : M.Cfg) (s : SS) : Prop :=
  c.state.val = s.1.val ∧ TRel c.work c.wh c.wlo c.whi s.2.1 ∧ TRel c.query c.qh c.qlo c.qhi s.2.2

theorem Rel_step (c : M.Cfg) (s : SS) (hR : Rel M c s) :
    Rel M (M.step (fun _ => false) c) (sstep M s) := by
  obtain ⟨hq, h1, h2⟩ := hR
  unfold OTM.step sstep
  by_cases c1 : c.state = 1
  · have : s.1.val = 1 := by rw [← hq, c1]; rfl
    rw [if_pos (Or.inl c1)]; simp only [this, decide_true, if_true]; exact ⟨hq, h1, h2⟩
  by_cases c2 : c.state = 2
  · have : s.1.val = 2 := by rw [← hq, c2]; rfl
    rw [if_pos (Or.inr c2)]; simp only [this, decide_true, if_true, show (2:ℕ) ≠ 1 by omega,
      decide_false, Bool.false_eq_true, if_false]; exact ⟨hq, h1, h2⟩
  have n1 : s.1.val ≠ 1 := by
    rw [← hq]; intro h; apply c1; ext; simp only [h]; exact (Nat.mod_eq_of_lt (by omega)).symm
  have n2 : s.1.val ≠ 2 := by
    rw [← hq]; intro h; apply c2; ext; simp only [h]; exact (Nat.mod_eq_of_lt (by omega)).symm
  rw [if_neg (by tauto)]
  simp only [n1, n2, decide_false, Bool.false_eq_true, if_false]
  by_cases c3 : c.state = 3
  · have : s.1.val = 3 := by rw [← hq, c3]; rfl
    rw [if_pos c3]; simp only [this, decide_true, if_true]
    exact ⟨by simp, h1, h2⟩
  have n3 : s.1.val ≠ 3 := by
    rw [← hq]; intro h; apply c3; ext; simp only [h]; exact (Nat.mod_eq_of_lt (by omega)).symm
  rw [if_neg c3]; simp only [n3, decide_false, Bool.false_eq_true, if_false]
  have ra := TRel_read _ _ _ _ _ h1
  have rb := TRel_read _ _ _ _ _ h2
  have hl : look M s.1.val (gU s.2.1.2.1 s.2.1.2.2.val).val (gU s.2.2.2.1 s.2.2.2.2.val).val =
      encR M (M.δ c.state (c.work c.wh) (c.query c.qh)) := by
    rw [← ra, ← rb, ← hq, look_eq M _ _ _ c.state.isLt (c.work c.wh).isLt (c.query c.qh).isLt]
  simp only [hl, encR]
  refine ⟨rfl, ?_, ?_⟩
  · exact TRel_step _ _ _ _ _ h1 _ _
  · exact TRel_step _ _ _ _ _ h2 _ _

def sinit (x : Str) : SS :=
  (⟨0⟩, (⟨0⟩, x.map (fun b => (⟨if b then 2 else 1⟩ : Unary)) ++ [⟨0⟩], ⟨0⟩), (⟨0⟩, [⟨0⟩], ⟨0⟩))

theorem Rel_init (x : Str) : Rel M (M.init x) (sinit x) := by
  refine ⟨rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> simp [OTM.init, sinit]
  · intro t
    by_cases h : 0 ≤ t ∧ t < x.length
    · rw [if_pos h, if_pos ⟨h.1, by omega⟩]
      have ht : t.toNat < x.length := by omega
      rw [gU_append_lt _ _ (by simpa using ht), gU_eq _ _ (by simpa using ht)]
      simp only [List.getElem_map, OTM.symOf]
      rw [List.getElem?_eq_getElem ht, Option.getD_some]
      split_ifs
      · exact Nat.mod_eq_of_lt (show (2:ℕ) < M.g + 3 by omega)
      · exact Nat.mod_eq_of_lt (show (1:ℕ) < M.g + 3 by omega)
    · rw [if_neg h]
      by_cases h2 : t = x.length
      · rw [if_pos (by omega), show t.toNat = (x.map (fun b => (⟨if b then 2 else 1⟩ : Unary))).length by
          simp; omega, gU_append_eq]; rfl
      · rw [if_neg (by omega)]; rfl
  · intro t h1 h2
    rw [show t.toNat = 0 by omega]; rfl

theorem Rel_run (x : Str) (T : ℕ) : Rel M (M.runCfg (fun _ => false) x T) ((sstep M)^[T] (sinit x)) := by
  induction T with
  | zero => exact Rel_init M x
  | succ T ih =>
    unfold OTM.runCfg at ih ⊢
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact Rel_step M _ _ ih

end M

def bitU (u : Unary) : Option Bool := if u.val = 1 then some false else if u.val = 2 then some true else none

def readOut (s : SS) : Str :=
  (((s.2.1.2.1.drop s.2.1.1.val).map bitU).takeWhile (·.isSome)).reduceOption

theorem bind_range (n : ℕ) :
    (do let a ← List.range n; pure (a : ℤ) : List ℤ) = (List.range n).map (fun a => (a : ℤ)) := by simp

theorem fm_single (l : List ℕ) :
    List.flatMap (fun a : ℕ => [(Nat.cast a : ℤ)]) l = List.map (fun a : ℕ => (Nat.cast a : ℤ)) l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.map_cons, ih]; rfl

theorem readBits_eq {g : ℕ} (tape : ℤ → Fin (g + 3)) (h lo hi : ℤ) (W : Win) (hR : TRel tape h lo hi W) :
    OTM.readBits tape hi = (((W.2.1.drop W.1.val).map bitU).takeWhile (·.isSome)).reduceOption := by
  obtain ⟨-, hhi, -, -, hol, ht⟩ := hR
  unfold OTM.readBits
  congr 2
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp at h1 ⊢
    simp only [fm_single, List.getElem_map, List.getElem_range]
    have hv := ht (i : ℤ)
    rw [if_pos (by omega)] at hv
    rw [show ((i : ℤ) + W.1.val).toNat = W.1.val + i by omega, gU_eq _ _ (by simp at h2; omega)] at hv
    unfold OTM.bitOf bitU
    rw [← hv]
    have e1 : ∀ a : Fin (g + 3), a = 1 ↔ a.val = 1 := by
      intro a; constructor
      · intro h; subst h; exact Nat.mod_eq_of_lt (show (1:ℕ) < g + 3 by omega)
      · intro h; ext; rw [h]; exact (Nat.mod_eq_of_lt (show (1:ℕ) < g + 3 by omega)).symm
    have e2 : ∀ a : Fin (g + 3), a = 2 ↔ a.val = 2 := by
      intro a; constructor
      · intro h; subst h; exact Nat.mod_eq_of_lt (show (2:ℕ) < g + 3 by omega)
      · intro h; ext; rw [h]; exact (Nat.mod_eq_of_lt (show (2:ℕ) < g + 3 by omega)).symm
    simp only [e1, e2]

theorem sim_output (M : OTM) (x : Str) (T : ℕ) :
    M.output (fun _ => false) x T = readOut ((sstep M)^[T] (sinit x)) := by
  obtain ⟨-, h1, -⟩ := Rel_run M x T
  unfold OTM.output readOut
  exact readBits_eq _ _ _ _ _ h1

end G34

set_option autoImplicit false

namespace G34
open OAI.RationalHitting OAI.RationalHitting.StackLanguage Function

def progRL : Program (Fin 2) :=
  .loop 0 (.branch 0 .skip
    (.seq (.drop 0) (.seq (.push 1 true) (.seq (.push 1 false) (.push 1 false))))
    (.seq (.drop 0) (.seq (.push 1 true) (.seq (.push 1 true) (.push 1 false)))))

theorem eval_progRL (s : Store (Fin 2)) :
    ∃ t ≤ 9 * (s 0).length + 1, Eval progRL s
      (update (update s 0 []) 1 (listCode boolCode (s 0).reverse ++ s 1)) t := by
  unfold progRL
  generalize he : s 0 = w
  induction w generalizing s with
  | nil =>
    refine ⟨1, by simp, ?_⟩
    have hh : update (update s 0 []) 1 (listCode boolCode ([] : List Bool).reverse ++ s 1) = s := by
      funext k; fin_cases k <;> simp_all
    rw [hh]; exact Eval.whileNil he
  | cons x w ih =>
    let u := update s 0 w
    let v1 := update u 1 (true :: s 1)
    let v2 := update v1 1 (x :: true :: s 1)
    let v3 := update v2 1 (false :: x :: true :: s 1)
    have ep : Eval (.seq (.drop 0) (.seq (.push 1 true) (.seq (.push 1 x) (.push 1 false)))) s v3
        (1 + 1 + (1 + 1 + (1 + 1 + 1))) :=
      Eval.seq (by simpa [u, he] using Eval.drop (0 : Fin 2) s)
        (Eval.seq (by simpa [v1, u] using Eval.push (1 : Fin 2) true u)
          (Eval.seq (by simpa [v2, v1, u] using Eval.push (1 : Fin 2) x v1)
            (by simpa [v3, v2, v1, u] using Eval.push (1 : Fin 2) false v2)))
    obtain ⟨t, ht, e3⟩ := ih v3 (by simp [v3, v2, v1, u])
    cases x with
    | false =>
      have e1 := Eval.branchFalse (p := Program.skip)
        (r := Program.seq (.drop 0) (.seq (.push 1 true) (.seq (.push 1 true) (.push 1 false)))) (ls := w) he ep
      have hh := Eval.whileCons (by simp [he]) e1 e3
      refine ⟨1 + (1 + (1 + 1 + (1 + 1 + (1 + 1 + 1)))) + t, by simp; omega, ?_⟩
      convert hh using 1
      funext k; fin_cases k <;> simp [v3, v2, v1, u, listCode_append, codeWord, boolCode]
    | true =>
      have e1 := Eval.branchTrue (p := Program.skip)
        (q := Program.seq (.drop 0) (.seq (.push 1 true) (.seq (.push 1 false) (.push 1 false)))) (ls := w) he ep
      have hh := Eval.whileCons (by simp [he]) e1 e3
      refine ⟨1 + (1 + (1 + 1 + (1 + 1 + (1 + 1 + 1)))) + t, by simp; omega, ?_⟩
      convert hh using 1
      funext k; fin_cases k <;> simp [v3, v2, v1, u, listCode_append, codeWord, boolCode]

end G34

set_option autoImplicit false

namespace G34
open OAI.RationalHitting OAI.RationalHitting.StackLanguage Function

theorem listCode_bool_len (l : List Bool) : (listCode boolCode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [listCode_cons, List.length_append, codeWord_length, ih]; simp [boolCode]; ring

def rlP : Procedure _root_.id (listCode boolCode) (fun w : List Bool => w.reverse) where
  Registers := Fin 2
  finite := inferInstance
  decEq := inferInstance
  input := 0
  output := 1
  program := progRL
  bound := 9 * TimeBound.variable + 1
  correct a := by
    obtain ⟨t, ht, h⟩ := eval_progRL (single 0 a)
    refine ⟨t, by simp at ht ⊢; omega, ?_⟩
    convert h using 1
    · rfl
    · funext k; fin_cases k <;> simp [single, Function.update_apply]
  size a := by rw [listCode_bool_len]; simp; omega

theorem P_wrev : PP (fun w : BitWord => w.val.reverse) :=
  (show Feasible _root_.id (listCode boolCode) (fun w : List Bool => w.reverse) from ⟨rlP⟩).recode
    _ _ _ BitWord.val (by intro a; rfl) (by intro a; rfl)

theorem P_wordRev : PP (fun w : BitWord => (⟨w.val.reverse⟩ : BitWord)) :=
  Feasible.reverseWord.recode _ _ _ BitWord.val (by intro a; rfl) (by intro a; rfl)

theorem P_natBits : PP (fun n : ℕ => (⟨n.bits⟩ : BitWord)) :=
  (Feasible.id Nat.bits).recode _ _ _ _root_.id (by intro a; rfl) (by intro a; rfl)

def lenL (l : List Bool) : ℕ := l.length - 1
def hdB (l : List Bool) : Bool := (l.drop (lenL l)).headD false
def numZ (l : List Bool) : ℤ :=
  ((List.range (lenL l)).map (fun i => if (l.drop i).headD false then (2 : ℤ) ^ i else 0)).sum

def postNum (Lc Uc : ℤ) (E : ℕ) (l : List Bool) : ℤ :=
  if decide ((if decide (2 * (if hdB l then -numZ l else numZ l) - Uc * 2 ^ (lenL l - lenL l / 2 + E) < 0)
      then 2 * (if hdB l then -numZ l else numZ l) else Uc * 2 ^ (lenL l - lenL l / 2 + E)) -
      Lc * 2 ^ (lenL l - lenL l / 2 + E) < 0) then
    12 * 2 ^ (lenL l - lenL l / 2 + E) + Lc * 2 ^ (lenL l - lenL l / 2 + E)
  else 12 * 2 ^ (lenL l - lenL l / 2 + E) +
    (if decide (2 * (if hdB l then -numZ l else numZ l) - Uc * 2 ^ (lenL l - lenL l / 2 + E) < 0)
      then 2 * (if hdB l then -numZ l else numZ l) else Uc * 2 ^ (lenL l - lenL l / 2 + E))

def postW (Lc Uc : ℤ) (E : ℕ) (s : List Bool) : List Bool :=
  false :: ((postNum Lc Uc E s.reverse).natAbs.bits ++
    List.replicate (2 * (lenL s.reverse - lenL s.reverse / 2 + E + 4) - (postNum Lc Uc E s.reverse).natAbs.size)
      false).reverse

theorem fm_false (n : ℕ) : (List.range n).flatMap (fun _ => [false]) = List.replicate n false := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.flatMap_append, ih, List.replicate_succ']; rfl

section P
variable {A : Type} [Coding A]

theorem P_lenL {l : A → List Bool} (hl : PP l) : PP (fun a => (⟨lenL (l a)⟩ : Unary)) :=
  (P_sub (P_len hl) (P_uc 1)).of_eq (fun _ => rfl)

theorem P_hdB {l : A → List Bool} (hl : PP l) : PP (fun a => hdB (l a)) :=
  ((StackLanguage.Poly.listGetD false).comp ((P_lenL hl).pair hl)).of_eq (fun _ => rfl)

theorem P_pow2 {n : A → Unary} (hn : PP n) : PP (fun a => (2 : ℤ) ^ (n a).val) :=
  StackLanguage.Poly.intPow.comp ((StackLanguage.Poly.const (2 : ℤ)).pair hn)

theorem P_numZ {l : A → List Bool} (hl : PP l) : PP (fun a => numZ (l a)) := by
  have hl' : PP (fun y : A × Unary => l y.1) := hl.comp P_fst
  have hb : PP (fun y : A × Unary => ((l y.1).drop y.2.val).headD false) :=
    (StackLanguage.Poly.listGetD false).comp (P_snd.pair hl')
  have h := StackLanguage.Poly.listSum.comp (P_tab (n := fun a => (⟨lenL (l a)⟩ : Unary)) (P_lenL hl)
    (P_cond hb (P_pow2 P_snd) (StackLanguage.Poly.const (0 : ℤ))))
  exact h.of_eq (fun _ => rfl)

theorem P_isub {f g : A → ℤ} (hf : PP f) (hg : PP g) : PP (fun a => f a - g a) :=
  (StackLanguage.Poly.intAdd.comp (hf.pair (StackLanguage.Poly.intNeg.comp hg))).of_eq (fun a => by simp [sub_eq_add_neg])

theorem P_imul {f g : A → ℤ} (hf : PP f) (hg : PP g) : PP (fun a => f a * g a) :=
  StackLanguage.Poly.intMul.comp (hf.pair hg)

theorem P_iadd {f g : A → ℤ} (hf : PP f) (hg : PP g) : PP (fun a => f a + g a) :=
  StackLanguage.Poly.intAdd.comp (hf.pair hg)

theorem P_ineg {f : A → ℤ} (hf : PP f) : PP (fun a => decide (f a < 0)) := StackLanguage.Poly.intSign.comp hf

theorem P_postNum (Lc Uc : ℤ) {E : A → Unary} {l : A → List Bool} (hE : PP E) (hl : PP l) :
    PP (fun a => postNum Lc Uc (E a).val (l a)) := by
  have hL := P_lenL hl
  have hP := P_pow2 (P_add (P_sub hL (P_div hL (P_uc 2))) hE)
  have hsv := P_cond (P_hdB hl) (StackLanguage.Poly.intNeg.comp (P_numZ hl)) (P_numZ hl)
  have h2sv := P_imul (StackLanguage.Poly.const (2 : ℤ)) hsv
  have hU := P_imul (StackLanguage.Poly.const Uc) hP
  have hLc := P_imul (StackLanguage.Poly.const Lc) hP
  have hm1 := P_cond (P_ineg (P_isub h2sv hU)) h2sv hU
  have h10 := P_imul (StackLanguage.Poly.const (12 : ℤ)) hP
  have h := P_cond (P_ineg (P_isub hm1 hLc)) (P_iadd h10 hLc) (P_iadd h10 hm1)
  exact h.of_eq (fun _ => rfl)

theorem P_postW (Lc Uc : ℤ) : PP (fun a : Unary × BitWord => (⟨postW Lc Uc a.1.val a.2.val⟩ : BitWord)) := by
  have hl : PP (fun a : Unary × BitWord => a.2.val.reverse) := P_wrev.comp P_snd
  have hn := StackLanguage.Poly.intAbs.comp (P_postNum Lc Uc P_fst hl)
  have hL := P_lenL hl
  have hcnt := P_sub (P_mul (P_uc 2) (P_add (P_add (P_sub hL (P_div hL (P_uc 2))) P_fst) (P_uc 4)))
    (StackLanguage.Poly.natSize.comp hn)
  have hrep := P_wrange (n := fun a : Unary × BitWord => (⟨2 * (lenL a.2.val.reverse - lenL a.2.val.reverse / 2 +
      a.1.val + 4) - (postNum Lc Uc a.1.val a.2.val.reverse).natAbs.size⟩ : Unary)) hcnt
    (StackLanguage.Poly.const (⟨[false]⟩ : BitWord))
  have h := P_wapp (StackLanguage.Poly.const (⟨[false]⟩ : BitWord)) (P_wordRev.comp (P_wapp (P_natBits.comp hn) hrep))
  refine h.of_eq (fun a => ?_)
  simp only [postW]
  congr 1
  simp [fm_false]

end P

end G34

set_option autoImplicit false

namespace G34
open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation

theorem sum_testBit (T N : ℕ) (h : N < 2 ^ T) :
    ∑ j ∈ Finset.range T, (if N.testBit j then (2:ℝ) ^ j else 0) = N := by
  induction T generalizing N with
  | zero => simp at h; subst h; simp
  | succ T ih =>
    rw [Finset.sum_range_succ']
    have h2 : N / 2 < 2 ^ T := by rw [pow_succ] at h; omega
    have e1 : ∑ j ∈ Finset.range T, (if N.testBit (j + 1) then (2:ℝ) ^ (j + 1) else 0) =
        2 * ∑ j ∈ Finset.range T, (if (N / 2).testBit j then (2:ℝ) ^ j else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Nat.testBit_div_two]
      split_ifs <;> ring
    rw [e1, ih (N / 2) h2, Nat.testBit_zero]
    have hN : (N : ℝ) = 2 * ((N / 2 : ℕ) : ℝ) + ((N % 2 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod N 2).symm
    rw [hN]
    rcases Nat.mod_two_eq_zero_or_one N with h0 | h0 <;> simp [h0]

def bitsMSB (T N : ℕ) : List Bool := (List.range T).map (fun i => N.testBit (T - 1 - i))

theorem dyadic_bits (E N : ℕ) (h : N < 2 ^ (2 * E)) :
    dyadic (false :: bitsMSB (2 * E) N) = (N : ℝ) / 2 ^ E := by
  unfold dyadic
  rw [List.headD_cons, List.tail_cons]
  simp only [Bool.false_eq_true, if_false, one_mul]
  have hl : (bitsMSB (2 * E) N).length = 2 * E := by simp [bitsMSB]
  rw [hl]
  have hE : ((2 * E : ℕ) : ℤ) / 2 = E := by push_cast; omega
  rw [hE]
  have hterm : ∀ i ∈ Finset.range (2 * E),
      (if (bitsMSB (2 * E) N).getD i false then (2:ℝ) ^ ((E : ℤ) - i - 1) else 0) =
      (fun j : ℕ => if N.testBit j then (2:ℝ) ^ ((j : ℤ) - E) else 0) (2 * E - 1 - i) := by
    intro i hi
    simp only [Finset.mem_range] at hi
    have hg : (bitsMSB (2 * E) N).getD i false = N.testBit (2 * E - 1 - i) := by
      simp [bitsMSB, List.getD_eq_getElem?_getD, hi]
    rw [hg]
    have : ((2 * E - 1 - i : ℕ) : ℤ) - E = (E : ℤ) - i - 1 := by omega
    simp only [this]
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_reflect
    (fun j : ℕ => if N.testBit j then (2:ℝ) ^ ((j : ℤ) - E) else 0) (2 * E)]
  have hsplit : ∀ j ∈ Finset.range (2 * E),
      (if N.testBit j then (2:ℝ) ^ ((j : ℤ) - E) else 0) =
      (if N.testBit j then (2:ℝ) ^ j else 0) / 2 ^ E := by
    intro j _
    split_ifs
    · rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
    · simp
  rw [Finset.sum_congr rfl hsplit, ← Finset.sum_div, sum_testBit _ _ h]

def clampR (x lo hi : ℝ) : ℝ := max lo (min x hi)

theorem drop_headD_rev (bits : List Bool) (h0 : Bool) (i : ℕ) (hi : i < bits.length) :
    ((bits.reverse ++ [h0]).drop i).headD false = bits.getD (bits.length - 1 - i) false := by
  rw [List.headD_eq_head?_getD, List.head?_drop, List.getElem?_append_left (by simp; omega),
    List.getElem?_reverse hi]
  rw [List.getD_eq_getElem?_getD]

theorem lenL_rev (bits : List Bool) (h0 : Bool) : lenL (bits.reverse ++ [h0]) = bits.length := by
  simp [lenL]

theorem hdB_rev (bits : List Bool) (h0 : Bool) : hdB (bits.reverse ++ [h0]) = h0 := by
  unfold hdB; rw [lenL_rev, List.headD_eq_head?_getD, List.head?_drop,
    List.getElem?_append_right (by simp)]; simp

theorem lsum_range (n : ℕ) (f : ℕ → ℤ) : ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem dyadic_eq (s : Str) :
    dyadic s = ((if hdB s.reverse then -numZ s.reverse else numZ s.reverse : ℤ) : ℝ) /
      2 ^ (lenL s.reverse - lenL s.reverse / 2) := by
  rcases s with _ | ⟨h0, bits⟩
  · simp [dyadic, numZ, lenL, hdB]
  · rw [List.reverse_cons, hdB_rev, lenL_rev]
    unfold dyadic
    rw [List.headD_cons, List.tail_cons]
    set L := bits.length with hL
    have hnum : (numZ (bits.reverse ++ [h0]) : ℝ) =
        ∑ j ∈ Finset.range L, (if bits.getD (L - 1 - j) false then (2 : ℝ) ^ j else 0) := by
      unfold numZ; rw [lenL_rev, ← hL, lsum_range]
      push_cast
      apply Finset.sum_congr rfl; intro j hj; simp only [Finset.mem_range] at hj
      rw [drop_headD_rev bits h0 j hj]
      try (split_ifs <;> simp)
    have hterm : ∀ i ∈ Finset.range L,
        (if bits.getD i false then (2 : ℝ) ^ (((L : ℤ) / 2) - i - 1) else 0) =
        (fun j : ℕ => if bits.getD (L - 1 - j) false then (2 : ℝ) ^ j / 2 ^ (L - L / 2) else 0)
          (L - 1 - i) := by
      intro i hi; simp only [Finset.mem_range] at hi
      simp only [show L - 1 - (L - 1 - i) = i by omega]
      split_ifs
      · rw [div_eq_mul_inv, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ (by norm_num)]
        congr 1
        have : ((L - 1 - i : ℕ) : ℤ) = (L : ℤ) - 1 - i := by omega
        have h2 : ((L - L / 2 : ℕ) : ℤ) = (L : ℤ) - (L : ℤ) / 2 := by omega
        rw [this, h2]; ring
      · rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_range_reflect
      (fun j : ℕ => if bits.getD (L - 1 - j) false then (2 : ℝ) ^ j / 2 ^ (L - L / 2) else 0) L]
    have hdiv : ∑ j ∈ Finset.range L, (if bits.getD (L - 1 - j) false then (2 : ℝ) ^ j / 2 ^ (L - L / 2) else 0) =
        (∑ j ∈ Finset.range L, (if bits.getD (L - 1 - j) false then (2 : ℝ) ^ j else 0)) / 2 ^ (L - L / 2) := by
      rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro j _; split_ifs <;> simp
    rw [hdiv, ← hnum]
    cases h0 <;> simp <;> ring

end G34

set_option autoImplicit false

namespace G34
open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation

theorem bits_pad_rev (n T : ℕ) (h : n < 2 ^ T) :
    (n.bits ++ List.replicate (T - n.size) false).reverse = bitsMSB T n := by
  have hs : n.size ≤ T := Nat.size_le.2 h
  apply List.ext_getElem
  · simp [bitsMSB, Nat.size_eq_bits_len]; omega
  · intro i h1 h2
    have hT : i < T := by simpa [bitsMSB] using h2
    simp only [bitsMSB, List.getElem_map, List.getElem_range, List.getElem_reverse]
    rw [Nat.testBit_eq_inth]
    have hlen : (n.bits ++ List.replicate (T - n.size) false).length = T := by
      simp [Nat.size_eq_bits_len]; omega
    have e : (n.bits ++ List.replicate (T - n.size) false).length - 1 - i = T - 1 - i := by rw [hlen]
    simp only [e]
    by_cases hj : T - 1 - i < n.bits.length
    · rw [List.getElem_append_left hj, List.getI_eq_getElem _ hj]
    · rw [List.getElem_append_right (by omega), List.getElem_replicate, List.getI_eq_default _ (by omega)]
      rfl

theorem postW_val (Lc Uc : ℤ) (E : ℕ) (s : Str) (h0 : 0 ≤ postNum Lc Uc E s.reverse)
    (h1 : (postNum Lc Uc E s.reverse).natAbs <
      2 ^ (2 * (lenL s.reverse - lenL s.reverse / 2 + E + 4))) :
    dyadic (postW Lc Uc E s) = (postNum Lc Uc E s.reverse : ℝ) /
      2 ^ (lenL s.reverse - lenL s.reverse / 2 + E + 4) := by
  unfold postW
  rw [bits_pad_rev _ _ h1, dyadic_bits _ _ h1]
  congr 1
  rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg (by exact_mod_cast h0)]

theorem postNum_eq (Lc Uc : ℤ) (E : ℕ) (l : List Bool) :
    postNum Lc Uc E l = 12 * 2 ^ (lenL l - lenL l / 2 + E) + max (Lc * 2 ^ (lenL l - lenL l / 2 + E))
      (min (2 * (if hdB l then -numZ l else numZ l)) (Uc * 2 ^ (lenL l - lenL l / 2 + E))) := by
  unfold postNum
  generalize (if hdB l then -numZ l else numZ l) = sv
  generalize (2 : ℤ) ^ (lenL l - lenL l / 2 + E) = P2
  split_ifs with ha hb hb <;> simp only [decide_eq_true_eq] at * <;>
    simp only [max_def, min_def] <;> split_ifs <;> omega

theorem postNum_bounds (Lc Uc : ℤ) (hL : -2 ≤ Lc) (hLU : Lc ≤ Uc) (hU : Uc ≤ 3) (E : ℕ) (l : List Bool) :
    0 < postNum Lc Uc E l ∧ postNum Lc Uc E l < 2 ^ (lenL l - lenL l / 2 + E + 4) := by
  rw [postNum_eq]
  have hp : (0 : ℤ) < 2 ^ (lenL l - lenL l / 2 + E) := by positivity
  have e : (2 : ℤ) ^ (lenL l - lenL l / 2 + E + 4) = 16 * 2 ^ (lenL l - lenL l / 2 + E) := by ring
  rw [e]
  generalize (2 : ℤ) ^ (lenL l - lenL l / 2 + E) = P2 at hp ⊢
  constructor
  · have := le_max_left (Lc * P2) (min (2 * (if hdB l then -numZ l else numZ l)) (Uc * P2))
    nlinarith
  · have : max (Lc * P2) (min (2 * (if hdB l then -numZ l else numZ l)) (Uc * P2)) ≤ Uc * P2 :=
      max_le (by nlinarith) (min_le_right _ _)
    nlinarith

theorem postW_dyadic (Lc Uc : ℤ) (hL : -2 ≤ Lc) (hLU : Lc ≤ Uc) (hU : Uc ≤ 3) (E : ℕ) (s : Str) :
    dyadic (postW Lc Uc E s) = 3 / 4 + clampR (dyadic s / 2 ^ E) (Lc / 2) (Uc / 2) / 8 := by
  obtain ⟨b0, b1⟩ := postNum_bounds Lc Uc hL hLU hU E s.reverse
  have h1 : (postNum Lc Uc E s.reverse).natAbs <
      2 ^ (2 * (lenL s.reverse - lenL s.reverse / 2 + E + 4)) := by
    have : (postNum Lc Uc E s.reverse).natAbs < 2 ^ (lenL s.reverse - lenL s.reverse / 2 + E + 4) := by
      zify; rw [abs_of_pos b0]; exact_mod_cast b1
    exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [postW_val Lc Uc E s b0.le h1, dyadic_eq, postNum_eq]
  set F := lenL s.reverse - lenL s.reverse / 2
  set sv : ℤ := if hdB s.reverse then -numZ s.reverse else numZ s.reverse
  unfold clampR
  have hP : (0 : ℝ) < 2 ^ (F + E) := by positivity
  have e1 : (Lc : ℝ) / 2 = (Lc * 2 ^ (F + E)) / (2 * 2 ^ (F + E)) := by field_simp
  have e2 : (sv : ℝ) / 2 ^ F / 2 ^ E = (2 * sv) / (2 * 2 ^ (F + E)) := by
    rw [pow_add]; field_simp
  have e3 : (Uc : ℝ) / 2 = (Uc * 2 ^ (F + E)) / (2 * 2 ^ (F + E)) := by field_simp
  rw [e1, e2, e3, min_div_div_right (by positivity), max_div_div_right (by positivity)]
  push_cast
  rw [show F + E + 4 = (F + E) + 4 by ring, pow_add]
  field_simp
  ring

end G34

set_option autoImplicit false

namespace G34
open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation
open OAI.RationalHitting.StackLanguage (BitWord Unary Coding)

def isBitU (u : Unary) : Bool := decide (u.val = 1) || decide (u.val = 2)

theorem fm_succ {B : Type} (n : ℕ) (f : ℕ → List B) :
    (List.range (n + 1)).flatMap f = f 0 ++ (List.range n).flatMap (fun t => f (t + 1)) := by
  rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]

theorem readList_eq (L : List Unary) :
    ((L.map bitU).takeWhile (·.isSome)).reduceOption =
      (List.range (((List.range L.length).flatMap (fun t => [isBitU (gU L t)])).takeWhile id).length).flatMap
        (fun t => [decide ((gU L t).val = 2)]) := by
  induction L with
  | nil => rfl
  | cons u L ih =>
    rw [List.length_cons, fm_succ]
    simp only [gU_cons_succ]
    by_cases h1 : u.val = 1
    · have hb : isBitU (gU (u :: L) 0) = true := by simp [isBitU, gU, h1]
      rw [List.singleton_append, hb, List.takeWhile_cons_of_pos (by rfl), List.length_cons, fm_succ]
      simp only [gU_cons_succ, List.map_cons]
      have : bitU u = some false := by simp [bitU, h1]
      rw [this, List.takeWhile_cons_of_pos (by rfl), List.reduceOption_cons_of_some, ih]
      simp [gU, h1]
    · by_cases h2 : u.val = 2
      · have hb : isBitU (gU (u :: L) 0) = true := by simp [isBitU, gU, h2]
        rw [List.singleton_append, hb, List.takeWhile_cons_of_pos (by rfl), List.length_cons, fm_succ]
        simp only [gU_cons_succ, List.map_cons]
        have : bitU u = some true := by simp [bitU, h1, h2]
        rw [this, List.takeWhile_cons_of_pos (by rfl), List.reduceOption_cons_of_some, ih]
        simp [gU, h2]
      · have hb : isBitU (gU (u :: L) 0) = false := by simp [isBitU, gU, h1, h2]
        rw [List.singleton_append, hb, List.takeWhile_cons_of_neg (by simp)]
        have : bitU u = none := by simp [bitU, h1, h2]
        simp only [List.map_cons, this, List.takeWhile_cons_of_neg (show ¬ (none : Option Bool).isSome = true by simp)]
        rfl

section P
variable {A : Type} [Coding A]

theorem P_singleB {b : A → Bool} (hb : PP b) : PP (fun a => (⟨[b a]⟩ : BitWord)) := by
  have h := P_cond hb (OAI.RationalHitting.StackLanguage.Poly.const (⟨[true]⟩ : BitWord))
    (OAI.RationalHitting.StackLanguage.Poly.const (⟨[false]⟩ : BitWord))
  exact h.of_eq (fun a => by cases b a <;> rfl)

theorem P_or {f g : A → Bool} (hf : PP f) (hg : PP g) : PP (fun a => f a || g a) :=
  (P_not (P_and (P_not hf) (P_not hg))).of_eq (fun a => by cases f a <;> cases g a <;> rfl)

end P

theorem P_readOut : PP (fun s : SS => (⟨readOut s⟩ : BitWord)) := by
  have hL : PP (fun s : SS => s.2.1.2.1.drop s.2.1.1.val) :=
    OAI.RationalHitting.StackLanguage.Poly.listDrop.comp
      ((OAI.RationalHitting.StackLanguage.Poly.fst.comp (OAI.RationalHitting.StackLanguage.Poly.fst.comp
        OAI.RationalHitting.StackLanguage.Poly.snd)).pair
       (OAI.RationalHitting.StackLanguage.Poly.fst.comp (OAI.RationalHitting.StackLanguage.Poly.snd.comp
        (OAI.RationalHitting.StackLanguage.Poly.fst.comp OAI.RationalHitting.StackLanguage.Poly.snd))))
  have hL' : PP (fun y : SS × Unary => y.1.2.1.2.1.drop y.1.2.1.1.val) := hL.comp P_fst
  have hg : PP (fun y : SS × Unary => gU (y.1.2.1.2.1.drop y.1.2.1.1.val) y.2.val) := P_gU hL' P_snd
  have hfl := P_wrange (n := fun s : SS => (⟨(s.2.1.2.1.drop s.2.1.1.val).length⟩ : Unary)) (P_len hL)
    (P_singleB (P_or (P_eq hg (P_uc 1)) (P_eq hg (P_uc 2))))
  have hℓ := P_leadTrue.comp hfl
  have h := P_wrange hℓ (P_singleB (P_eq hg (P_uc 2)))
  refine h.of_eq (fun s => ?_)
  unfold readOut
  rw [readList_eq]
  rfl

def wU (w : List Bool) : List Unary :=
  (List.range w.length).map (fun i => (⟨if (w.reverse.drop (w.length - 1 - i)).headD false then 2 else 1⟩ : Unary))

theorem wU_eq (w : List Bool) : wU w = w.map (fun b => (⟨if b then 2 else 1⟩ : Unary)) := by
  apply List.ext_getElem
  · simp [wU]
  · intro i h1 h2
    have hi : i < w.length := by simpa [wU] using h1
    simp only [wU, List.getElem_map, List.getElem_range]
    rw [List.headD_eq_head?_getD, List.head?_drop, List.getElem?_reverse (by omega)]
    rw [show w.length - 1 - (w.length - 1 - i) = i by omega, List.getElem?_eq_getElem hi]
    rfl

theorem P_sinitW : PP (fun w : BitWord => sinit w.val) := by
  have hl := P_wrev
  have hl' : PP (fun y : BitWord × Unary => y.1.val.reverse) := hl.comp P_fst
  have hn : PP (fun w : BitWord => (⟨w.val.length⟩ : Unary)) := by
    have := P_len hl; exact this.of_eq (fun w => by simp)
  have hb : PP (fun y : BitWord × Unary => (y.1.val.reverse.drop (y.1.val.length - 1 - y.2.val)).headD false) :=
    (OAI.RationalHitting.StackLanguage.Poly.listGetD false).comp
      ((P_sub (P_sub (hn.comp P_fst) (P_uc 1)) P_snd).pair hl')
  have hw := P_tab hn (P_cond hb (P_uc 2) (P_uc 1))
  have hz : PP (fun _ : BitWord => (⟨0⟩ : Unary)) := P_uc 0
  have h := OAI.RationalHitting.StackLanguage.Poly.pair hz
    (OAI.RationalHitting.StackLanguage.Poly.pair (P_tr3 hz (P_lapp hw (P_lsing hz)) hz)
      (P_tr3 hz (P_lsing hz) hz))
  refine h.of_eq (fun w => ?_)
  unfold sinit
  rw [← wU_eq]
  simp only [wU]
  congr 4
  congr 1
  apply List.map_congr_left; intro i _; split_ifs <;> rfl

theorem P_peval (p : Polynomial ℕ) : PP (fun n : Unary => (⟨p.eval n.val⟩ : Unary)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => exact (P_add hp hq).of_eq (fun n => by simp)
  | monomial k c =>
    exact (P_mul (P_uc c) (OAI.RationalHitting.StackLanguage.Poly.unaryPow k)).of_eq (fun n => by simp)

end G34

set_option autoImplicit false

namespace G34
open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation
open OAI.RationalHitting.StackLanguage (BitWord Unary Coding)

theorem clampR_lip (x y lo hi : ℝ) : |clampR x lo hi - clampR y lo hi| ≤ |x - y| := by
  unfold clampR
  have key : ∀ u v : ℝ, max lo (min u hi) - max lo (min v hi) ≤ |u - v| := by
    intro u v
    rcases le_total u v with h | h
    · have : max lo (min u hi) ≤ max lo (min v hi) := max_le_max le_rfl (min_le_min_right _ h)
      linarith [abs_nonneg (u - v)]
    · have : max lo (min u hi) ≤ max lo (min v hi) + (u - v) := by
        apply max_le
        · linarith [le_max_left lo (min v hi)]
        · have : min u hi ≤ min v hi + (u - v) := by
            rcases le_total u hi with h3 | h3 <;> rcases le_total v hi with h4 | h4 <;>
              simp only [min_eq_left, min_eq_right, h3, h4] <;> linarith
          linarith [le_max_right lo (min v hi)]
      linarith [le_abs_self (u - v)]
  rw [abs_le]; constructor
  · have := key y x; rw [abs_sub_comm] at this; linarith
  · exact key x y

theorem pMD_tup (n k : ℕ) : (pM ⟨tup [List.replicate n true, List.replicate k true]⟩).val = n ∧
    (pD ⟨tup [List.replicate n true, List.replicate k true]⟩).val = k := by
  constructor
  · show _ / 2 = n; rw [tup_lead]; omega
  · show _ / 2 - _ / 2 = k; rw [tup_lead, tup_count]; omega

theorem effThr_post (a : ℕ → ℝ) (ha : EfficientThreshold a) (Ef : ℕ → ℕ)
    (hEf : PP (fun n : Unary => (⟨Ef n.val⟩ : Unary))) (Lc Uc : ℤ) (hL : -2 ≤ Lc) (hLU : Lc ≤ Uc)
    (hU : Uc ≤ 3) :
    EfficientThreshold (fun n => 3 / 4 + clampR (a n / 2 ^ (Ef n)) (Lc / 2) (Uc / 2) / 8) := by
  obtain ⟨M, p, hM⟩ := ha
  let Fx : BitWord → BitWord := fun w => ⟨postW Lc Uc (Ef (pM w).val)
      (readOut ((sstep M)^[p.eval ((pM w).val + (pD w).val)] (sinit w.val)))⟩
  have hF : PP Fx := by
    have hT := (P_peval p).comp (P_add P_pM P_pD)
    have hit := (P_iter M).comp (hT.pair P_sinitW)
    have hr := P_readOut.comp hit
    exact ((P_postW Lc Uc).comp ((hEf.comp P_pM).pair hr)).of_eq (fun w => rfl)
  obtain ⟨M', p', h'⟩ := SignFreeOracle.OTMKit.otm_of_poly (fun x => (Fx ⟨x⟩).val) (hF.of_eq (fun w => rfl))
  refine ⟨M', p'.comp (2 * Polynomial.X + 4), fun n k => ?_⟩
  have hev : (p'.comp (2 * Polynomial.X + 4)).eval (n + k) =
      p'.eval (tup [List.replicate n true, List.replicate k true]).length := by
    rw [tup_length', Polynomial.eval_comp]; simp
  rw [hev]
  obtain ⟨h1, h2⟩ := h' (fun _ => false) (tup [List.replicate n true, List.replicate k true])
  refine ⟨h1, ?_⟩
  rw [h2]
  obtain ⟨hpm, hpd⟩ := pMD_tup n k
  have hFx : (Fx ⟨tup [List.replicate n true, List.replicate k true]⟩).val =
      postW Lc Uc (Ef n) (M.output (fun _ => false) (tup [List.replicate n true, List.replicate k true])
        (p.eval (n + k))) := by
    show postW Lc Uc (Ef (pM _).val) (readOut ((sstep M)^[p.eval ((pM _).val + (pD _).val)] _)) = _
    rw [hpm, hpd, sim_output]
  rw [hFx, postW_dyadic Lc Uc hL hLU hU]
  obtain ⟨-, hb⟩ := hM n k
  set x := dyadic (M.output (fun _ => false) (tup [List.replicate n true, List.replicate k true]) (p.eval (n + k)))
  have hE : (1 : ℝ) ≤ 2 ^ (Ef n) := one_le_pow₀ (by norm_num)
  have hc := clampR_lip (x / 2 ^ (Ef n)) (a n / 2 ^ (Ef n)) (Lc / 2) (Uc / 2)
  have e1 : x / 2 ^ (Ef n) - a n / 2 ^ (Ef n) = (x - a n) / 2 ^ (Ef n) := by ring
  rw [e1, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (Ef n))] at hc
  have e2 : |x - a n| / 2 ^ (Ef n) ≤ |x - a n| := div_le_self (abs_nonneg _) hE
  have e3 : 3 / 4 + clampR (x / 2 ^ Ef n) (↑Lc / 2) (↑Uc / 2) / 8 -
      (3 / 4 + clampR (a n / 2 ^ Ef n) (↑Lc / 2) (↑Uc / 2) / 8) =
      (clampR (x / 2 ^ Ef n) (↑Lc / 2) (↑Uc / 2) - clampR (a n / 2 ^ Ef n) (↑Lc / 2) (↑Uc / 2)) / 8 := by ring
  rw [e3, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
  have hpos : (0 : ℝ) ≤ 2 ^ (-(k : ℤ)) := by positivity
  linarith

end G34

set_option autoImplicit false

namespace G34
open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation
open Matrix

def labB (K : ℕ) (q : Bits K) : Fin (2 ^ K) := labelOfBits K (List.ofFn q)

theorem labB_bijective (K : ℕ) : Function.Bijective (labB K) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp⟩
  intro a b h
  have ha := bitsOf_lab K a
  have hb := bitsOf_lab K b
  unfold labB at h
  rw [← ha, ← hb, h]

theorem rayleigh_le {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (hA : A.IsHermitian)
    (x : ι → ℝ) : x ⬝ᵥ (A *ᵥ x) ≤ (⨆ i, hA.eigenvalues i) * (x ⬝ᵥ x) := by
  set b := hA.eigenvectorBasis with hb
  set X : EuclideanSpace ℝ ι := WithLp.toLp 2 x with hX
  set c : ι → ℝ := fun i => inner ℝ (b i) X with hc
  have hdot : ∀ i, (b i : ι → ℝ) ⬝ᵥ x = c i := by
    intro i; simp only [hc, hX, PiLp.inner_apply, dotProduct, RCLike.inner_apply, conj_trivial]
    apply Finset.sum_congr rfl; intro k _; ring
  have hexp : x = ∑ i, c i • (b i : ι → ℝ) := by
    have := b.sum_repr' X
    have h2 := congrArg WithLp.ofLp this
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul] at h2
    rw [hX] at h2
    exact h2.symm
  have hAx : A *ᵥ x = ∑ i, (c i * hA.eigenvalues i) • (b i : ι → ℝ) := by
    conv_lhs => rw [hexp]
    rw [Matrix.mulVec_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [Matrix.mulVec_smul, hA.mulVec_eigenvectorBasis, smul_smul]
  have h1 : x ⬝ᵥ (A *ᵥ x) = ∑ i, hA.eigenvalues i * c i ^ 2 := by
    rw [hAx, dotProduct_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [dotProduct_smul, dotProduct_comm, hdot]; simp only [smul_eq_mul]; ring
  have h2 : x ⬝ᵥ x = ∑ i, c i ^ 2 := by
    conv_lhs => arg 1; rw [hexp]
    rw [sum_dotProduct]
    apply Finset.sum_congr rfl; intro i _
    rw [smul_dotProduct, hdot]; simp only [smul_eq_mul]; ring
  rw [h1, h2, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact le_ciSup (Set.finite_range _).bddAbove i

theorem eigvec_dot {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (hA : A.IsHermitian) (i : ι) :
    (hA.eigenvectorBasis i : ι → ℝ) ⬝ᵥ (hA.eigenvectorBasis i : ι → ℝ) = 1 := by
  have h := hA.eigenvectorBasis.orthonormal.1 i
  have h2 : inner ℝ (hA.eigenvectorBasis i) (hA.eigenvectorBasis i) = 1 := by
    rw [real_inner_self_eq_norm_sq, h, one_pow]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at h2
  rw [dotProduct, ← h2]

theorem exists_top_eigvec {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (A : Matrix ι ι ℝ)
    (hA : A.IsHermitian) : ∃ u : ι → ℝ, u ⬝ᵥ u = 1 ∧ u ⬝ᵥ (A *ᵥ u) = ⨆ i, hA.eigenvalues i := by
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := hA.eigenvalues)
  refine ⟨hA.eigenvectorBasis i, eigvec_dot A hA i, ?_⟩
  rw [hA.mulVec_eigenvectorBasis, dotProduct_smul, ← hi, eigvec_dot A hA i]; simp

noncomputable def Phi (M : ℕ) (π : Equiv.Perm (Fin (2 ^ M))) : Bits M ≃ Fin (2 ^ M) :=
  (Equiv.ofBijective (labB M) (labB_bijective M)).trans π.symm

open Classical in
theorem adjExp_eq {M : ℕ} (G : SimpleGraph (Fin (2 ^ M))) (π : Equiv.Perm (Fin (2 ^ M)))
    (ψ : QState M) : adjExpectation G π ψ =
      (∑ x : Bits M, ∑ w : Bits M,
        (if G.Adj (π.symm (labB M x)) (π.symm (labB M w)) then star (ψ x) * ψ w else 0)).re := rfl

open Classical in
theorem perron_eq {M : ℕ} (G : SimpleGraph (Fin (2 ^ M))) :
    perron G = ⨆ i, (G.isHermitian_adjMatrix ℝ).eigenvalues i := rfl

open Classical in
theorem adjExp_matrix {M : ℕ} (G : SimpleGraph (Fin (2 ^ M))) (π : Equiv.Perm (Fin (2 ^ M)))
    (u : Fin (2 ^ M) → ℂ) :
    adjExpectation G π (fun x => u (Phi M π x)) =
      (fun a => (u a).re) ⬝ᵥ (G.adjMatrix ℝ *ᵥ (fun a => (u a).re)) +
      (fun a => (u a).im) ⬝ᵥ (G.adjMatrix ℝ *ᵥ (fun a => (u a).im)) := by
  rw [adjExp_eq]
  have hP : ∀ x, π.symm (labB M x) = Phi M π x := fun x => rfl
  simp only [hP]
  rw [Fintype.sum_equiv (Phi M π) _ (fun a => ∑ w : Bits M,
    (if G.Adj a (Phi M π w) then star (u a) * u (Phi M π w) else 0)) (fun x => rfl)]
  have : ∀ a, ∑ w : Bits M, (if G.Adj a (Phi M π w) then star (u a) * u (Phi M π w) else 0) =
      ∑ b, (if G.Adj a b then star (u a) * u b else 0) :=
    fun a => Fintype.sum_equiv (Phi M π) _ _ (fun w => rfl)
  simp only [this]
  rw [Complex.re_sum]
  simp only [Complex.re_sum, dotProduct, mulVec, SimpleGraph.adjMatrix_apply, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  by_cases h : G.Adj a b <;> simp [h, Complex.mul_re]

open Classical in
theorem adjExp_le_perron {M : ℕ} (G : SimpleGraph (Fin (2 ^ M))) (π : Equiv.Perm (Fin (2 ^ M)))
    (ψ : QState M) (hψ : Normalized ψ) : adjExpectation G π ψ ≤ perron G := by
  set u : Fin (2 ^ M) → ℂ := fun a => ψ ((Phi M π).symm a) with hu
  have hψu : ψ = fun x => u (Phi M π x) := by funext x; simp [hu]
  rw [hψu, adjExp_matrix, perron_eq]
  have h1 := rayleigh_le (G.adjMatrix ℝ) (G.isHermitian_adjMatrix ℝ) (fun a => (u a).re)
  have h2 := rayleigh_le (G.adjMatrix ℝ) (G.isHermitian_adjMatrix ℝ) (fun a => (u a).im)
  have hn : (fun a => (u a).re) ⬝ᵥ (fun a => (u a).re) + (fun a => (u a).im) ⬝ᵥ (fun a => (u a).im) = 1 := by
    rw [← hψ]
    simp only [dotProduct, ← Finset.sum_add_distrib]
    rw [← Fintype.sum_equiv (Phi M π) (fun x => ‖ψ x‖ ^ 2) _ (fun x => by
      simp only [hu, Equiv.symm_apply_apply]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply])]
  calc _ ≤ (⨆ i, (G.isHermitian_adjMatrix ℝ).eigenvalues i) *
        ((fun a => (u a).re) ⬝ᵥ (fun a => (u a).re)) +
        (⨆ i, (G.isHermitian_adjMatrix ℝ).eigenvalues i) *
        ((fun a => (u a).im) ⬝ᵥ (fun a => (u a).im)) := add_le_add h1 h2
    _ = _ := by rw [← mul_add, hn, mul_one]

open Classical in
theorem exists_psi_perron {M : ℕ} (G : SimpleGraph (Fin (2 ^ M))) (π : Equiv.Perm (Fin (2 ^ M))) :
    ∃ ψ : QState M, Normalized ψ ∧ adjExpectation G π ψ = perron G := by
  have : Nonempty (Fin (2 ^ M)) := ⟨⟨0, by positivity⟩⟩
  obtain ⟨u, hu1, hu2⟩ := exists_top_eigvec (G.adjMatrix ℝ) (G.isHermitian_adjMatrix ℝ)
  refine ⟨fun x => ((u (Phi M π x) : ℝ) : ℂ), ?_, ?_⟩
  · unfold Normalized
    rw [Fintype.sum_equiv (Phi M π) _ (fun a => u a ^ 2) (fun x => by simp)]
    rw [← hu1, dotProduct]; apply Finset.sum_congr rfl; intro a _; ring
  · rw [adjExp_matrix (u := fun a => ((u a : ℝ) : ℂ)), perron_eq]
    simp only [Complex.ofReal_re, Complex.ofReal_im]
    rw [← hu2]
    simp [dotProduct]

open Classical in
theorem perron_nonneg {M : ℕ} (G : SimpleGraph (Fin (2 ^ M))) (π : Equiv.Perm (Fin (2 ^ M))) :
    0 ≤ perron G := by
  let z0 : Bits M := fun _ => false
  let ψ0 : QState M := fun z => if z = z0 then 1 else 0
  have hn : Normalized ψ0 := by
    unfold Normalized
    rw [Finset.sum_eq_single z0 (fun b _ hb => by simp [ψ0, hb]) (by simp)]; simp [ψ0]
  have h := adjExp_le_perron G π ψ0 hn
  have h0 : adjExpectation G π ψ0 = 0 := by
    rw [adjExp_eq]; simp only [ψ0]
    rw [Complex.re_sum]
    apply Finset.sum_eq_zero; intro x _
    rw [Complex.re_sum]
    apply Finset.sum_eq_zero; intro i _
    by_cases hx : x = z0
    · by_cases hi : i = z0
      · subst hx; subst hi
        rw [if_neg (G.irrefl)]; simp
      · simp [hi]
    · simp [hx]
  linarith

theorem accept_le_one {m : ℕ} (C : StoqCircuit m) (O : Oracle) (x : Bits m) (ψ : QState C.witness)
    (hn : ∑ y, ‖C.initial x ψ y‖ ^ 2 = 1) : C.accept O x ψ ≤ 1 := by
  unfold StoqCircuit.accept
  set v := C.gates.foldl (fun st g => g.apply O st) (C.initial x ψ) with hv
  have h1 : ∀ z, ‖v z + v (Function.update z C.output (!z C.output))‖ ^ 2 ≤
      2 * ‖v z‖ ^ 2 + 2 * ‖v (Function.update z C.output (!z C.output))‖ ^ 2 := by
    intro z
    have := norm_add_le (v z) (v (Function.update z C.output (!z C.output)))
    have hn1 := norm_nonneg (v z + v (Function.update z C.output (!z C.output)))
    nlinarith [sq_nonneg (‖v z‖ - ‖v (Function.update z C.output (!z C.output))‖)]
  have h2 : ∑ z, ‖v (Function.update z C.output (!z C.output))‖ ^ 2 = ∑ z, ‖v z‖ ^ 2 :=
    Fintype.sum_equiv (Function.Involutive.toPerm (outFlip C.output) (outFlip_outFlip C.output)) _ _
      (fun z => rfl)
  have h3 : ∑ z, ‖v z‖ ^ 2 = 1 := by
    rw [← hn]
    have : ∀ z, v z = C.initial x ψ (bwd O C.gates z) := fun z => by rw [hv, foldl_apply]; rfl
    simp only [this]
    exact Fintype.sum_equiv (fwdEquiv O C.gates).symm _ _ (fun z => rfl)
  have := Finset.sum_le_sum (fun z (_ : z ∈ Finset.univ) => h1 z)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h2, h3] at this
  linarith

theorem perron_le_D (m d : ℕ) (G : SimpleGraph (Fin (2 ^ m))) (π : Equiv.Perm (Fin (2 ^ m)))
    (hdeg : maxDegree G ≤ d) : perron G ≤ degreeNormalization d := by
  obtain ⟨ψ, hψ, he⟩ := exists_psi_perron G π
  have h := accept_main m d G π hdeg (fun _ => false) ψ hψ
  have h1 := accept_le_one (circE m d (eD d)) (graphBits d G π) (fun _ => false) ψ (init_normalized _ ψ hψ)
  rw [h, he] at h1
  have hD : (0 : ℝ) < degreeNormalization d := by
    have : 0 < degreeNormalization d := by unfold degreeNormalization; split_ifs <;> positivity
    exact_mod_cast this
  have h2 : perron G / (2 * (degreeNormalization d : ℝ)) ≤ 1 / 2 := by linarith
  rw [div_le_iff₀ (by positivity)] at h2
  linarith

end G34

set_option autoImplicit false

namespace G34
open SignFreeOracle.Separation
open OAI.RationalHitting.StackLanguage (BitWord Unary Coding)

section
variable {A : Type} [Coding A] {M D E : A → Unary}

theorem P_affE (hM : PP M) (hD : PP D) (hE : PP E) (a b c k : ℕ) :
    PP (fun x => (⟨a * (M x).val + b * (E x).val + c * (D x).val + k⟩ : Unary)) :=
  P_add (P_add (P_add (P_mul (P_uc a) hM) (P_mul (P_uc b) hE)) (P_mul (P_uc c) hD)) (P_uc k)

theorem P_affIE (hM : PP M) (hD : PP D) (hE : PP E) (a b c k : ℕ) {I : A → Unary} (hI : PP I) :
    PP (fun x => (⟨a * (M x).val + b * (E x).val + c * (D x).val + k + (I x).val⟩ : Unary)) :=
  P_add (P_affE hM hD hE a b c k) hI

theorem P_NNE (hM : PP M) (hD : PP D) (hE : PP E) :
    PP (fun x => (⟨NN (M x).val (D x).val ((E x).val)⟩ : Unary)) :=
  (P_affE hM hD hE 7 3 1 14).of_eq (fun x => by congr 1; unfold NN; ring)

theorem P_wCE (hM : PP M) (hD : PP D) (hE : PP E) :
    PP (fun x => (⟨wC (M x).val (D x).val ((E x).val)⟩ : Unary)) :=
  (P_affE hM hD hE 7 2 1 13).of_eq (fun x => by congr 1; unfold wC; ring)

end

end G34

set_option autoImplicit false

namespace G34
open SignFreeOracle.Separation
open OAI.RationalHitting.StackLanguage (BitWord Unary Coding)

section
variable {A : Type} [Coding A] {M D E : A → Unary}

variable (hM : PP M) (hD : PP D) (hE : PP E)
include hM hD hE

theorem P_wOE {I : A → Unary} (hI : PP I) :
    PP (fun x => (⟨wO (M x).val ((E x).val) (I x).val⟩ : Unary)) :=
  (P_affIE hM hD hE 4 1 0 11 hI).of_eq (fun x => by congr 1; unfold wO; ring)
theorem P_wZE (s : ℕ) : PP (fun x => (⟨wZ (M x).val ((E x).val) s⟩ : Unary)) :=
  (P_affE hM hD hE 3 1 0 (8 + s)).of_eq (fun x => by congr 1; unfold wZ; ring)
theorem P_wSE : PP (fun x => (⟨wS (M x).val ((E x).val)⟩ : Unary)) :=
  (P_affE hM hD hE 3 1 0 3).of_eq (fun x => by congr 1; unfold wS; ring)
theorem P_wEqE : PP (fun x => (⟨wEq (M x).val ((E x).val)⟩ : Unary)) :=
  (P_affE hM hD hE 3 1 0 4).of_eq (fun x => by congr 1; unfold wEq; ring)
theorem P_wEqxE : PP (fun x => (⟨wEqx (M x).val ((E x).val)⟩ : Unary)) :=
  (P_affE hM hD hE 3 1 0 5).of_eq (fun x => by congr 1; unfold wEqx; ring)
theorem P_wTE : PP (fun x => (⟨wT (M x).val ((E x).val)⟩ : Unary)) :=
  (P_affE hM hD hE 3 1 0 6).of_eq (fun x => by congr 1; unfold wT; ring)
theorem P_wBE : PP (fun x => (⟨wB (M x).val ((E x).val)⟩ : Unary)) :=
  (P_affE hM hD hE 3 1 0 7).of_eq (fun x => by congr 1; unfold wB; ring)
theorem P_wVE : PP (fun x => (⟨wV (M x).val ((E x).val)⟩ : Unary)) :=
  (P_affE hM hD hE 3 1 0 0).of_eq (fun x => by congr 1; unfold wV; ring)
theorem P_wSmE : PP (fun x => (⟨wSm (M x).val ((E x).val)⟩ : Unary)) :=
  (P_affE hM hD hE 3 1 0 1).of_eq (fun x => by congr 1; unfold wSm; ring)
theorem P_wFlE : PP (fun x => (⟨wFl (M x).val ((E x).val)⟩ : Unary)) :=
  (P_affE hM hD hE 3 1 0 2).of_eq (fun x => by congr 1; unfold wFl; ring)
theorem P_wXE {I : A → Unary} (hI : PP I) : PP (fun x => (⟨wX (M x).val (I x).val⟩ : Unary)) :=
  (P_affIE hM hD hE 1 0 0 0 hI).of_eq (fun x => by congr 1; unfold wX; ring)
theorem P_wYE {I : A → Unary} (hI : PP I) : PP (fun x => (⟨wY (M x).val (I x).val⟩ : Unary)) :=
  (P_affIE hM hD hE 2 0 0 0 hI).of_eq (fun x => by congr 1; unfold wY; ring)
theorem P_wJE {I : A → Unary} (hI : PP I) : PP (fun x => (⟨wJ (M x).val (I x).val⟩ : Unary)) :=
  (P_affIE hM hD hE 3 0 0 0 hI).of_eq (fun x => by congr 1; unfold wJ; ring)
theorem P_wRE {I : A → Unary} (hI : PP I) :
    PP (fun x => (⟨wR (M x).val ((E x).val) (I x).val⟩ : Unary)) :=
  (P_affIE hM hD hE 3 1 0 11 hI).of_eq (fun x => by congr 1; unfold wR; ring)
theorem P_aBE : PP (fun x => (⟨aB (M x).val (D x).val ((E x).val)⟩ : Unary)) :=
  (P_affE hM hD hE 6 1 1 11).of_eq (fun x => by congr 1; unfold aB; ring)
theorem P_wIE {I : A → Unary} (hI : PP I) :
    PP (fun x => (⟨wI (M x).val (D x).val ((E x).val) (I x).val⟩ : Unary)) :=
  (P_affIE hM hD hE 7 2 1 14 hI).of_eq (fun x => by congr 1; unfold wI; ring)
theorem P_linE (a b c k : ℕ) :
    PP (fun x => (⟨a * (M x).val + b * (E x).val + c * (D x).val + k⟩ : Unary)) := P_affE hM hD hE a b c k

end

section
variable {A : Type} [Coding A] {M D E : A → Unary} (hM : PP M) (hD : PP D) (hE : PP E)
include hM hD hE

theorem P_addrCE {B0 I0 J : A → Unary} (hB0 : PP B0) (hI0 : PP I0) (hJ : PP J) :
    PP (fun x => (⟨addrC (M x).val ((E x).val) (B0 x).val (I0 x).val (J x).val⟩ : BitWord)) := by
  have hM' := P_lift (A := A) hM; have hD' := P_lift (A := A) hD; have hE' := P_lift (A := A) hE
  have hs : PP (fun y : A × Unary => y.2) := P_snd
  have r1 := P_wrange (n := M) hM (P_cn (P_wOE hM' hD' hE' hs))
  have r2 := P_wrange (n := M) hM (P_cn (P_add (P_lift hB0) hs))
  have r3 := P_wrange (n := I0) hI0 (P_cn (P_wOE hM' hD' hE' (P_add hM' hs)))
  have r4 := P_wrange (n := J) hJ (P_cn (P_wOE hM' hD' hE' (P_add (P_add hM' (P_lift hI0)) hs)))
  have h := P_wapp (P_wapp (P_wapp (P_wapp (P_wapp (P_wapp r1 (P_cn (P_wZE hM hD hE 0))) r2) r3)
    (P_cn (P_wZE hM hD hE 1))) r4) (P_cn (P_wZE hM hD hE 2))
  exact h.of_eq (fun x => by rw [addrC_eq'])

theorem P_qWE {B0 I0 J T : A → Unary} (hB0 : PP B0) (hI0 : PP I0) (hJ : PP J) (hT : PP T) :
    PP (fun x => qW (M x).val ((E x).val) (B0 x).val (I0 x).val (J x).val (T x).val) := by
  have h := P_wapp (P_wapp (P_wapp (P_cn (P_uc (A := A) 3))
    (P_cn (P_add (P_add (P_add (P_mul (P_uc 2) hM) hI0) hJ) (P_uc 3)))) (P_addrCE hM hD hE hB0 hI0 hJ))
    (P_cn hT)
  exact h.of_eq (fun x => rfl)

end

end G34

set_option autoImplicit false

namespace G34
open SignFreeOracle.Separation
open OAI.RationalHitting.StackLanguage (BitWord Unary Coding)

section
variable {A : Type} [Coding A] {M D E : A → Unary} (hM : PP M) (hD : PP D) (hE : PP E)
include hM hD hE

theorem P_onesWE : PP (fun x => onesW (M x).val (D x).val ((E x).val)) := by
  have hM' := P_lift (A := A) hM; have hD' := P_lift (A := A) hD; have hE' := P_lift (A := A) hE
  have h := P_tab (n := fun x => (⟨2 * (M x).val + (D x).val⟩ : Unary))
    (P_add (P_mul (P_uc 2) hM) hD)
    (P_cX (P_NNE hM' hD' hE') (P_wCE hM' hD' hE') (P_wOE hM' hD' hE' P_snd))
  exact h.of_eq (fun x => rfl)

theorem P_innerYWE {I0 : A → Unary} (hI0 : PP I0) :
    PP (fun x => innerYW (M x).val (D x).val ((E x).val) (I0 x).val) := by
  have hM' := P_lift (A := A) hM; have hD' := P_lift (A := A) hD; have hE' := P_lift (A := A) hE
  have hq := P_qWE hM' hD' hE' hM' (P_lift hI0) P_snd (P_wSE hM' hD' hE')
  have h := P_fmap (n := M) hM (P_lapp (P_lsing hq) (P_lapp (P_lsing
    (P_cT (P_NNE hM' hD' hE') (P_wCE hM' hD' hE') (P_wEqE hM' hD' hE') (P_wSE hM' hD' hE') (P_wYE hM' hD' hE' P_snd)))
    (P_lsing hq)))
  exact h.of_eq (fun x => rfl)

theorem P_eqWE {I0 : A → Unary} (hI0 : PP I0) :
    PP (fun x => eqW (M x).val (D x).val ((E x).val) (I0 x).val) := by
  have hb := P_add (P_add (P_add (P_mul (P_uc 7) hM) (P_mul (P_uc 2) hE)) hD) (P_uc (A := A) 14)
  have h := P_mandRegW (p := fun y : A × Unary => (I0 y.1).val.testBit y.2.val)
    (P_NNE hM hD hE) (P_wCE hM hD hE) hE hb (P_testBit (P_lift hI0) P_snd) (P_wEqE hM hD hE) (P_aBE hM hD hE)
  exact h.of_eq (fun x => rfl)

theorem P_iterYWE {I0 : A → Unary} (hI0 : PP I0) :
    PP (fun x => iterYW (M x).val (D x).val ((E x).val) (I0 x).val) := by
  have h := P_lapp (P_lapp (P_lapp (P_eqWE hM hD hE hI0) (P_innerYWE hM hD hE hI0))
    (P_lsing (P_cC (P_NNE hM hD hE) (P_wCE hM hD hE) (P_wEqE hM hD hE) (P_wVE hM hD hE)))) (P_eqWE hM hD hE hI0)
  exact h.of_eq (fun x => rfl)

theorem P_loopYWE : PP (fun x => loopYW (M x).val (D x).val ((E x).val)) := by
  have h := P_fmap (n := D) hD (P_iterYWE (P_lift (A := A) hM) (P_lift hD) (P_lift hE) P_snd)
  exact h.of_eq (fun x => rfl)

theorem P_xorXYWE : PP (fun x => xorXYW (M x).val (D x).val ((E x).val)) := by
  have hM' := P_lift (A := A) hM; have hD' := P_lift (A := A) hD; have hE' := P_lift (A := A) hE
  have h := P_tab (n := M) hM (P_cC (P_NNE hM' hD' hE') (P_wCE hM' hD' hE') (P_wXE hM' hD' hE' P_snd)
    (P_wYE hM' hD' hE' P_snd))
  exact h.of_eq (fun x => rfl)

theorem P_sameWE : PP (fun x => sameW (M x).val (D x).val ((E x).val)) := by
  have hmr := P_mandRegW (p := fun _ : A × Unary => false) (P_NNE hM hD hE) (P_wCE hM hD hE) hM
    (P_mul (P_uc 2) hM) (OAI.RationalHitting.StackLanguage.Poly.const false) (P_wSmE hM hD hE) (P_aBE hM hD hE)
  have h := P_lapp (P_lapp (P_xorXYWE hM hD hE) hmr) (P_xorXYWE hM hD hE)
  exact h.of_eq (fun x => rfl)

theorem P_flWE : PP (fun x => flW (M x).val (D x).val ((E x).val)) := by
  have hmr := P_mandRegW (p := fun y : A × Unary => decide (y.2.val = 0)) (P_NNE hM hD hE) (P_wCE hM hD hE)
    (P_uc 2) (P_wVE hM hD hE) (P_eq P_snd (P_uc 0)) (P_wFlE hM hD hE) (P_aBE hM hD hE)
  have h := P_lapp (P_lsing (P_cX (P_NNE hM hD hE) (P_wCE hM hD hE) (P_wFlE hM hD hE))) hmr
  exact h.of_eq (fun x => rfl)

theorem P_kRWE {J0 : A → Unary} (hJ0 : PP J0) :
    PP (fun x => kRW (M x).val (D x).val ((E x).val) (J0 x).val) := by
  have hM' := P_lift (A := A) hM; have hD' := P_lift (A := A) hD; have hE' := P_lift (A := A) hE
  have hq := P_tab (n := M) hM (P_qWE hM' hD' hE' (P_mul (P_uc 2) hM') (P_lift hJ0) P_snd
    (P_wRE hM' hD' hE' P_snd))
  have hx := P_tab (n := M) hM (P_cC (P_NNE hM' hD' hE') (P_wCE hM' hD' hE') (P_wXE hM' hD' hE' P_snd)
    (P_wRE hM' hD' hE' P_snd))
  have hb := P_add (P_add (P_mul (P_uc 3) hM) hE) (P_uc (A := A) 11)
  have hmr := P_mandRegW (p := fun _ : A × Unary => false) (P_NNE hM hD hE) (P_wCE hM hD hE) hM
    hb (OAI.RationalHitting.StackLanguage.Poly.const false) (P_wEqxE hM hD hE) (P_aBE hM hD hE)
  have h := P_lapp (P_lapp hq hx) hmr
  exact h.of_eq (fun x => rfl)

theorem P_setJWE {J0 : A → Unary} (hJ0 : PP J0) :
    PP (fun x => setJW (M x).val (D x).val ((E x).val) (J0 x).val) := by
  have hM' := P_lift (A := A) hM; have hD' := P_lift (A := A) hD; have hE' := P_lift (A := A) hE
  have h := P_fmap (n := fun x => (⟨(E x).val⟩ : Unary)) hE
    (P_cond (P_testBit (P_lift hJ0) P_snd)
      (P_lsing (P_cC (P_NNE hM' hD' hE') (P_wCE hM' hD' hE') (P_wEqxE hM' hD' hE') (P_wJE hM' hD' hE' P_snd)))
      P_lnil)
  exact h.of_eq (fun x => rfl)

theorem P_iterRWE {J0 : A → Unary} (hJ0 : PP J0) :
    PP (fun x => iterRW (M x).val (D x).val ((E x).val) (J0 x).val) := by
  have hk := P_kRWE hM hD hE hJ0
  have h := P_lapp (P_lapp hk (P_setJWE hM hD hE hJ0)) (P_rev' hk)
  exact h.of_eq (fun x => rfl)

theorem P_loopRWE : PP (fun x => loopRW (M x).val (D x).val ((E x).val)) := by
  have h := P_fmap (n := D) hD (P_iterRWE (P_lift (A := A) hM) (P_lift hD) (P_lift hE) P_snd)
  exact h.of_eq (fun x => rfl)

theorem P_compWE : PP (fun x => compW (M x).val (D x).val ((E x).val)) := by
  have h := P_lapp (P_lapp (P_lapp (P_lapp (P_onesWE hM hD hE) (P_loopYWE hM hD hE)) (P_sameWE hM hD hE))
    (P_flWE hM hD hE)) (P_loopRWE hM hD hE)
  exact h.of_eq (fun x => rfl)

theorem P_tGWE : PP (fun x => tGW (M x).val (D x).val ((E x).val)) := by
  have ht := P_tofW (p1 := fun _ => true) (p2 := fun _ => false) (P_NNE hM hD hE) (P_wCE hM hD hE)
    (P_wCE hM hD hE) (OAI.RationalHitting.StackLanguage.Poly.const true) (P_wFlE hM hD hE)
    (OAI.RationalHitting.StackLanguage.Poly.const false) (P_aBE hM hD hE)
  have hc := P_cnotW (p := fun _ => true) (P_NNE hM hD hE) (P_wCE hM hD hE) (P_aBE hM hD hE)
    (OAI.RationalHitting.StackLanguage.Poly.const true) (P_wTE hM hD hE)
  have h := P_lapp (P_lapp ht hc) ht
  exact h.of_eq (fun x => rfl)

theorem P_fredWE {Wa Wb : A → Unary} (ha : PP Wa) (hb : PP Wb) :
    PP (fun x => fredW (M x).val (D x).val ((E x).val) (Wa x).val (Wb x).val) := by
  have hc := P_cC (P_NNE hM hD hE) (P_wCE hM hD hE) hb ha
  have h := P_lapp (P_lsing hc) (P_lapp (P_lsing (P_cT (P_NNE hM hD hE) (P_wCE hM hD hE) (P_wTE hM hD hE) ha hb))
    (P_lsing hc))
  exact h.of_eq (fun x => rfl)

theorem P_actWE : PP (fun x => actW (M x).val (D x).val ((E x).val)) := by
  have hM' := P_lift (A := A) hM; have hD' := P_lift (A := A) hD; have hE' := P_lift (A := A) hE
  have h1 := P_fmap (n := M) hM (P_fredWE hM' hD' hE' (P_wXE hM' hD' hE' P_snd) (P_wYE hM' hD' hE' P_snd))
  have h2 := P_fmap (n := fun x => (⟨(E x).val⟩ : Unary)) hE
    (P_fredWE hM' hD' hE' (P_wIE hM' hD' hE' P_snd) (P_wJE hM' hD' hE' P_snd))
  have h := P_lapp (P_lapp (P_lapp (P_lapp (P_tGWE hM hD hE) h1) h2)
    (P_lsing (P_cT (P_NNE hM hD hE) (P_wCE hM hD hE) (P_wCE hM hD hE) (P_wFlE hM hD hE) (P_wBE hM hD hE)))) (P_tGWE hM hD hE)
  exact h.of_eq (fun x => rfl)

theorem P_gatesWE : PP (fun x => gatesW (M x).val (D x).val ((E x).val)) := by
  have hc := P_compWE hM hD hE
  have h := P_lapp (P_lapp hc (P_actWE hM hD hE)) (P_rev' hc)
  exact h.of_eq (fun x => rfl)

theorem P_codeE : PP (fun x => (⟨(circE (M x).val (D x).val ((E x).val)).code⟩ : BitWord)) := by
  have hg := P_gatesWE hM hD hE
  have hz := P_add (P_add (P_add (P_mul (P_uc 5) hM) (P_mul (P_uc 2) hE)) hD) (P_uc (A := A) 13)
  have h := P_wapp (P_wapp (P_wapp (P_wapp (P_wapp (P_wapp (P_cn hM) (P_cn hM)) (P_cn hz))
    (P_cn (P_add hE (P_uc 1)))) (P_cn (P_wCE hM hD hE))) (P_cn (P_len hg))) (P_concat hg)
  exact h.of_eq (fun x => by rw [code_circE]; rfl)

end

end G34

set_option autoImplicit false

namespace G34
open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation

section mix
variable {N : ℕ}

def embG : StoqGate N → StoqGate (N + 2)
  | .x t => .x (Fin.castAdd 2 t)
  | .cnot c t h => .cnot (Fin.castAdd 2 c) (Fin.castAdd 2 t) ((Fin.castAdd_injective N 2).ne h)
  | .toffoli a b t h1 h2 h3 => .toffoli (Fin.castAdd 2 a) (Fin.castAdd 2 b) (Fin.castAdd 2 t)
      ((Fin.castAdd_injective N 2).ne h1) ((Fin.castAdd_injective N 2).ne h2)
      ((Fin.castAdd_injective N 2).ne h3)
  | .query addr t hd hs => .query (addr.map (Fin.castAdd 2)) (Fin.castAdd 2 t)
      (hd.map (Fin.castAdd_injective N 2))
      (by
        intro h
        obtain ⟨a, ha, he⟩ := List.mem_map.1 h
        rw [Fin.castAdd_injective N 2 he] at ha
        exact hs ha)

theorem code_embG (g : StoqGate N) : (embG g).code = g.code := by
  cases g <;> simp [embG, StoqGate.code, List.flatMap_map, Function.comp_def]

def sW (N : ℕ) : Fin (N + 2) := ⟨N, by omega⟩
def pW (N : ℕ) : Fin (N + 2) := ⟨N + 1, by omega⟩

theorem sW_ne_pW : sW N ≠ pW N := by simp [sW, pW, Fin.ext_iff]
theorem pW_ne_cast (o : Fin N) : pW N ≠ Fin.castAdd 2 o := by
  simp [pW, Fin.ext_iff]; have := o.2; omega
theorem sW_ne_cast (o : Fin N) : sW N ≠ Fin.castAdd 2 o := by
  simp [sW, Fin.ext_iff]; have := o.2; omega

def fredG (o : Fin N) : List (StoqGate (N + 2)) :=
  [.cnot (pW N) (Fin.castAdd 2 o) (pW_ne_cast o),
   .toffoli (sW N) (Fin.castAdd 2 o) (pW N) (sW_ne_cast o) sW_ne_pW (pW_ne_cast o).symm,
   .cnot (pW N) (Fin.castAdd 2 o) (pW_ne_cast o)]

def ext (z : Bits N) (s p : Bool) : Bits (N + 2) := fun i =>
  if h : i.val < N then z ⟨i.val, h⟩ else if i.val = N then s else p

theorem ext_cast (z : Bits N) (s p : Bool) (i : Fin N) : ext z s p (Fin.castAdd 2 i) = z i := by
  simp [ext]

theorem ext_sW (z : Bits N) (s p : Bool) : ext z s p (sW N) = s := by simp [ext, sW]
theorem ext_pW (z : Bits N) (s p : Bool) : ext z s p (pW N) = p := by simp [ext, pW]

theorem ext_update (z : Bits N) (s p : Bool) (t : Fin N) (v : Bool) :
    Function.update (ext z s p) (Fin.castAdd 2 t) v = ext (Function.update z t v) s p := by
  funext i
  by_cases hi : i.val < N
  · simp [ext, hi, Function.update_apply, Fin.ext_iff]
  · have : i.val ≠ t.val := by have := t.2; omega
    simp [ext, hi, Function.update_apply, Fin.ext_iff, this]

theorem ext_update_p (z : Bits N) (s p v : Bool) :
    Function.update (ext z s p) (pW N) v = ext z s v := by
  funext i
  by_cases hi : i.val < N
  · have : i.val ≠ N + 1 := by omega
    simp [ext, hi, Function.update_apply, Fin.ext_iff, pW, this]
  · by_cases h2 : i.val = N
    · simp [ext, hi, Function.update_apply, Fin.ext_iff, pW, h2]
    · have : i.val = N + 1 := by have := i.2; omega
      simp [ext, hi, Function.update_apply, Fin.ext_iff, pW, this]

theorem flip_embG (O : Oracle) (g : StoqGate N) (z : Bits N) (s p : Bool) :
    (embG g).flip O (ext z s p) = ext (g.flip O z) s p := by
  cases g with
  | x t => simp only [embG, StoqGate.flip, ext_cast, ext_update]
  | cnot c t _ => simp only [embG, StoqGate.flip, ext_cast, ext_update]
  | toffoli a b t _ _ _ => simp only [embG, StoqGate.flip, ext_cast, ext_update]
  | query addr t _ _ =>
    simp only [embG, StoqGate.flip, ext_cast, ext_update, List.map_map, Function.comp_def]

theorem foldr_embG (O : Oracle) (L : List (StoqGate N)) (z : Bits N) (s p : Bool) :
    (L.map embG).foldr (fun g z => g.flip O z) (ext z s p) =
      ext (L.foldr (fun g z => g.flip O z) z) s p := by
  induction L with
  | nil => rfl
  | cons g L ih => simp only [List.map_cons, List.foldr_cons, ih, flip_embG]

theorem foldr_fred (O : Oracle) (o : Fin N) (z : Bits N) (s p : Bool) :
    (fredG o).foldr (fun g z => g.flip O z) (ext z s p) =
      if s then ext (Function.update z o p) true (z o) else ext z false p := by
  simp only [fredG, List.foldr_cons, List.foldr_nil, StoqGate.flip, ext_cast, ext_pW, ext_sW,
    ext_update, ext_update_p, Function.update_self, Function.update_idem]
  have key : ∀ v, z o = v → Function.update z o v = z := fun v h => h ▸ Function.update_eq_self o z
  cases s <;> cases hz : z o <;> cases p <;> simp [hz, key _ hz]

end mix

abbrev mixC {m : ℕ} (C : StoqCircuit m) : StoqCircuit m where
  witness := C.witness
  zeros := C.zeros
  plus := C.plus + 2
  output := Fin.castAdd 2 C.output
  gates := C.gates.map embG ++ fredG C.output

section mixacc
variable {N : ℕ}

def extE : Bits N × Bool × Bool ≃ Bits (N + 2) where
  toFun t := ext t.1 t.2.1 t.2.2
  invFun y := (fun i => y (Fin.castAdd 2 i), y (sW N), y (pW N))
  left_inv t := by
    obtain ⟨z, s, p⟩ := t
    simp only [ext_cast, ext_sW, ext_pW]
  right_inv y := by
    funext i
    simp only [ext]
    by_cases hi : i.val < N
    · rw [dif_pos hi]; congr 1
    · rw [dif_neg hi]
      by_cases h2 : i.val = N
      · rw [if_pos h2]; congr 1; ext; simp [sW, h2]
      · rw [if_neg h2]; congr 1; ext; simp [pW]; have := i.2; omega

theorem bitAt_ext_lt (z : Bits N) (s p : Bool) (k : ℕ) (hk : k < N) :
    bitAt (ext z s p) k = bitAt z k := by
  unfold bitAt; rw [dif_pos (by omega), dif_pos hk]; simp [ext, hk]

theorem update_outFlip (o : Fin N) (z : Bits N) (v : Bool) :
    Function.update (outFlip o z) o v = Function.update z o v := by
  unfold outFlip; exact Function.update_idem _ _ _

theorem sum_update_bool (o : Fin N) (g : Bits N → ℝ) :
    ∑ z, (g (Function.update z o true) + g (Function.update z o false)) = 2 * ∑ z, g z := by
  have hp : ∀ z, g (Function.update z o true) + g (Function.update z o false) = g z + g (outFlip o z) := by
    intro z
    have key : ∀ v, z o = v → Function.update z o v = z := fun v h => h ▸ Function.update_eq_self o z
    unfold outFlip
    cases hz : z o
    · rw [key false hz, add_comm]; rfl
    · rw [key true hz]; rfl
  simp only [hp]
  rw [Finset.sum_add_distrib, two_mul]
  congr 1
  exact Fintype.sum_equiv ⟨outFlip o, outFlip o, outFlip_outFlip _, outFlip_outFlip _⟩ _ _ (fun z => rfl)

end mixacc

theorem init_mix {m : ℕ} (C : StoqCircuit m) (x : Bits m) (ψ : QState C.witness)
    (z : Bits (m + C.witness + C.zeros + C.plus)) (s p : Bool) :
    (mixC C).initial x ψ (ext (N := m + C.witness + C.zeros + C.plus) z s p) = C.initial x ψ z / 2 := by
  unfold StoqCircuit.initial
  have hb : ∀ k, k < m + C.witness + C.zeros + C.plus → bitAt (ext z s p) k = bitAt z k :=
    fun k hk => bitAt_ext_lt z s p k hk
  have h1 : (∀ i : Fin m, bitAt (ext z s p) i = x i) ↔ (∀ i : Fin m, bitAt z i = x i) :=
    forall_congr' fun i => by rw [hb _ (by have := i.2; omega)]
  have h2 : (∀ j : Fin (mixC C).zeros, bitAt (ext z s p) (m + (mixC C).witness + j) = false) ↔
      (∀ j : Fin C.zeros, bitAt z (m + C.witness + j) = false) :=
    forall_congr' fun j => by
      rw [hb _ (by have := j.2; simp only [mixC] at this ⊢; omega)]
  have h3 : (fun i : Fin (mixC C).witness => bitAt (ext z s p) (m + i)) =
      (fun i : Fin C.witness => bitAt z (m + i)) :=
    funext fun i => hb _ (by have := i.2; simp only [mixC] at this ⊢; omega)
  have hs : Real.sqrt ((2 : ℝ) ^ (mixC C).plus) = Real.sqrt ((2 : ℝ) ^ C.plus) * 2 := by
    simp only [mixC]
    rw [pow_add, Real.sqrt_mul (by positivity), show (2 : ℝ) ^ 2 = 2 ^ 2 from rfl,
      Real.sqrt_sq (by norm_num)]
  split_ifs with ha hb hb
  · have e3 : ψ (fun i : Fin (mixC C).witness => bitAt (ext z s p) (m + i)) =
        ψ (fun i : Fin C.witness => bitAt z (m + i)) := congrArg ψ h3
    have e4 : ∀ (a : ℂ) (r : ℝ), a / ((r * 2 : ℝ) : ℂ) = a / (r : ℂ) / 2 := by
      intro a r; push_cast; rw [div_div]
    exact (congrArg₂ (· / ·) e3 (congrArg (fun r : ℝ => (r : ℂ)) hs)).trans (e4 _ _)
  · exact absurd ((and_congr h1 h2).mp ha) hb
  · exact absurd ((and_congr h1 h2).mpr hb) ha
  · simp

section core
variable {N : ℕ}

theorem bwd_core (O : Oracle) (L : List (StoqGate N)) (o : Fin N) (z : Bits N) (s p : Bool) :
    (L.map embG ++ fredG o).foldr (fun g z => g.flip O z) (ext z s p) =
      if s then ext (L.foldr (fun g z => g.flip O z) (Function.update z o p)) true (z o)
      else ext (L.foldr (fun g z => g.flip O z) z) false p := by
  rw [List.foldr_append, foldr_fred]
  cases s
  · simp only [Bool.false_eq_true, if_false]; exact foldr_embG _ _ _ _ _
  · simp only [if_true]; exact foldr_embG _ _ _ _ _

theorem out_core (o : Fin N) (z : Bits N) (s p : Bool) :
    Function.update (ext z s p) (Fin.castAdd 2 o) (!(ext z s p) (Fin.castAdd 2 o)) =
      ext (outFlip o z) s p := by
  simp only [ext_cast, ext_update]; rfl

theorem mix_core (O : Oracle) (L : List (StoqGate N)) (o : Fin N) (init : Bits N → ℂ)
    (init' : Bits (N + 2) → ℂ) (hi : ∀ z s p, init' (ext z s p) = init z / 2)
    (hn : ∑ z, ‖init z‖ ^ 2 = 1) :
    (∑ y, ‖init' ((L.map embG ++ fredG o).foldr (fun g z => g.flip O z) y) +
      init' ((L.map embG ++ fredG o).foldr (fun g z => g.flip O z)
        (Function.update y (Fin.castAdd 2 o) (!y (Fin.castAdd 2 o))))‖ ^ 2) / 4 =
    1 / 2 + (∑ z, ‖init (L.foldr (fun g z => g.flip O z) z) +
      init (L.foldr (fun g z => g.flip O z) (Function.update z o (!z o)))‖ ^ 2) / 4 / 2 := by
  set B : Bits N → ℂ := fun z => init (L.foldr (fun g z => g.flip O z) z) with hB
  have hterm : ∀ z s p,
      ‖init' ((L.map embG ++ fredG o).foldr (fun g z => g.flip O z) (ext z s p)) +
        init' ((L.map embG ++ fredG o).foldr (fun g z => g.flip O z)
          (Function.update (ext z s p) (Fin.castAdd 2 o) (!(ext z s p) (Fin.castAdd 2 o))))‖ ^ 2 =
      if s then ‖B (Function.update z o p)‖ ^ 2
      else ‖B z + B (outFlip o z)‖ ^ 2 / 4 := by
    intro z s p
    rw [out_core, bwd_core, bwd_core]
    cases s
    · simp only [Bool.false_eq_true, if_false, hi, hB]
      rw [← add_div, norm_div]
      simp; ring
    · simp only [if_true, hi, update_outFlip, hB]
      rw [← add_div, add_self_div_two]
  rw [← Equiv.sum_comp extE, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [extE, Equiv.coe_fn_mk, hterm, if_true, Bool.false_eq_true, if_false]
  have hsum := sum_update_bool o (fun z => ‖B z‖ ^ 2)
  have h1 : ∑ z, ‖B z‖ ^ 2 = 1 := by
    rw [← hn]
    exact Fintype.sum_equiv (fwdEquiv O L).symm _ _ (fun z => rfl)
  try simp only at hsum
  rw [h1] at hsum
  have e : ∀ z, ‖B (Function.update z o true)‖ ^ 2 + ‖B (Function.update z o false)‖ ^ 2 +
      (‖B z + B (outFlip o z)‖ ^ 2 / 4 + ‖B z + B (outFlip o z)‖ ^ 2 / 4) =
      (‖B (Function.update z o true)‖ ^ 2 + ‖B (Function.update z o false)‖ ^ 2) +
      ‖B z + B (outFlip o z)‖ ^ 2 / 2 := fun z => by ring
  simp only [e, Finset.sum_add_distrib, hsum, ← Finset.sum_div]
  unfold outFlip
  ring

end core

theorem mix_accept {m : ℕ} (C : StoqCircuit m) (O : Oracle) (x : Bits m) (ψ : QState C.witness)
    (hn : ∑ y, ‖C.initial x ψ y‖ ^ 2 = 1) :
    (mixC C).accept O x ψ = 1 / 2 + C.accept O x ψ / 2 := by
  unfold StoqCircuit.accept
  simp only [foldl_apply]
  exact mix_core O C.gates C.output (C.initial x ψ) ((mixC C).initial x ψ) (init_mix C x ψ) hn

end G34

set_option autoImplicit false

namespace G34
open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation
open OAI.RationalHitting.StackLanguage (BitWord Unary Coding)

section sz2
variable (m d e : ℕ)

theorem compG_len' (hed : e ≤ d + 1) : (compG m d e).length ≤ 60 * (m + d + 2) ^ 2 := by
  have hY : ∀ i0, (iterY m d e i0).length ≤ 20 * e + 3 * m + 7 := by
    intro i0; unfold iterY innerY
    simp only [List.length_append, List.length_singleton]
    have := mand_len (dflt m d e) (eqL m d e i0) (wEq m e) (aB m d e)
    have hl : (eqL m d e i0).length = e := by simp [eqL]
    have hi := length_flatMap_le (List.range m) (fun j =>
      [qY m d e i0 j, gToff (dflt m d e) (wEq m e) (wS m e) (wY m j), qY m d e i0 j]) 3
      (fun _ _ => by simp)
    simp only [List.length_range] at hi
    omega
  have hR : ∀ j0, (iterR m d e j0).length ≤ 24 * m + e + 6 := by
    intro j0; unfold iterR kR qR xorXR setJ
    simp only [List.length_append, List.length_reverse, List.length_map, List.length_range]
    have := mand_len (dflt m d e) (zL m (wR m e)) (wEqx m e) (aB m d e)
    have hl : (zL m (wR m e)).length = m := by simp [zL]
    have hs := length_flatMap_le (List.range e) (fun r => if j0.testBit r then
      [gCnot (dflt m d e) (wEqx m e) (wJ m r)] else []) 1 (fun _ _ => by split_ifs <;> simp)
    simp only [List.length_range] at hs
    omega
  unfold compG onesG loopY sameG flG loopR xorXY
  simp only [List.length_append, List.length_map, List.length_range, List.length_singleton]
  have h1 := length_flatMap_le (List.range d) (iterY m d e) _ (fun i0 _ => hY i0)
  have h2 := length_flatMap_le (List.range d) (iterR m d e) _ (fun j0 _ => hR j0)
  have h3 := mand_len (dflt m d e) (zL m (wY m)) (wSm m e) (aB m d e)
  have h4 := mand_len (dflt m d e) [(wV m e, true), (wSm m e, false)] (wFl m e) (aB m d e)
  have hl : (zL m (wY m)).length = m := by simp [zL]
  simp only [List.length_range, List.length_cons, List.length_nil] at h1 h2 h4
  nlinarith

theorem gates_len' (hed : e ≤ d + 1) : (gates m d e).length ≤ 200 * (m + d + 2) ^ 2 := by
  unfold gates
  simp only [List.length_append, List.length_reverse]
  have := compG_len' m d e hed; have := actG_len m d e
  nlinarith

end sz2

theorem accept_gen (m d e : ℕ) (G : SimpleGraph (Fin (2 ^ m))) (π : Equiv.Perm (Fin (2 ^ m)))
    (hdeg : maxDegree G ≤ d) (hde : d ≤ 2 ^ e) (xin : Bits m) (ψ : QState m) (hψ : Normalized ψ) :
    (circE m d e).accept (graphBits d G π) xin ψ =
      1 / 2 + adjExpectation G π ψ / (2 * 2 ^ e) := by
  rw [accept_circ hdeg hde xin ψ hψ, sum_total hdeg hde]
  unfold adjExpectation
  rw [Complex.mul_re]
  simp only [Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
  push_cast
  rw [pow_succ]
  ring

def circF (m d : ℕ) : StoqCircuit m := mixC (circE m d (eD d + 1))

theorem accept_F (m d : ℕ) (G : SimpleGraph (Fin (2 ^ m))) (π : Equiv.Perm (Fin (2 ^ m)))
    (hdeg : maxDegree G ≤ d) (xin : Bits m) (ψ : QState m) (hψ : Normalized ψ) :
    (circF m d).accept (graphBits d G π) xin ψ =
      3 / 4 + adjExpectation G π ψ / (8 * (degreeNormalization d : ℝ)) := by
  unfold circF
  have hde : d ≤ 2 ^ (eD d + 1) :=
    le_trans (le_two_pow_eD d) (Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [mix_accept _ _ _ _ (init_normalized xin ψ hψ), accept_gen m d _ G π hdeg hde xin ψ hψ,
    ← two_pow_eD]
  push_cast
  rw [pow_succ]
  ring

theorem code_mixC {m : ℕ} (C : StoqCircuit m) : (mixC C).code =
    codeNat m ++ codeNat C.witness ++ codeNat C.zeros ++ codeNat (C.plus + 2) ++ codeNat C.output ++
      codeNat (C.gates.length + 3) ++ (C.gates.map StoqGate.code).flatten ++
      codeNat 1 ++ codeNat (m + C.witness + C.zeros + C.plus + 1) ++ codeNat C.output ++
      codeNat 2 ++ codeNat (m + C.witness + C.zeros + C.plus) ++ codeNat C.output ++
      codeNat (m + C.witness + C.zeros + C.plus + 1) ++
      codeNat 1 ++ codeNat (m + C.witness + C.zeros + C.plus + 1) ++ codeNat C.output := by
  have hmap : (C.gates.map embG).map StoqGate.code = C.gates.map StoqGate.code := by
    rw [List.map_map]; congr 1; funext g; exact code_embG g
  unfold StoqCircuit.code
  simp only [mixC, List.map_append, hmap, List.length_append, List.length_map, List.flatten_append]
  generalize (C.gates.map StoqGate.code).flatten = G0
  simp [StoqGate.code, fredG, sW, pW]

theorem code_mixE (m d e : ℕ) : (mixC (circE m d e)).code =
    codeNat m ++ codeNat m ++ codeNat (nZ m d e) ++ codeNat (e + 1 + 2) ++ codeNat (wC m d e) ++
      codeNat ((gatesW m d e).length + 3) ++ (gatesW m d e).flatMap BitWord.val ++
      codeNat 1 ++ codeNat (NN m d e + 1) ++ codeNat (wC m d e) ++
      codeNat 2 ++ codeNat (NN m d e) ++ codeNat (wC m d e) ++ codeNat (NN m d e + 1) ++
      codeNat 1 ++ codeNat (NN m d e + 1) ++ codeNat (wC m d e) := by
  rw [code_mixC]
  have h1 : (circE m d e).gates.map StoqGate.code = (cw (gates m d e)).map BitWord.val := by
    simp only [cw, List.map_map]; rfl
  have h2 : (circE m d e).gates.length = (gatesW m d e).length := by
    rw [← cw_gates]; simp only [cw, List.length_map]; rfl
  rw [h1, h2, cw_gates, ← List.flatMap_def]
  rfl

section
variable {A : Type} [Coding A] {M D E : A → Unary}

theorem P_codeF (hM : PP M) (hD : PP D) (hE : PP E) :
    PP (fun x => (⟨(mixC (circE (M x).val (D x).val (E x).val)).code⟩ : BitWord)) := by
  have hg := P_gatesWE hM hD hE
  have hz := P_add (P_add (P_add (P_mul (P_uc 5) hM) (P_mul (P_uc 2) hE)) hD) (P_uc (A := A) 13)
  have hN := P_NNE hM hD hE
  have hN1 := P_add hN (P_uc (A := A) 1)
  have hC := P_wCE hM hD hE
  have w1 := P_wapp (P_cn hM) (P_cn hM)
  have w2 := P_wapp w1 (P_cn hz)
  have w3 := P_wapp w2 (P_cn (P_add (P_add hE (P_uc 1)) (P_uc 2)))
  have w4 := P_wapp w3 (P_cn hC)
  have w5 := P_wapp w4 (P_cn (P_add (P_len hg) (P_uc 3)))
  have w6 := P_wapp w5 (P_concat hg)
  have w7 := P_wapp w6 (P_cn (P_uc 1))
  have w8 := P_wapp w7 (P_cn hN1)
  have w9 := P_wapp w8 (P_cn hC)
  have w10 := P_wapp w9 (P_cn (P_uc 2))
  have w11 := P_wapp w10 (P_cn hN)
  have w12 := P_wapp w11 (P_cn hC)
  have w13 := P_wapp w12 (P_cn hN1)
  have w14 := P_wapp w13 (P_cn (P_uc 1))
  have w15 := P_wapp w14 (P_cn hN1)
  have w16 := P_wapp w15 (P_cn hC)
  have h := w16
  exact h.of_eq (fun x => by rw [code_mixE]; rfl)

end

theorem uniform_F (p : Polynomial ℕ) : UniformStoq (fun m => circF m (p.eval m)) := by
  let f : Str → Str := fun s => (circF (s.count true) (p.eval (s.count true))).code
  have hM : PP (fun w : BitWord => (⟨w.val.count true⟩ : Unary)) := P_countTrue
  have hD : PP (fun w : BitWord => (⟨p.eval (w.val.count true)⟩ : Unary)) :=
    ((P_peval p).comp P_countTrue).of_eq (fun _ => rfl)
  have hE := P_add (P_eD hD) (P_uc (A := BitWord) 1)
  have hP : OAI.RationalHitting.StackLanguage.Poly (fun w : BitWord => (⟨f w.val⟩ : BitWord)) :=
    (P_codeF hM hD hE).of_eq (fun _ => rfl)
  obtain ⟨Mo, q, h⟩ := SignFreeOracle.OTMKit.otm_of_poly f hP
  refine ⟨Mo, q, fun m => ?_⟩
  obtain ⟨h1, h2⟩ := h (fun _ => false) (List.replicate m true)
  rw [List.length_replicate] at h1 h2
  refine ⟨h1, ?_⟩
  rw [h2]
  show (circF ((List.replicate m true).count true) (p.eval ((List.replicate m true).count true))).code = _
  rw [List.count_replicate_self]

end G34

set_option autoImplicit false

namespace G34
open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation
open OAI.RationalHitting.StackLanguage (BitWord Unary Coding)

theorem degN_le (d : ℕ) : degreeNormalization d ≤ 2 * d + 1 := by
  unfold degreeNormalization
  split_ifs with h
  · omega
  · have := Nat.log2_self_le (n := d - 1) (by omega)
    rw [pow_succ]; omega

theorem degN_pos (d : ℕ) : 0 < degreeNormalization d := by
  rw [← two_pow_eD]; positivity

theorem circF_len (m d : ℕ) : (circF m d).gates.length = (gates m d (eD d + 1)).length + 3 := by
  show (List.map embG (gates m d (eD d + 1)) ++ fredG (dflt m d (eD d + 1))).length = _
  rw [List.length_append, List.length_map]; rfl

theorem clamp_gap (u v : ℝ) (h : v ≤ u) :
    min (u - v) (1 / 2) ≤ clampR u (-1 / 2) (3 / 2) - clampR v (-1) 1 := by
  unfold clampR
  have hm1 := min_le_left (u - v) (1 / 2)
  have hm2 := min_le_right (u - v) (1 / 2)
  generalize min (u - v) (1 / 2) = M at *
  simp only [max_def, min_def]
  split_ifs <;> linarith

end G34

open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation G34
open OAI.RationalHitting.StackLanguage (BitWord Unary Coding)

theorem solution (P : GPEParameters) : GPEInStoqMA P := by
  set dB := P.degreeBound with hdB
  let Ef : ℕ → ℕ := fun m => eD (dB.eval m)
  have hEf : PP (fun n : Unary => (⟨Ef n.val⟩ : Unary)) := (P_eD (P_peval dB)).of_eq (fun _ => rfl)
  have ha := effThr_post P.a P.aEfficient Ef hEf (-1) 3 (by norm_num) (by norm_num) (by norm_num)
  have hb := effThr_post P.b P.bEfficient Ef hEf (-2) 2 (by norm_num) (by norm_num) (by norm_num)
  have hD : ∀ m, (2 : ℝ) ^ (Ef m) = (degreeNormalization (dB.eval m) : ℝ) := by
    intro m; rw [← two_pow_eD]; push_cast; rfl
  refine ⟨fun m => circF m (dB.eval m), _, _, 16 * P.gap * (2 * dB + 1),
    200 * (Polynomial.X + dB + 2) ^ 2 + 7 * Polynomial.X + 4 * dB + 30, uniform_F dB, ha, hb,
    fun m => ?_, fun m G π hdeg => ?_⟩
  · simp only [hD]
    rw [show (16 * P.gap * (2 * dB + 1)).eval m = 16 * P.gap.eval m * (2 * dB.eval m + 1) by
      simp [Polynomial.eval_mul, Polynomial.eval_add]]
    have hg0 := P.gapPositive m
    have hsep := P.separated m
    set g : ℕ := P.gap.eval m with hg
    set dm : ℕ := dB.eval m with hdm
    set D : ℝ := (degreeNormalization dm : ℝ) with hDdef
    have hD0 : (0 : ℝ) < D := by rw [hDdef]; exact_mod_cast degN_pos _
    have hD1 : D ≤ 2 * (dm : ℝ) + 1 := by rw [hDdef]; exact_mod_cast degN_le _
    have hD1' : (1 : ℝ) ≤ D := by rw [hDdef]; exact_mod_cast degN_pos _
    have hgR : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg0
    have hgapE : (((16 * g * (2 * dm + 1) : ℕ)) : ℝ) = 16 * (g : ℝ) * (2 * (dm : ℝ) + 1) := by
      push_cast; ring

    have hcg := clamp_gap (P.a m / D) (P.b m / D) (by
      apply div_le_div_of_nonneg_right _ hD0.le
      have : (0 : ℝ) < (g : ℝ)⁻¹ := by positivity
      linarith)
    have huv : 1 / ((g : ℝ) * D) ≤ P.a m / D - P.b m / D := by
      rw [← sub_div, div_le_div_iff₀ (by positivity) hD0]
      have := mul_le_mul_of_nonneg_right hsep (by positivity : (0 : ℝ) ≤ (g : ℝ))
      rw [inv_mul_cancel₀ (by positivity)] at this
      nlinarith
    have hsmall : 1 / (2 * ((g : ℝ) * D)) ≤ min (P.a m / D - P.b m / D) (1 / 2) := by
      apply le_min
      · have : 1 / (2 * ((g : ℝ) * D)) ≤ 1 / ((g : ℝ) * D) := by
          apply div_le_div_of_nonneg_left (by norm_num) (by positivity); nlinarith [mul_pos (by positivity : (0:ℝ) < (g : ℝ)) hD0]
        linarith
      · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hgapR : (((16 * g * (2 * dm + 1) : ℕ)) : ℝ)⁻¹ ≤ 1 / (16 * ((g : ℝ) * D)) := by
      rw [hgapE, inv_eq_one_div]
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      nlinarith
    have hlo : ∀ x : ℝ, (-1 : ℝ) ≤ clampR x (-1) 1 := fun x => le_max_left _ _
    have hhi : ∀ x : ℝ, clampR x (-1 / 2) (3 / 2) ≤ 3 / 2 := fun x =>
      max_le (by norm_num) (min_le_right _ _)
    have key : (((16 * g * (2 * dm + 1) : ℕ)) : ℝ)⁻¹ ≤
        (3 / 4 + clampR (P.a m / D) (((-1 : ℤ) : ℝ) / 2) (((3 : ℤ) : ℝ) / 2) / 8) -
        (3 / 4 + clampR (P.b m / D) (((-2 : ℤ) : ℝ) / 2) (((2 : ℤ) : ℝ) / 2) / 8) := by
      have e1 : (((-1 : ℤ) : ℝ) / 2) = -1 / 2 := by norm_num
      have e2 : (((3 : ℤ) : ℝ) / 2) = 3 / 2 := by norm_num
      have e3 : (((-2 : ℤ) : ℝ) / 2) = -1 := by norm_num
      have e4 : (((2 : ℤ) : ℝ) / 2) = 1 := by norm_num
      rw [e1, e2, e3, e4]
      have : 1 / (16 * ((g : ℝ) * D)) = (1 / (2 * ((g : ℝ) * D))) / 8 := by
        field_simp; ring
      linarith
    have hpos : (0 : ℝ) < (((16 * g * (2 * dm + 1) : ℕ)) : ℝ)⁻¹ := by
      rw [hgapE]; positivity
    refine ⟨?_, ?_, ?_, ?_, key, ?_, ?_⟩
    · exact Nat.mul_pos (Nat.mul_pos (by norm_num) hg0) (by omega)
    · have := hlo (P.b m / D)
      have e3 : (((-2 : ℤ) : ℝ) / 2) = -1 := by norm_num
      have e4 : (((2 : ℤ) : ℝ) / 2) = 1 := by norm_num
      rw [e3, e4]; linarith
    · linarith
    · have := hhi (P.a m / D)
      have e1 : (((-1 : ℤ) : ℝ) / 2) = -1 / 2 := by norm_num
      have e2 : (((3 : ℤ) : ℝ) / 2) = 3 / 2 := by norm_num
      rw [e1, e2]; linarith
    · have he := eD_le dm
      simp only [circF, mixC, circE, nZ, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_natCast]
      nlinarith
    · have he := eD_le dm
      have hl := gates_len' m dm (eD dm + 1) (by omega)
      rw [circF_len]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_ofNat]
      rw [← hdm]
      nlinarith
  · set D : ℝ := (degreeNormalization (dB.eval m) : ℝ) with hDdef
    have hD0 : (0 : ℝ) < D := by rw [hDdef]; exact_mod_cast degN_pos _
    simp only [hD]
    refine ⟨fun hya => ?_, fun hnb ψ hψ => ?_⟩
    · obtain ⟨ψ, hψ, he⟩ := exists_psi_perron G π
      refine ⟨ψ, hψ, ?_⟩
      rw [accept_F m (dB.eval m) G π hdeg _ ψ hψ, he]
      have hp0 := perron_nonneg G π
      have e1 : (((-1 : ℤ) : ℝ) / 2) = -1 / 2 := by norm_num
      have e2 : (((3 : ℤ) : ℝ) / 2) = 3 / 2 := by norm_num
      rw [e1, e2]
      have hc : clampR (P.a m / D) (-1 / 2) (3 / 2) ≤ perron G / D := by
        apply max_le
        · have : 0 ≤ perron G / D := div_nonneg hp0 hD0.le
          linarith
        · exact le_trans (min_le_left _ _) (div_le_div_of_nonneg_right hya hD0.le)
      have : perron G / (8 * D) = perron G / D / 8 := by rw [div_div, mul_comm]
      rw [← hDdef, this]; linarith
    · rw [accept_F m (dB.eval m) G π hdeg _ ψ hψ]
      have hle := adjExp_le_perron G π ψ hψ
      have hpD := perron_le_D m (dB.eval m) G π hdeg
      have e3 : (((-2 : ℤ) : ℝ) / 2) = -1 := by norm_num
      have e4 : (((2 : ℤ) : ℝ) / 2) = 1 := by norm_num
      rw [e3, e4]
      have hc : adjExpectation G π ψ / D ≤ clampR (P.b m / D) (-1) 1 := by
        apply le_max_of_le_right
        apply le_min
        · exact div_le_div_of_nonneg_right (le_trans hle hnb) hD0.le
        · rw [div_le_one hD0]; rw [hDdef]; linarith
      have : adjExpectation G π ψ / (8 * D) = adjExpectation G π ψ / D / 8 := by rw [div_div, mul_comm]
      rw [← hDdef, this]; linarith

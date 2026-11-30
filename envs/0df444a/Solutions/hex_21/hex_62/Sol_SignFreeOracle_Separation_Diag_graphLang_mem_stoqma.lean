-- Prove2me | solution 1 for SignFreeOracle.Separation.Diag.graphLang_mem_stoqma
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:32:35.026844+00:00
-- url     : https://prove2.me/submissions/30dc35fd-12e9-43ca-b1d8-e03105326128

import Definitions.hex_23.hex_d0.Def_OAIQWRHT004
import Definitions.hex_03.hex_5e.Def_SignFreeOracle_Separation_Diag
import Definitions.hex_0f.hex_d7.Def_SignFreeOracle_Separation_StoqMA
import Theorems.hex_c6.hex_bc.Thm_SignFreeOracle_OTMKit_efficientThreshold_dyadic
import Theorems.hex_64.hex_73.Thm_SignFreeOracle_OTMKit_otm_of_poly_unary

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

namespace GST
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

end GST

set_option autoImplicit false

namespace GST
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

end GST

set_option autoImplicit false

namespace GST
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

section circuit
variable (n M e : ℕ)

def iX (k : ℕ) : ℕ := n + k
def ib : ℕ := n + M
def iA (k : ℕ) : ℕ := n + M + 1 + k
def iT (s : ℕ) : ℕ := n + 2 * M + e + 2 + s
def iO (k : ℕ) : ℕ := n + 2 * M + e + 5 + k
def ic : ℕ := n + 4 * M + 3 * e + 5
def iI (k : ℕ) : ℕ := n + 4 * M + 3 * e + 6 + k
def iD (k : ℕ) : ℕ := if k < M then n + k else n + 4 * M + 3 * e + 6 + (k - M)
def NN : ℕ := n + M + (3 * (M + e) + 5) + (e + 1)

def addr (j : ℕ) : List ℕ :=
  (List.range M).map (iO n M e) ++ [iT n M e 0] ++
  (List.range e).map (fun k => iO n M e (M + k)) ++ [iT n M e 1] ++
  (List.range (M + e)).map (iD n M e) ++
  (List.range j).map (fun k => iO n M e (M + e + k)) ++ [iT n M e 2]

theorem ic_lt : ic n M e < NN n M e := by unfold ic NN; omega

def dflt : Fin (NN n M e) := ⟨ic n M e, ic_lt n M e⟩

def onesG : List (StoqGate (NN n M e)) :=
  (List.range (2 * (M + e))).map (fun k => gX (dflt n M e) (iO n M e k))

def qG : List (StoqGate (NN n M e)) :=
  (List.range (M + e + 1)).map (fun j => gQuery (dflt n M e) (addr n M e j) (iA n M j))

def tdG : List (StoqGate (NN n M e)) :=
  (List.range (M + e)).map (fun k => gToff (dflt n M e) (ic n M e) (iA n M k) (iD n M e k))

def taG : List (StoqGate (NN n M e)) :=
  (List.range (M + e)).map (fun k => gToff (dflt n M e) (ic n M e) (iD n M e k) (iA n M k))

def swG : List (StoqGate (NN n M e)) :=
  tdG n M e ++ taG n M e ++ tdG n M e ++
  [gToff (dflt n M e) (ic n M e) (iA n M (M + e)) (ib n M)]

def gates : List (StoqGate (NN n M e)) :=
  onesG n M e ++ qG n M e ++ swG n M e ++ qG n M e ++ onesG n M e

def circ : StoqCircuit n where
  witness := M
  zeros := 3 * (M + e) + 5
  plus := e + 1
  output := dflt n M e
  gates := gates n M e

theorem iD_lt (k : ℕ) (hk : k < M + e) : iD n M e k < NN n M e := by
  unfold iD NN; split_ifs <;> omega

theorem iD_ge (k : ℕ) (hk : k < M + e) : n ≤ iD n M e k := by
  unfold iD; split_ifs <;> omega

theorem iD_cases (k : ℕ) (hk : k < M + e) :
    (k < M ∧ iD n M e k = n + k) ∨ (M ≤ k ∧ iD n M e k = n + 4 * M + 3 * e + 6 + (k - M)) := by
  unfold iD; split_ifs with h
  · left; exact ⟨h, rfl⟩
  · right; exact ⟨by omega, rfl⟩

theorem iD_inj (a b : ℕ) (ha : a < M + e) (hb : b < M + e) (h : iD n M e a = iD n M e b) :
    a = b := by
  rcases iD_cases n M e a ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  rcases iD_cases n M e b hb with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega

theorem mem_addr (j i : ℕ) (hi : i ∈ addr n M e j) :
    (n + 2 * M + e + 2 ≤ i ∧ i < n + 2 * M + e + 5 + (M + e + j)) ∨
      ∃ k < M + e, i = iD n M e k := by
  simp only [addr, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hi
  unfold iO iT at hi
  rcases hi with ((((((⟨k, hk, rfl⟩ | rfl) | ⟨k, hk, rfl⟩) | rfl) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | rfl)
  all_goals first
    | (left; omega)
    | (right; exact ⟨k, hk, rfl⟩)

theorem addr_lt (j : ℕ) (hj : j ≤ M + e) : ∀ i ∈ addr n M e j, i < NN n M e := by
  intro i hi
  rcases mem_addr n M e j i hi with h | ⟨k, hk, rfl⟩
  · unfold NN; omega
  · exact iD_lt n M e k hk

theorem iA_not_mem_addr (j j' : ℕ) (hj' : j' ≤ M + e) : iA n M j' ∉ addr n M e j := by
  intro hi
  rcases mem_addr n M e j _ hi with h | ⟨k, hk, h⟩
  · unfold iA at h; omega
  · rcases iD_cases n M e k hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> unfold iA at h <;> omega

theorem addr_nodup (j : ℕ) (hj : j ≤ M + e) : (addr n M e j).Nodup := by
  have hD := nd_map_range (M + e) (iD n M e) (fun a ha b hb h => iD_inj n M e a b ha hb h)
  simp only [addr, List.nodup_append, List.mem_append, List.mem_map, List.mem_range,
    List.mem_singleton, List.nodup_cons, List.not_mem_nil, List.nodup_nil, not_false_eq_true,
    and_true, hD]
  unfold iO iT
  simp only [or_imp, forall_and, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    forall_eq, true_and]
  and_intros
  all_goals try first
    | exact nd_map_range _ _ (by intro a _ b _ h; omega)
    | (intros; omega)
    | (intro x hx y hy; rcases iD_cases n M e y hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
    | (intro x hx y hy; rcases iD_cases n M e x hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
    | (intro y hy; rcases iD_cases n M e y hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
    | (intro y hy x hx; rcases iD_cases n M e y hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
  done

end circuit
end GST

set_option autoImplicit false

namespace GST
open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation

theorem foldl_nop_map {α : Type} {N : ℕ} (O : Oracle) (L : List α) (B : α → StoqGate N)
    (t : α → ℕ) (v : α → (ℕ → Bool) → Bool)
    (h : ∀ a ∈ L, ∀ g, nop O (B a) g = Function.update g (t a) (v a g)) (f : ℕ → Bool) :
    (L.map B).foldl (fun g a => nop O a g) f =
      L.foldl (fun g a => Function.update g (t a) (v a g)) f := by
  rw [List.foldl_map]; exact List.foldl_ext _ _ _ (fun g a ha => h a ha g)

section
variable (n M e : ℕ) (O : Oracle)

def onesF (g : ℕ → Bool) : ℕ → Bool := fun i =>
  if iO n M e 0 ≤ i ∧ i < iO n M e 0 + 2 * (M + e) then !g i else g i

theorem ones_eq (g : ℕ → Bool) :
    (onesG n M e).foldl (fun g a => nop O a g) g = onesF n M e g := by
  unfold onesG
  rw [foldl_nop_map O _ _ (iO n M e) (fun k g => !g (iO n M e k))
    (by intro k hk g; rw [nop_gX]; simp only [List.mem_range] at hk; unfold iO NN; omega)]
  apply foldl_par
  · exact nd_map_range _ _ (by intro a _ b _ h; unfold iO at h; omega)
  · intro a _ b _ hab g x; rw [Function.update_of_ne hab]
  · intro k hk; simp only [List.mem_range] at hk; unfold onesF iO; rw [if_pos (by omega)]
  · intro i hi; unfold onesF; rw [if_neg]
    intro ⟨h1, h2⟩
    exact hi (i - iO n M e 0) (by simp only [List.mem_range]; unfold iO at *; omega)
      (by unfold iO at *; omega)

def qF (g : ℕ → Bool) : ℕ → Bool := fun i =>
  if iA n M 0 ≤ i ∧ i < iA n M 0 + (M + e + 1) then
    xor (g i) (O ((addr n M e (i - iA n M 0)).map g)) else g i

theorem q_eq (g : ℕ → Bool) :
    (qG n M e).foldl (fun g a => nop O a g) g = qF n M e O g := by
  unfold qG
  rw [foldl_nop_map O _ _ (iA n M) (fun j g => xor (g (iA n M j)) (O ((addr n M e j).map g)))
    (by
      intro j hj g; simp only [List.mem_range] at hj
      rw [nop_gQuery]
      · exact addr_lt n M e j (by omega)
      · unfold iA NN; omega
      · exact addr_nodup n M e j (by omega)
      · exact iA_not_mem_addr n M e j j (by omega))]
  apply foldl_par
  · exact nd_map_range _ _ (by intro a _ b _ h; unfold iA at h; omega)
  · intro a ha b hb hab g x
    simp only [List.mem_range] at ha hb
    rw [Function.update_of_ne hab]
    congr 2
    apply List.map_congr_left
    intro i hi
    rw [Function.update_of_ne]
    rintro rfl
    exact iA_not_mem_addr n M e a b (by omega) hi
  · intro k hk; simp only [List.mem_range] at hk; unfold qF; rw [if_pos (by unfold iA; omega)]
    congr 4; unfold iA; omega
  · intro i hi; unfold qF; rw [if_neg]
    intro ⟨h1, h2⟩
    exact hi (i - iA n M 0) (by simp only [List.mem_range]; unfold iA at *; omega)
      (by unfold iA at *; omega)

def invD (i : ℕ) : ℕ := if i < n + M then i - n else M + (i - iI n M e 0)

def isD (i : ℕ) : Prop := n ≤ i ∧ invD n M e i < M + e ∧ iD n M e (invD n M e i) = i

instance (i : ℕ) : Decidable (isD n M e i) := by unfold isD; infer_instance

theorem invD_iD (k : ℕ) (hk : k < M + e) : invD n M e (iD n M e k) = k := by
  unfold invD
  rcases iD_cases n M e k hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2] <;> unfold iI <;>
    split_ifs <;> omega

theorem isD_iD (k : ℕ) (hk : k < M + e) : isD n M e (iD n M e k) := by
  refine ⟨iD_ge n M e k hk, ?_, ?_⟩ <;> rw [invD_iD n M e k hk]; exact hk

theorem isD_elim (i : ℕ) (h : isD n M e i) : ∃ k < M + e, i = iD n M e k :=
  ⟨invD n M e i, h.2.1, h.2.2.symm⟩

theorem not_isD (i : ℕ) (h : ∀ k < M + e, iD n M e k ≠ i) : ¬ isD n M e i := by
  intro hi; obtain ⟨k, hk, rfl⟩ := isD_elim n M e i hi; exact h k hk rfl

theorem iD_ne_ic (k : ℕ) (hk : k < M + e) : iD n M e k ≠ ic n M e := by
  rcases iD_cases n M e k hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2] <;> unfold ic <;> omega

theorem iD_ne_iA (k j : ℕ) (hk : k < M + e) (hj : j ≤ M + e) : iD n M e k ≠ iA n M j := by
  rcases iD_cases n M e k hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2] <;> unfold iA <;> omega

def tdF (g : ℕ → Bool) : ℕ → Bool := fun i =>
  if isD n M e i then xor (g i) (g (ic n M e) && g (iA n M (invD n M e i))) else g i

theorem td_eq (g : ℕ → Bool) :
    (tdG n M e).foldl (fun g a => nop O a g) g = tdF n M e g := by
  unfold tdG
  rw [foldl_nop_map O _ _ (iD n M e)
    (fun k g => xor (g (iD n M e k)) (g (ic n M e) && g (iA n M k)))
    (by
      intro k hk g; simp only [List.mem_range] at hk
      rw [nop_gToff]
      · exact ic_lt n M e
      · unfold iA NN; omega
      · exact iD_lt n M e k hk
      · unfold ic iA; omega
      · exact (iD_ne_ic n M e k hk).symm
      · exact (iD_ne_iA n M e k k hk (by omega)).symm)]
  apply foldl_par
  · exact nd_map_range _ _ (fun a ha b hb h => iD_inj n M e a b ha hb h)
  · intro a ha b hb hab g x
    simp only [List.mem_range] at ha hb
    rw [Function.update_of_ne hab, Function.update_of_ne (iD_ne_ic n M e b hb).symm,
      Function.update_of_ne (iD_ne_iA n M e b a hb (by omega)).symm]
  · intro k hk; simp only [List.mem_range] at hk; unfold tdF
    rw [if_pos (isD_iD n M e k hk), invD_iD n M e k hk]
  · intro i hi; unfold tdF; rw [if_neg]
    exact not_isD n M e i (fun k hk => hi k (by simpa using hk))

def taF (g : ℕ → Bool) : ℕ → Bool := fun i =>
  if iA n M 0 ≤ i ∧ i < iA n M 0 + (M + e) then
    xor (g i) (g (ic n M e) && g (iD n M e (i - iA n M 0))) else g i

theorem ta_eq (g : ℕ → Bool) :
    (taG n M e).foldl (fun g a => nop O a g) g = taF n M e g := by
  unfold taG
  rw [foldl_nop_map O _ _ (iA n M)
    (fun k g => xor (g (iA n M k)) (g (ic n M e) && g (iD n M e k)))
    (by
      intro k hk g; simp only [List.mem_range] at hk
      rw [nop_gToff]
      · exact ic_lt n M e
      · exact iD_lt n M e k hk
      · unfold iA NN; omega
      · exact (iD_ne_ic n M e k hk).symm
      · unfold ic iA; omega
      · exact iD_ne_iA n M e k k hk (by omega))]
  apply foldl_par
  · exact nd_map_range _ _ (by intro a _ b _ h; unfold iA at h; omega)
  · intro a ha b hb hab g x
    simp only [List.mem_range] at ha hb
    rw [Function.update_of_ne hab, Function.update_of_ne (by unfold ic iA; omega),
      Function.update_of_ne (iD_ne_iA n M e a b ha (by omega))]
  · intro k hk; simp only [List.mem_range] at hk; unfold taF
    rw [if_pos (by unfold iA; omega), show iA n M k - iA n M 0 = k by unfold iA; omega]
  · intro i hi; unfold taF; rw [if_neg]
    intro ⟨h1, h2⟩
    exact hi (i - iA n M 0) (by simp only [List.mem_range]; unfold iA at *; omega)
      (by unfold iA at *; omega)

def btF (g : ℕ → Bool) : ℕ → Bool :=
  Function.update g (ib n M) (xor (g (ib n M)) (g (ic n M e) && g (iA n M (M + e))))

def Pview (f : ℕ → Bool) : ℕ → Bool := (gates n M e).foldl (fun g a => nop O a g) f

theorem Pview_eq (f : ℕ → Bool) :
    Pview n M e O f = onesF n M e (qF n M e O (btF n M e (tdF n M e (taF n M e (tdF n M e
      (qF n M e O (onesF n M e f))))))) := by
  unfold Pview gates swG
  simp only [List.foldl_append, ones_eq, q_eq, td_eq, ta_eq, List.foldl_cons, List.foldl_nil]
  congr 2
  unfold btF
  rw [nop_gToff]
  · exact ic_lt n M e
  · unfold iA NN; omega
  · unfold ib NN; omega
  · unfold ic iA; omega
  · unfold ic ib; omega
  · unfold iA ib; omega

end
end GST

set_option autoImplicit false

namespace GST
open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation

section
variable (n M e : ℕ) (O : Oracle)

def oStr (ds : List Bool) (j : ℕ) : List Bool :=
  List.replicate M true ++ [false] ++ List.replicate e true ++ [false] ++ ds ++
    List.replicate j true ++ [false]

def dsOf (f : ℕ → Bool) : List Bool := (List.range (M + e)).map (fun k => f (iD n M e k))

def Clean (f : ℕ → Bool) : Prop :=
  (∀ j ≤ M + e, f (iA n M j) = false) ∧ (∀ s < 3, f (iT n M e s) = false) ∧
    (∀ k < 2 * (M + e), f (iO n M e k) = false)

def Uview (Wb : List Bool → ℕ → Bool) (f : ℕ → Bool) : ℕ → Bool := fun i =>
  if isD n M e i then Wb (dsOf n M e f) (invD n M e i)
  else if i = ib n M then xor (f (ib n M)) (Wb (dsOf n M e f) (M + e)) else f i

theorem map_const_range (K : ℕ) (φ : ℕ → ℕ) (g : ℕ → Bool) (b : Bool)
    (h : ∀ k < K, g (φ k) = b) : (List.range K).map (fun k => g (φ k)) = List.replicate K b := by
  rw [List.eq_replicate_iff]
  refine ⟨by simp, ?_⟩
  intro x hx
  simp only [List.mem_map, List.mem_range] at hx
  obtain ⟨k, hk, rfl⟩ := hx
  exact h k hk

theorem addr_map (g : ℕ → Bool) (hO1 : ∀ k < 2 * (M + e), g (iO n M e k) = true)
    (hT : ∀ s < 3, g (iT n M e s) = false) (j : ℕ) (hj : j ≤ M + e) :
    (addr n M e j).map g = oStr M e (dsOf n M e g) j := by
  unfold addr oStr dsOf
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, Function.comp_def]
  rw [map_const_range M (iO n M e) g true (fun k hk => hO1 k (by omega)),
    map_const_range e (fun k => iO n M e (M + k)) g true (fun k hk => hO1 _ (by omega)),
    map_const_range j (fun k => iO n M e (M + e + k)) g true (fun k hk => hO1 _ (by omega)),
    hT 0 (by omega), hT 1 (by omega), hT 2 (by omega)]

theorem iD_notO (k : ℕ) (hk : k < M + e) :
    ¬ (iO n M e 0 ≤ iD n M e k ∧ iD n M e k < iO n M e 0 + 2 * (M + e)) := by
  rcases iD_cases n M e k hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2] <;> unfold iO <;> omega

theorem iD_notA (k : ℕ) (hk : k < M + e) (K : ℕ) (hK : K ≤ M + e + 1) :
    ¬ (iA n M 0 ≤ iD n M e k ∧ iD n M e k < iA n M 0 + K) := by
  rcases iD_cases n M e k hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2] <;> unfold iA <;> omega

theorem iD_ne_ib (k : ℕ) (hk : k < M + e) : iD n M e k ≠ ib n M := by
  rcases iD_cases n M e k hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2] <;> unfold ib <;> omega

theorem onesF_O (g : ℕ → Bool) (k : ℕ) (hk : k < 2 * (M + e)) :
    onesF n M e g (iO n M e k) = !g (iO n M e k) := by
  unfold onesF; rw [if_pos (by unfold iO; omega)]

theorem onesF_out (g : ℕ → Bool) (i : ℕ) (hi : ¬ (iO n M e 0 ≤ i ∧ i < iO n M e 0 + 2 * (M + e))) :
    onesF n M e g i = g i := by unfold onesF; rw [if_neg hi]

theorem qF_A (g : ℕ → Bool) (j : ℕ) (hj : j ≤ M + e) :
    qF n M e O g (iA n M j) = xor (g (iA n M j)) (O ((addr n M e j).map g)) := by
  unfold qF; rw [if_pos (by unfold iA; omega), show iA n M j - iA n M 0 = j by unfold iA; omega]

theorem qF_out (g : ℕ → Bool) (i : ℕ) (hi : ¬ (iA n M 0 ≤ i ∧ i < iA n M 0 + (M + e + 1))) :
    qF n M e O g i = g i := by unfold qF; rw [if_neg hi]

theorem tdF_D (g : ℕ → Bool) (k : ℕ) (hk : k < M + e) :
    tdF n M e g (iD n M e k) = xor (g (iD n M e k)) (g (ic n M e) && g (iA n M k)) := by
  unfold tdF; rw [if_pos (isD_iD n M e k hk), invD_iD n M e k hk]

theorem tdF_out (g : ℕ → Bool) (i : ℕ) (hi : ¬ isD n M e i) : tdF n M e g i = g i := by
  unfold tdF; rw [if_neg hi]

theorem taF_A (g : ℕ → Bool) (k : ℕ) (hk : k < M + e) :
    taF n M e g (iA n M k) = xor (g (iA n M k)) (g (ic n M e) && g (iD n M e k)) := by
  unfold taF; rw [if_pos (by unfold iA; omega), show iA n M k - iA n M 0 = k by unfold iA; omega]

theorem taF_out (g : ℕ → Bool) (i : ℕ) (hi : ¬ (iA n M 0 ≤ i ∧ i < iA n M 0 + (M + e))) :
    taF n M e g i = g i := by unfold taF; rw [if_neg hi]

theorem btF_b (g : ℕ → Bool) :
    btF n M e g (ib n M) = xor (g (ib n M)) (g (ic n M e) && g (iA n M (M + e))) := by
  unfold btF; rw [Function.update_self]

theorem btF_out (g : ℕ → Bool) (i : ℕ) (hi : i ≠ ib n M) : btF n M e g i = g i := by
  unfold btF; rw [Function.update_of_ne hi]

theorem dsOf_length (f : ℕ → Bool) : (dsOf n M e f).length = M + e := by simp [dsOf]

theorem dsOf_getD (f : ℕ → Bool) (j : ℕ) (hj : j < M + e) :
    (dsOf n M e f).getD j false = f (iD n M e j) := by
  simp [dsOf, List.getD_eq_getElem?_getD, hj]

theorem dsOf_congr (f g : ℕ → Bool) (h : ∀ k < M + e, f (iD n M e k) = g (iD n M e k)) :
    dsOf n M e f = dsOf n M e g := by
  unfold dsOf; apply List.map_congr_left; intro k hk; simp only [List.mem_range] at hk; exact h k hk

theorem ic_notO : ¬ (iO n M e 0 ≤ ic n M e ∧ ic n M e < iO n M e 0 + 2 * (M + e)) := by
  unfold iO ic; omega
theorem ic_notA (K : ℕ) (hK : K ≤ M + e + 1) : ¬ (iA n M 0 ≤ ic n M e ∧ ic n M e < iA n M 0 + K) := by
  unfold iA ic; omega
theorem ic_notD : ¬ isD n M e (ic n M e) := not_isD n M e _ (fun k hk => iD_ne_ic n M e k hk)
theorem ic_ne_ib : ic n M e ≠ ib n M := by unfold ic ib; omega

theorem Pview_clean (Wb : List Bool → ℕ → Bool)
    (hO : ∀ ds : List Bool, ds.length = M + e → ∀ j ≤ M + e, O (oStr M e ds j) = Wb ds j)
    (hW : ∀ ds : List Bool, ds.length = M + e → ∀ j ≤ M + e,
      Wb ((List.range (M + e)).map (Wb ds)) j = (ds ++ [Wb ds (M + e)]).getD j false)
    (f : ℕ → Bool) (hf : Clean n M e f) :
    Pview n M e O f = if f (ic n M e) then Uview n M e Wb f else f := by
  obtain ⟨hfA, hfT, hfO⟩ := hf
  rw [Pview_eq]
  set c := f (ic n M e) with hc
  set ds := dsOf n M e f with hds
  set s1 := onesF n M e f with hs1
  set s2 := qF n M e O s1 with hs2
  set s3 := tdF n M e s2 with hs3
  set s4 := taF n M e s3 with hs4
  set s5 := tdF n M e s4 with hs5
  set s6 := btF n M e s5 with hs6
  set s7 := qF n M e O s6 with hs7
  have Ab : ∀ j ≤ M + e, iA n M j ≠ ib n M := by intro j hj; unfold iA ib; omega
  have AnotO : ∀ j ≤ M + e, ¬ (iO n M e 0 ≤ iA n M j ∧ iA n M j < iO n M e 0 + 2 * (M + e)) := by
    intro j hj; unfold iA iO; omega
  have AnotD : ∀ j ≤ M + e, ¬ isD n M e (iA n M j) :=
    fun j hj => not_isD n M e _ (fun k hk => iD_ne_iA n M e k j hk hj)
  have TnotO : ∀ s < 3, ¬ (iO n M e 0 ≤ iT n M e s ∧ iT n M e s < iO n M e 0 + 2 * (M + e)) := by
    intro s hs; unfold iT iO; omega
  have TnotA : ∀ s < 3, ¬ (iA n M 0 ≤ iT n M e s ∧ iT n M e s < iA n M 0 + (M + e + 1)) := by
    intro s hs; unfold iT iA; omega
  have TnotD : ∀ s < 3, ¬ isD n M e (iT n M e s) := by
    intro s hs; apply not_isD; intro k hk
    rcases iD_cases n M e k hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2] <;> unfold iT <;> omega
  have Tb : ∀ s < 3, iT n M e s ≠ ib n M := by intro s hs; unfold iT ib; omega
  have OnotA : ∀ k < 2 * (M + e), ¬ (iA n M 0 ≤ iO n M e k ∧ iO n M e k < iA n M 0 + (M + e + 1)) := by
    intro k hk; unfold iO iA; omega
  have OnotD : ∀ k < 2 * (M + e), ¬ isD n M e (iO n M e k) := by
    intro k hk; apply not_isD; intro k' hk'
    rcases iD_cases n M e k' hk' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2] <;> unfold iO <;> omega
  have Ob : ∀ k < 2 * (M + e), iO n M e k ≠ ib n M := by intro k hk; unfold iO ib; omega
  have bnotO : ¬ (iO n M e 0 ≤ ib n M ∧ ib n M < iO n M e 0 + 2 * (M + e)) := by unfold ib iO; omega
  have bnotA : ¬ (iA n M 0 ≤ ib n M ∧ ib n M < iA n M 0 + (M + e + 1)) := by unfold ib iA; omega
  have bnotD : ¬ isD n M e (ib n M) := not_isD n M e _ (fun k hk => iD_ne_ib n M e k hk)

  have c1 : s1 (ic n M e) = c := onesF_out n M e _ _ (ic_notO n M e)
  have c2 : s2 (ic n M e) = c := by rw [hs2, qF_out n M e O _ _ (ic_notA n M e _ le_rfl), c1]
  have c3 : s3 (ic n M e) = c := by rw [hs3, tdF_out n M e _ _ (ic_notD n M e), c2]
  have c4 : s4 (ic n M e) = c := by
    rw [hs4, taF_out n M e _ _ (ic_notA n M e _ (by omega)), c3]

  have h1D : ∀ k < M + e, s1 (iD n M e k) = f (iD n M e k) :=
    fun k hk => onesF_out n M e _ _ (iD_notO n M e k hk)
  have h1O : ∀ k < 2 * (M + e), s1 (iO n M e k) = true := by
    intro k hk; rw [hs1, onesF_O n M e _ k hk, hfO k hk]; rfl
  have h1T : ∀ s < 3, s1 (iT n M e s) = false := by
    intro s hs; rw [hs1, onesF_out n M e _ _ (TnotO s hs), hfT s hs]
  have h1A : ∀ j ≤ M + e, s1 (iA n M j) = false := by
    intro j hj; rw [hs1, onesF_out n M e _ _ (AnotO j hj), hfA j hj]
  have ds1 : dsOf n M e s1 = ds := dsOf_congr n M e _ _ h1D

  have h2A : ∀ j ≤ M + e, s2 (iA n M j) = Wb ds j := by
    intro j hj
    rw [hs2, qF_A n M e O _ j hj, h1A j hj, addr_map n M e s1 h1O h1T j hj, ds1,
      hO ds (dsOf_length n M e f) j hj]
    simp
  have h2D : ∀ k < M + e, s2 (iD n M e k) = f (iD n M e k) := by
    intro k hk; rw [hs2, qF_out n M e O _ _ (iD_notA n M e k hk _ le_rfl), h1D k hk]
  have h2O : ∀ k < 2 * (M + e), s2 (iO n M e k) = true := by
    intro k hk; rw [hs2, qF_out n M e O _ _ (OnotA k hk), h1O k hk]
  have h2T : ∀ s < 3, s2 (iT n M e s) = false := by
    intro s hs; rw [hs2, qF_out n M e O _ _ (TnotA s hs), h1T s hs]
  have h2b : s2 (ib n M) = f (ib n M) := by
    rw [hs2, qF_out n M e O _ _ bnotA, hs1, onesF_out n M e _ _ bnotO]

  have h3D : ∀ k < M + e, s3 (iD n M e k) = xor (f (iD n M e k)) (c && Wb ds k) := by
    intro k hk; rw [hs3, tdF_D n M e _ k hk, h2D k hk, c2, h2A k (by omega)]
  have h3A : ∀ j ≤ M + e, s3 (iA n M j) = Wb ds j := by
    intro j hj; rw [hs3, tdF_out n M e _ _ (AnotD j hj), h2A j hj]

  have h4A : ∀ k < M + e, s4 (iA n M k) = if c then f (iD n M e k) else Wb ds k := by
    intro k hk; rw [hs4, taF_A n M e _ k hk, h3A k (by omega), c3, h3D k hk]
    cases c <;> cases f (iD n M e k) <;> cases Wb ds k <;> rfl
  have h4A' : s4 (iA n M (M + e)) = Wb ds (M + e) := by
    rw [hs4, taF_out n M e _ _ (by unfold iA; omega), h3A _ le_rfl]
  have h4D : ∀ k < M + e, s4 (iD n M e k) = s3 (iD n M e k) :=
    fun k hk => taF_out n M e _ _ (iD_notA n M e k hk _ (by omega))

  have h5D : ∀ k < M + e, s5 (iD n M e k) = if c then Wb ds k else f (iD n M e k) := by
    intro k hk; rw [hs5, tdF_D n M e _ k hk, h4D k hk, c4, h4A k hk, h3D k hk]
    cases c <;> cases f (iD n M e k) <;> cases Wb ds k <;> rfl
  have h5A : ∀ j ≤ M + e, s5 (iA n M j) = s4 (iA n M j) :=
    fun j hj => tdF_out n M e _ _ (AnotD j hj)
  have h5b : s5 (ib n M) = f (ib n M) := by
    rw [hs5, tdF_out n M e _ _ bnotD, hs4, taF_out n M e _ _ (by unfold ib iA; omega), hs3,
      tdF_out n M e _ _ bnotD, h2b]
  have c5 : s5 (ic n M e) = c := by rw [hs5, tdF_out n M e _ _ (ic_notD n M e), c4]

  have h6b : s6 (ib n M) = xor (f (ib n M)) (c && Wb ds (M + e)) := by
    rw [hs6, btF_b, h5b, c5, h5A _ le_rfl, h4A']
  have h6D : ∀ k < M + e, s6 (iD n M e k) = s5 (iD n M e k) :=
    fun k hk => btF_out n M e _ _ (iD_ne_ib n M e k hk)
  have h6A : ∀ j ≤ M + e, s6 (iA n M j) = s4 (iA n M j) := by
    intro j hj; rw [hs6, btF_out n M e _ _ (Ab j hj), h5A j hj]
  have h6O : ∀ k < 2 * (M + e), s6 (iO n M e k) = true := by
    intro k hk
    rw [hs6, btF_out n M e _ _ (Ob k hk), hs5, tdF_out n M e _ _ (OnotD k hk), hs4,
      taF_out n M e _ _ (by unfold iO iA; omega), hs3, tdF_out n M e _ _ (OnotD k hk), h2O k hk]
  have h6T : ∀ s < 3, s6 (iT n M e s) = false := by
    intro s hs
    rw [hs6, btF_out n M e _ _ (Tb s hs), hs5, tdF_out n M e _ _ (TnotD s hs), hs4,
      taF_out n M e _ _ (by unfold iT iA; omega), hs3, tdF_out n M e _ _ (TnotD s hs), h2T s hs]
  have ds6 : dsOf n M e s6 = if c then (List.range (M + e)).map (Wb ds) else ds := by
    rw [dsOf_congr n M e s6 (fun k => if c then Wb ds (invD n M e k) else f k)
      (fun k hk => by rw [h6D k hk, h5D k hk, invD_iD n M e k hk])]
    cases c
    · rfl
    · unfold dsOf; apply List.map_congr_left; intro k hk
      simp only [List.mem_range] at hk; simp [invD_iD n M e k hk]

  have h7A : ∀ j ≤ M + e, s7 (iA n M j) = false := by
    intro j hj
    rw [hs7, qF_A n M e O _ j hj, addr_map n M e s6 h6O h6T j hj,
      hO _ (by rw [ds6]; split_ifs <;> simp [ds, dsOf_length]) j hj, ds6, h6A j hj]
    rcases Nat.lt_or_ge j (M + e) with hj' | hj'
    · rw [h4A j hj']
      cases hcc : c
      · simp
      · simp only [if_true]
        rw [hW ds (dsOf_length n M e f) j hj, List.getD_append _ _ _ _ (by rw [dsOf_length]; exact hj'),
          dsOf_getD n M e f j hj']
        simp
    · have hj2 : j = M + e := by omega
      subst hj2
      rw [h4A']
      cases hcc : c
      · simp
      · simp only [if_true]
        rw [hW ds (dsOf_length n M e f) _ le_rfl, List.getD_append_right _ _ _ _ (by rw [dsOf_length])]
        rw [hds, dsOf_length]; simp

  funext i
  by_cases hD : isD n M e i
  · obtain ⟨k, hk, rfl⟩ := isD_elim n M e i hD
    rw [onesF_out n M e _ _ (iD_notO n M e k hk), hs7,
      qF_out n M e O _ _ (iD_notA n M e k hk _ le_rfl), h6D k hk, h5D k hk]
    cases c
    · rfl
    · simp only [if_true]; unfold Uview; rw [if_pos hD, invD_iD n M e k hk]
  by_cases hb : i = ib n M
  · subst hb
    rw [onesF_out n M e _ _ bnotO, hs7, qF_out n M e O _ _ bnotA, h6b]
    cases c
    · simp
    · simp only [if_true]; unfold Uview; rw [if_neg bnotD, if_pos rfl, Bool.true_and]
  by_cases hA : iA n M 0 ≤ i ∧ i < iA n M 0 + (M + e + 1)
  · obtain ⟨j, hj, rfl⟩ : ∃ j ≤ M + e, i = iA n M j := ⟨i - iA n M 0, by omega, by unfold iA at *; omega⟩
    rw [onesF_out n M e _ _ (AnotO j hj), h7A j hj]
    cases c
    · simp [hfA j hj]
    · simp only [if_true]; unfold Uview; rw [if_neg (AnotD j hj), if_neg (Ab j hj), hfA j hj]
  have hU : (if c then Uview n M e Wb f else f) i = f i := by
    cases c
    · rfl
    · simp only [if_true]; unfold Uview; rw [if_neg hD, if_neg hb]
  rw [hU]
  by_cases hO' : iO n M e 0 ≤ i ∧ i < iO n M e 0 + 2 * (M + e)
  · obtain ⟨k, hk, rfl⟩ : ∃ k < 2 * (M + e), i = iO n M e k :=
      ⟨i - iO n M e 0, by omega, by unfold iO at *; omega⟩
    rw [onesF_O n M e _ k hk, hs7, qF_out n M e O _ _ hA, h6O k hk, hfO k hk]; rfl
  rw [onesF_out n M e _ _ hO', hs7, qF_out n M e O _ _ hA, hs6, btF_out n M e _ _ hb, hs5,
    tdF_out n M e _ _ hD, hs4, taF_out n M e _ _ (by omega), hs3, tdF_out n M e _ _ hD, hs2,
    qF_out n M e O _ _ hA, hs1, onesF_out n M e _ _ hO']

end
end GST

set_option autoImplicit false

namespace GST
open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation

section
variable (n M e : ℕ) (O : Oracle) (Wb : List Bool → ℕ → Bool)

def flipc (f : ℕ → Bool) : ℕ → Bool := Function.update f (ic n M e) (!f (ic n M e))

def sigv (f : ℕ → Bool) : ℕ → Bool := flipc n M e (Uview n M e Wb f)

theorem Uview_iD (f : ℕ → Bool) (k : ℕ) (hk : k < M + e) :
    Uview n M e Wb f (iD n M e k) = Wb (dsOf n M e f) k := by
  unfold Uview; rw [if_pos (isD_iD n M e k hk), invD_iD n M e k hk]

theorem Uview_ib (f : ℕ → Bool) :
    Uview n M e Wb f (ib n M) = xor (f (ib n M)) (Wb (dsOf n M e f) (M + e)) := by
  unfold Uview; rw [if_neg (not_isD n M e _ (fun k hk => iD_ne_ib n M e k hk)), if_pos rfl]

theorem Uview_out (f : ℕ → Bool) (i : ℕ) (hD : ¬ isD n M e i) (hb : i ≠ ib n M) :
    Uview n M e Wb f i = f i := by
  unfold Uview; rw [if_neg hD, if_neg hb]

theorem dsOf_Uview (f : ℕ → Bool) :
    dsOf n M e (Uview n M e Wb f) = (List.range (M + e)).map (Wb (dsOf n M e f)) := by
  unfold dsOf; apply List.map_congr_left; intro k hk
  simp only [List.mem_range] at hk; rw [Uview_iD n M e Wb f k hk]; rfl

theorem Uview_Uview
    (hW : ∀ ds : List Bool, ds.length = M + e → ∀ j ≤ M + e,
      Wb ((List.range (M + e)).map (Wb ds)) j = (ds ++ [Wb ds (M + e)]).getD j false)
    (f : ℕ → Bool) : Uview n M e Wb (Uview n M e Wb f) = f := by
  funext i
  by_cases hD : isD n M e i
  · obtain ⟨k, hk, rfl⟩ := isD_elim n M e i hD
    rw [Uview_iD n M e Wb _ k hk, dsOf_Uview, hW _ (dsOf_length n M e f) k (by omega),
      List.getD_append _ _ _ _ (by rw [dsOf_length]; exact hk), dsOf_getD n M e f k hk]
  by_cases hb : i = ib n M
  · subst hb
    rw [Uview_ib, Uview_ib, dsOf_Uview, hW _ (dsOf_length n M e f) _ le_rfl,
      List.getD_append_right _ _ _ _ (by rw [dsOf_length]), dsOf_length]
    simp
  · rw [Uview_out n M e Wb _ i hD hb, Uview_out n M e Wb _ i hD hb]

theorem dsOf_flipc (f : ℕ → Bool) : dsOf n M e (flipc n M e f) = dsOf n M e f :=
  dsOf_congr n M e _ _ (fun k hk => by unfold flipc; rw [Function.update_of_ne (iD_ne_ic n M e k hk)])

theorem Uview_flipc (f : ℕ → Bool) :
    Uview n M e Wb (flipc n M e f) = flipc n M e (Uview n M e Wb f) := by
  funext i
  have hcD : ¬ isD n M e (ic n M e) := ic_notD n M e
  have hcb : ic n M e ≠ ib n M := ic_ne_ib n M e
  by_cases hD : isD n M e i
  · obtain ⟨k, hk, rfl⟩ := isD_elim n M e i hD
    rw [Uview_iD n M e Wb _ k hk, dsOf_flipc]
    unfold flipc; rw [Function.update_of_ne (iD_ne_ic n M e k hk), Uview_iD n M e Wb _ k hk]
  by_cases hb : i = ib n M
  · subst hb
    rw [Uview_ib, dsOf_flipc]
    unfold flipc
    rw [Function.update_of_ne hcb.symm, Function.update_of_ne hcb.symm, Uview_ib]
  · rw [Uview_out n M e Wb _ i hD hb]
    unfold flipc
    by_cases hc : i = ic n M e
    · subst hc; rw [Function.update_self, Function.update_self, Uview_out n M e Wb _ _ hcD hcb]
    · rw [Function.update_of_ne hc, Function.update_of_ne hc, Uview_out n M e Wb _ i hD hb]

theorem Clean_Uview (f : ℕ → Bool) (hf : Clean n M e f) : Clean n M e (Uview n M e Wb f) := by
  obtain ⟨hA, hT, hO⟩ := hf
  refine ⟨fun j hj => ?_, fun s hs => ?_, fun k hk => ?_⟩
  · rw [Uview_out n M e Wb _ _ (not_isD n M e _ (fun k hk => iD_ne_iA n M e k j hk hj))
      (by unfold iA ib; omega), hA j hj]
  · rw [Uview_out n M e Wb _ _ (not_isD n M e _ (fun k hk => by
      rcases iD_cases n M e k hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2] <;> unfold iT <;> omega))
      (by unfold iT ib; omega), hT s hs]
  · rw [Uview_out n M e Wb _ _ (not_isD n M e _ (fun k' hk' => by
      rcases iD_cases n M e k' hk' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2] <;> unfold iO <;> omega))
      (by unfold iO ib; omega), hO k hk]

theorem Clean_flipc (f : ℕ → Bool) (hf : Clean n M e f) : Clean n M e (flipc n M e f) := by
  obtain ⟨hA, hT, hO⟩ := hf
  unfold flipc
  refine ⟨fun j hj => ?_, fun s hs => ?_, fun k hk => ?_⟩
  · rw [Function.update_of_ne (by unfold iA ic; omega), hA j hj]
  · rw [Function.update_of_ne (by unfold iT ic; omega), hT s hs]
  · rw [Function.update_of_ne (by unfold iO ic; omega), hO k hk]

theorem Pview_sigv
    (hO : ∀ ds : List Bool, ds.length = M + e → ∀ j ≤ M + e, O (oStr M e ds j) = Wb ds j)
    (hW : ∀ ds : List Bool, ds.length = M + e → ∀ j ≤ M + e,
      Wb ((List.range (M + e)).map (Wb ds)) j = (ds ++ [Wb ds (M + e)]).getD j false)
    (f : ℕ → Bool) (hf : Clean n M e f) :
    Pview n M e O (sigv n M e Wb f) = flipc n M e (Pview n M e O f) := by
  have hcl : Clean n M e (sigv n M e Wb f) := Clean_flipc n M e _ (Clean_Uview n M e Wb f hf)
  rw [Pview_clean n M e O Wb hO hW _ hcl, Pview_clean n M e O Wb hO hW f hf]
  have hc : sigv n M e Wb f (ic n M e) = !f (ic n M e) := by
    unfold sigv flipc; rw [Function.update_self, Uview_out n M e Wb _ _ (ic_notD n M e) (ic_ne_ib n M e)]
  rw [hc]
  cases hfc : f (ic n M e)
  · simp only [Bool.not_false, if_true]
    unfold sigv
    rw [Uview_flipc, Uview_Uview n M e Wb hW]
    rfl
  · simp only [Bool.not_true, if_true]
    rfl

end
end GST

set_option autoImplicit false

namespace GST
open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation

section
variable (n M e : ℕ) (O : Oracle) (Wb : List Bool → ℕ → Bool)

def ofView {N : ℕ} (g : ℕ → Bool) : Bits N := fun i => g i.val

theorem bitAt_ofView {N : ℕ} (g : ℕ → Bool) (hg : ∀ i, N ≤ i → g i = false) :
    bitAt (ofView (N := N) g) = g := by
  funext i; unfold bitAt ofView
  by_cases hi : i < N
  · rw [dif_pos hi]
  · rw [dif_neg hi, hg i (by omega)]

theorem bitAt_ge {N : ℕ} (z : Bits N) (i : ℕ) (hi : N ≤ i) : bitAt z i = false := by
  unfold bitAt; rw [dif_neg (by omega)]

theorem sigv_out (g : ℕ → Bool) (i : ℕ) (hi : NN n M e ≤ i) : sigv n M e Wb g i = g i := by
  unfold sigv flipc
  rw [Function.update_of_ne (by unfold ic NN at *; omega)]
  apply Uview_out
  · apply not_isD; intro k hk h; have := iD_lt n M e k hk; omega
  · unfold ib NN at *; omega

theorem out_val : (circ n M e).output = ⟨ic n M e, ic_lt n M e⟩ := rfl

theorem bwd_outFlip_fwd
    (hO : ∀ ds : List Bool, ds.length = M + e → ∀ j ≤ M + e, O (oStr M e ds j) = Wb ds j)
    (hW : ∀ ds : List Bool, ds.length = M + e → ∀ j ≤ M + e,
      Wb ((List.range (M + e)).map (Wb ds)) j = (ds ++ [Wb ds (M + e)]).getD j false)
    (y : Bits (n + (circ n M e).witness + (circ n M e).zeros + (circ n M e).plus))
    (hy : Clean n M e (bitAt y)) :
    bwd O (circ n M e).gates (outFlip (circ n M e).output (fwd O (circ n M e).gates y)) =
      ofView (sigv n M e Wb (bitAt y)) := by
  have hs : bitAt (ofView (N := n + (circ n M e).witness + (circ n M e).zeros + (circ n M e).plus) (sigv n M e Wb (bitAt y))) = sigv n M e Wb (bitAt y) :=
    bitAt_ofView _ (fun i hi => by rw [sigv_out n M e Wb _ i hi, bitAt_ge y i hi])
  have hf : fwd O (circ n M e).gates (ofView (sigv n M e Wb (bitAt y))) =
      outFlip (circ n M e).output (fwd O (circ n M e).gates y) := by
    apply bitAt_injective
    have e1 : ∀ z : Bits (n + (circ n M e).witness + (circ n M e).zeros + (circ n M e).plus), bitAt (fwd O (circ n M e).gates z) = Pview n M e O (bitAt z) :=
      fun z => bitAt_foldl O _ z
    rw [e1, hs, Pview_sigv n M e O Wb hO hW _ hy, outFlip, bitAt_update, e1, out_val]
    unfold flipc
    congr 2
    rw [← e1]
    exact bitAt_fin _ ⟨ic n M e, ic_lt n M e⟩
  rw [← hf]
  exact foldr_foldl O _ _

end
end GST

set_option autoImplicit false

namespace GST
open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation

section
variable (n M e : ℕ) (O : Oracle) (Wb : List Bool → ℕ → Bool)

abbrev CN : ℕ := n + (circ n M e).witness + (circ n M e).zeros + (circ n M e).plus

def iota_v (xin : Bits n) (x : Bits M) (p : Bits (e + 1)) : ℕ → Bool := fun i =>
  if i < n then bitAt xin i else if i < n + M then bitAt x (i - n)
  else if i < n + M + (3 * (M + e) + 5) then false
  else bitAt p (i - (n + M + (3 * (M + e) + 5)))

def iota (xin : Bits n) (xp : Bits M × Bits (e + 1)) : Bits (CN n M e) :=
  ofView (iota_v n M e xin xp.1 xp.2)

def dsx (x : Bits M) (p : Bits (e + 1)) : List Bool :=
  List.ofFn x ++ List.ofFn (fun q : Fin e => p q.succ)

theorem bitAt_iota (xin : Bits n) (xp : Bits M × Bits (e + 1)) :
    bitAt (iota n M e xin xp) = iota_v n M e xin xp.1 xp.2 := by
  apply bitAt_ofView
  intro i hi
  unfold iota_v
  have : ¬ i < n + M + (3 * (M + e) + 5) := by
    show ¬ i < n + M + (3 * (M + e) + 5); simp only [CN, circ] at hi; omega
  rw [if_neg (by omega), if_neg (by omega), if_neg this, bitAt_ge]
  simp only [CN, circ] at hi; omega

theorem iota_v_zero (xin : Bits n) (x : Bits M) (p : Bits (e + 1)) (i : ℕ) (h1 : n + M ≤ i)
    (h2 : i < n + M + (3 * (M + e) + 5)) : iota_v n M e xin x p i = false := by
  unfold iota_v; rw [if_neg (by omega), if_neg (by omega), if_pos h2]

theorem Clean_iota (xin : Bits n) (x : Bits M) (p : Bits (e + 1)) :
    Clean n M e (iota_v n M e xin x p) := by
  refine ⟨fun j hj => ?_, fun s hs => ?_, fun k hk => ?_⟩
  · exact iota_v_zero n M e xin x p _ (by unfold iA; omega) (by unfold iA; omega)
  · exact iota_v_zero n M e xin x p _ (by unfold iT; omega) (by unfold iT; omega)
  · exact iota_v_zero n M e xin x p _ (by unfold iO; omega) (by unfold iO; omega)

theorem dsOf_iota (xin : Bits n) (x : Bits M) (p : Bits (e + 1)) :
    dsOf n M e (iota_v n M e xin x p) = dsx M e x p := by
  apply List.ext_getElem
  · simp [dsOf, dsx]
  · intro k h1 h2
    simp only [dsOf, List.getElem_map, List.getElem_range, dsx]
    simp only [dsOf, List.length_map, List.length_range] at h1
    rcases iD_cases n M e k h1 with ⟨hk, hD⟩ | ⟨hk, hD⟩
    · rw [List.getElem_append_left (by simp; omega)]
      simp only [List.getElem_ofFn]
      rw [hD]; unfold iota_v
      rw [if_neg (by omega), if_pos (by omega)]
      unfold bitAt; rw [dif_pos (by omega)]; congr 1; ext; simp
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.getElem_ofFn, List.length_ofFn]
      rw [hD]; unfold iota_v
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      unfold bitAt; rw [dif_pos (by omega)]; congr 1; ext; simp; omega

theorem iota_v_ge (xin : Bits n) (x : Bits M) (p : Bits (e + 1)) (i : ℕ) (hi : NN n M e ≤ i) :
    iota_v n M e xin x p i = false := by
  unfold iota_v NN at *
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), bitAt_ge]; omega

theorem init_iota (xin : Bits n) (ψ : QState M) (x : Bits M) (p : Bits (e + 1)) :
    (circ n M e).initial xin ψ (iota n M e xin (x, p)) =
      ψ x / (Real.sqrt ((2 : ℝ) ^ (e + 1)) : ℂ) := by
  unfold StoqCircuit.initial
  simp only [bitAt_iota]
  rw [if_pos]
  · congr 1
    congr 1
    funext i
    show iota_v n M e xin x p (n + i) = x i
    have hi : (i : ℕ) < M := by have := i.2; simp only [circ] at this; omega
    unfold iota_v; rw [if_neg (by omega), if_pos (by omega)]
    unfold bitAt; rw [dif_pos (by omega)]; congr 1; ext; simp
  · refine ⟨fun i => ?_, fun j => ?_⟩
    · show iota_v n M e xin x p i = xin i
      unfold iota_v; rw [if_pos i.2]; unfold bitAt; rw [dif_pos i.2]
    · show iota_v n M e xin x p (n + M + j) = false
      exact iota_v_zero n M e xin x p _ (by omega) (by have := j.2; simp [circ] at this; omega)

theorem sigv_lt_n (g : ℕ → Bool) (i : ℕ) (hi : i < n) : sigv n M e Wb g i = g i := by
  unfold sigv flipc
  rw [Function.update_of_ne (by unfold ic; omega)]
  apply Uview_out
  · apply not_isD; intro k hk h; have := iD_ge n M e k hk; omega
  · unfold ib; omega

theorem sigv_zero_range (g : ℕ → Bool) (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j < 3 * (M + e) + 5) :
    sigv n M e Wb g (n + M + j) = g (n + M + j) := by
  unfold sigv flipc
  rw [Function.update_of_ne (by unfold ic; omega)]
  apply Uview_out
  · apply not_isD; intro k hk h
    rcases iD_cases n M e k hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  · unfold ib; omega

theorem sigv_ib (g : ℕ → Bool) :
    sigv n M e Wb g (ib n M) = xor (g (ib n M)) (Wb (dsOf n M e g) (M + e)) := by
  unfold sigv flipc
  rw [Function.update_of_ne (by unfold ic ib; omega), Uview_ib]

theorem sigv_iD (g : ℕ → Bool) (k : ℕ) (hk : k < M + e) :
    sigv n M e Wb g (iD n M e k) = Wb (dsOf n M e g) k := by
  unfold sigv flipc
  rw [Function.update_of_ne (iD_ne_ic n M e k hk), Uview_iD n M e Wb g k hk]

theorem init_sig (xin : Bits n) (ψ : QState M) (x : Bits M) (p : Bits (e + 1)) :
    (circ n M e).initial xin ψ
      (ofView (N := CN n M e) (sigv n M e Wb (iota_v n M e xin x p))) =
      if Wb (dsx M e x p) (M + e) then 0 else
        ψ (fun k => Wb (dsx M e x p) k) / (Real.sqrt ((2 : ℝ) ^ (e + 1)) : ℂ) := by
  have hb : bitAt (ofView (N := CN n M e) (sigv n M e Wb (iota_v n M e xin x p))) =
      sigv n M e Wb (iota_v n M e xin x p) :=
    bitAt_ofView _ (fun i hi => by
      rw [sigv_out n M e Wb _ i hi, iota_v_ge n M e xin x p i hi])
  have hds := dsOf_iota n M e xin x p
  unfold StoqCircuit.initial
  simp only [hb]
  have hin : ∀ i : Fin n, sigv n M e Wb (iota_v n M e xin x p) i = xin i := by
    intro i
    rw [sigv_lt_n n M e Wb _ i i.2]
    unfold iota_v; rw [if_pos i.2]; unfold bitAt; rw [dif_pos i.2]
  have hz : ∀ j : ℕ, 1 ≤ j → j < 3 * (M + e) + 5 →
      sigv n M e Wb (iota_v n M e xin x p) (n + M + j) = false := by
    intro j h1 h2
    rw [sigv_zero_range n M e Wb _ j h1 h2]
    exact iota_v_zero n M e xin x p _ (by omega) (by omega)
  have hb0 : sigv n M e Wb (iota_v n M e xin x p) (n + M + 0) = Wb (dsx M e x p) (M + e) := by
    have := sigv_ib n M e Wb (iota_v n M e xin x p)
    unfold ib at this
    rw [Nat.add_zero, this, hds, iota_v_zero n M e xin x p _ le_rfl (by omega)]
    simp
  cases hw : Wb (dsx M e x p) (M + e)
  · rw [if_pos]
    · simp only [Bool.false_eq_true, if_false]
      congr 1
      congr 1
      funext k
      show sigv n M e Wb (iota_v n M e xin x p) (n + k) = _
      have hk : (k : ℕ) < M := by have := k.2; simpa [circ] using this
      have h := sigv_iD n M e Wb (iota_v n M e xin x p) k (by omega)
      unfold iD at h; rw [if_pos hk] at h
      rw [h, hds]
    · refine ⟨hin, fun j => ?_⟩
      show sigv n M e Wb (iota_v n M e xin x p) (n + M + j) = false
      have hj : (j : ℕ) < 3 * (M + e) + 5 := by have := j.2; simpa [circ] using this
      rcases Nat.eq_zero_or_pos (j : ℕ) with h0 | h0
      · rw [h0, hb0, hw]
      · exact hz j h0 hj
  · simp only [if_true]
    rw [if_neg]
    rintro ⟨-, h⟩
    have := h ⟨0, by simp [circ]⟩
    change sigv n M e Wb (iota_v n M e xin x p) (n + M + 0) = false at this
    rw [hb0, hw] at this
    exact Bool.noConfusion this

end
end GST

set_option autoImplicit false

namespace GST
open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation

section
variable (n M e : ℕ) (O : Oracle) (Wb : List Bool → ℕ → Bool)

theorem iota_injective (xin : Bits n) : Function.Injective (iota n M e xin) := by
  intro a b h
  have h' := congrArg bitAt h
  rw [bitAt_iota, bitAt_iota] at h'
  ext k
  · have := congrFun h' (n + k)
    unfold iota_v at this
    rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega)] at this
    unfold bitAt at this; rw [dif_pos (by omega), dif_pos (by omega)] at this
    simpa using this
  · have := congrFun h' (n + M + (3 * (M + e) + 5) + k)
    unfold iota_v at this
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega)] at this
    unfold bitAt at this; rw [dif_pos (by omega), dif_pos (by omega)] at this
    simpa using this

theorem bitAt_fun (K : ℕ) (f : ℕ → Bool) (k : ℕ) (hk : k < K) :
    bitAt (N := K) (fun j : Fin K => f j) k = f k := by
  unfold bitAt; rw [dif_pos hk]

theorem init_support (xin : Bits n) (ψ : QState M) (y : Bits (CN n M e))
    (h : (circ n M e).initial xin ψ y ≠ 0) : ∃ xp, iota n M e xin xp = y := by
  have hc : (∀ i : Fin n, bitAt y i = xin i) ∧
      (∀ j : Fin (3 * (M + e) + 5), bitAt y (n + M + j) = false) := by
    unfold StoqCircuit.initial at h
    by_contra hc
    exact h (if_neg hc)
  refine ⟨(fun k => bitAt y (n + k), fun k => bitAt y (n + M + (3 * (M + e) + 5) + k)), ?_⟩
  apply bitAt_injective
  rw [bitAt_iota]
  funext i
  unfold iota_v
  by_cases h1 : i < n
  · rw [if_pos h1]; exact (hc.1 ⟨i, h1⟩).symm ▸ (by unfold bitAt; rw [dif_pos h1])
  rw [if_neg h1]
  by_cases h2 : i < n + M
  · rw [if_pos h2, bitAt_fun M (fun k => bitAt y (n + k)) (i - n) (by omega),
      show n + (i - n) = i by omega]
  rw [if_neg h2]
  by_cases h3 : i < n + M + (3 * (M + e) + 5)
  · rw [if_pos h3]
    have := hc.2 ⟨i - (n + M), by omega⟩
    simp only at this
    rw [show n + M + (i - (n + M)) = i by omega] at this
    exact this.symm
  rw [if_neg h3]
  have hN : CN n M e = n + M + (3 * (M + e) + 5) + (e + 1) := rfl
  by_cases h4 : i < CN n M e
  · rw [bitAt_fun (e + 1) (fun k => bitAt y (n + M + (3 * (M + e) + 5) + k)) _ (by omega),
      show n + M + (3 * (M + e) + 5) + (i - (n + M + (3 * (M + e) + 5))) = i by omega]
  · rw [bitAt_ge _ _ (by omega), bitAt_ge _ _ (by omega)]

theorem sq_sqrt_c (K : ℝ) (hK : 0 ≤ K) :
    (Real.sqrt K : ℂ) * (Real.sqrt K : ℂ) = (K : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt hK]

theorem init_normalized (xin : Bits n) (ψ : QState M) (hψ : Normalized ψ) :
    ∑ y, ‖(circ n M e).initial xin ψ y‖ ^ 2 = 1 := by
  rw [← Fintype.sum_of_injective (iota n M e xin) (iota_injective n M e xin)
    (fun xp => ‖(circ n M e).initial xin ψ (iota n M e xin xp)‖ ^ 2)
    (fun y => ‖(circ n M e).initial xin ψ y‖ ^ 2)
    (by
      intro y hy
      by_contra hne
      have h0 : (circ n M e).initial xin ψ y ≠ 0 := by
        intro h0; apply hne; rw [h0]; simp
      obtain ⟨xp, rfl⟩ := init_support n M e xin ψ y h0
      exact hy ⟨xp, rfl⟩)
    (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  simp only [init_iota, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2 ^ (e + 1))]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  have : ∀ x : Bits M, (2 : ℝ) ^ (e + 1) * (‖ψ x‖ ^ 2 / 2 ^ (e + 1)) = ‖ψ x‖ ^ 2 := by
    intro x; field_simp
  simp only [this]
  exact hψ

theorem accept_circ
    (hO : ∀ ds : List Bool, ds.length = M + e → ∀ j ≤ M + e, O (oStr M e ds j) = Wb ds j)
    (hW : ∀ ds : List Bool, ds.length = M + e → ∀ j ≤ M + e,
      Wb ((List.range (M + e)).map (Wb ds)) j = (ds ++ [Wb ds (M + e)]).getD j false)
    (xin : Bits n) (ψ : QState M) (hψ : Normalized ψ) :
    (circ n M e).accept O xin ψ = 1 / 2 + (1 / 2) * ((∑ x : Bits M, ∑ p : Bits (e + 1),
      star (ψ x) * (if Wb (dsx M e x p) (M + e) then 0 else ψ (fun k => Wb (dsx M e x p) k))).re /
        2 ^ (e + 1)) := by
  rw [accept_formula (circ n M e) O xin ψ (init_normalized n M e xin ψ hψ)]
  congr 2
  rw [← Fintype.sum_of_injective (iota n M e xin) (iota_injective n M e xin)
    (fun xp => star ((circ n M e).initial xin ψ (iota n M e xin xp)) *
      (circ n M e).initial xin ψ (bwd O (circ n M e).gates (outFlip (circ n M e).output
        (fwd O (circ n M e).gates (iota n M e xin xp)))))
    _
    (by
      intro y hy
      by_contra hne
      have h0 : (circ n M e).initial xin ψ y ≠ 0 := by
        intro h0; apply hne; rw [h0]; simp
      obtain ⟨xp, rfl⟩ := init_support n M e xin ψ y h0
      exact hy ⟨xp, rfl⟩)
    (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  have key : ∀ x : Bits M, ∀ p : Bits (e + 1),
      star ((circ n M e).initial xin ψ (iota n M e xin (x, p))) *
      (circ n M e).initial xin ψ (bwd O (circ n M e).gates (outFlip (circ n M e).output
        (fwd O (circ n M e).gates (iota n M e xin (x, p))))) =
      (star (ψ x) * (if Wb (dsx M e x p) (M + e) then 0 else ψ (fun k => Wb (dsx M e x p) k))) /
        ((2 : ℝ) ^ (e + 1) : ℝ) := by
    intro x p
    rw [bwd_outFlip_fwd n M e O Wb hO hW _ (by rw [bitAt_iota]; exact Clean_iota n M e xin x p),
      bitAt_iota, init_iota, init_sig]
    rw [← sq_sqrt_c ((2 : ℝ) ^ (e + 1)) (by positivity)]
    simp only [star_div₀, Complex.star_def, Complex.conj_ofReal]
    split_ifs
    · simp
    · rw [div_mul_div_comm]
  simp only [key, ← Finset.sum_div, Complex.div_ofReal_re]

end
end GST

set_option autoImplicit false

namespace GST
open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation SignFreeOracle.Separation.Diag

theorem parseNat_codeNat (k : ℕ) (s : Str) : parseNat (codeNat k ++ s) = some (k, s) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [codeNat, List.replicate_succ, List.cons_append] at ih ⊢
    simp only [parseNat]
    rw [ih]; rfl

theorem joinedOracle_eq (Gs : (m : ℕ) → SimpleGraph (Fin (2 ^ m)))
    (πs : (m : ℕ) → Equiv.Perm (Fin (2 ^ m))) (s : Str) :
    joinedOracle Gs πs s = (match parseNat s with
      | none => false
      | some (0, rest) => simAnswer (fun s' => if s'.length < s.length then joinedOracle Gs πs s' else false) rest
      | some (m + 1, rest) => graphAnswer (m + 1) (Gs (m + 1)) (πs (m + 1)) rest) := by
  unfold joinedOracle
  rw [WellFounded.fix_eq]
  rfl

theorem graphQuery_eq {m : ℕ} (G : SimpleGraph (Fin (2 ^ m))) (π : Equiv.Perm (Fin (2 ^ m)))
    (x : Fin (2 ^ m)) (i : ℕ) : graphQuery G π x i = (neighborList G π x).getD i x := rfl

end GST

namespace GST
open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation SignFreeOracle.Separation.Diag

noncomputable def bitsOfR {M : ℕ} (e : ℕ) (r : Fin (2 ^ M) × ℕ × Bool) (j : ℕ) : Bool :=
  if j < M then r.1.val.testBit j else if j < M + e then r.2.1.testBit (j - M)
  else if j = M + e then r.2.2 else false

noncomputable def WbG {M : ℕ} (G : SimpleGraph (Fin (2 ^ M))) (π : Equiv.Perm (Fin (2 ^ M)))
    (e : ℕ) (ds : List Bool) (j : ℕ) : Bool :=
  bitsOfR e (walkStep G π (labelOfBits M (ds.take M)) (labelValue ((ds.drop M).take e))) j

theorem oracle_hO (Gs : (m : ℕ) → SimpleGraph (Fin (2 ^ m)))
    (πs : (m : ℕ) → Equiv.Perm (Fin (2 ^ m))) (M e : ℕ) (hM : 1 ≤ M)
    (ds : List Bool) (hds : ds.length = M + e) (j : ℕ) :
    joinedOracle Gs πs (oStr M e ds j) = WbG (Gs M) (πs M) e ds j := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  have hs : oStr (m + 1) e ds j = codeNat (m + 1) ++ (codeNat e ++ (ds ++ codeNat j)) := by
    simp [oStr, codeNat, List.append_assoc]
  rw [hs, joinedOracle_eq, parseNat_codeNat]
  simp only
  unfold graphAnswer
  rw [parseNat_codeNat]
  simp only
  rw [if_pos (by simp [hds])]
  rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append,
    show codeNat j = codeNat j ++ [] by simp, parseNat_codeNat]
  simp only [if_true]
  rw [List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by simp; omega)]
  rfl

end GST

set_option autoImplicit false

namespace GST
open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation SignFreeOracle.Separation.Diag

theorem labelValue_nil : labelValue [] = 0 := rfl

theorem labelValue_cons (b : Bool) (l : List Bool) :
    labelValue (b :: l) = (if b then 1 else 0) + 2 * labelValue l := by
  unfold labelValue
  simp only [List.length_cons]
  rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
  simp only [List.getD_cons_zero, pow_zero, Function.comp_def, List.getD_cons_succ, pow_succ]
  rw [← List.sum_map_mul_left]
  congr 1
  apply congrArg
  apply List.map_congr_left
  intro i _
  split_ifs <;> ring

theorem labelValue_lt (l : List Bool) : labelValue l < 2 ^ l.length := by
  induction l with
  | nil => simp [labelValue_nil]
  | cons b l ih => rw [labelValue_cons, List.length_cons, pow_succ]; split_ifs <;> omega

theorem testBit_labelValue (l : List Bool) (j : ℕ) : (labelValue l).testBit j = l.getD j false := by
  induction l generalizing j with
  | nil => simp [labelValue_nil]
  | cons b l ih =>
    rw [labelValue_cons]
    cases j with
    | zero =>
      rw [Nat.testBit_zero]; simp only [List.getD_cons_zero]
      cases b <;> simp <;> omega
    | succ j =>
      rw [Nat.testBit_succ, List.getD_cons_succ, ← ih j]
      congr 1; split_ifs <;> omega

theorem labelValue_bits (v K : ℕ) :
    labelValue ((List.range K).map (fun k => v.testBit k)) = v % 2 ^ K := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_labelValue, Nat.testBit_mod_two_pow]
  by_cases hj : j < K
  · simp [List.getD_eq_getElem?_getD, hj]
  · simp [List.getD_eq_getElem?_getD, hj]

theorem labelOfBits_val (M : ℕ) (l : List Bool) (h : l.length = M) :
    (labelOfBits M l).val = labelValue l := by
  unfold labelOfBits; simp only
  apply Nat.mod_eq_of_lt; rw [← h]; exact labelValue_lt l

theorem labelOfBits_bits (M : ℕ) (v : Fin (2 ^ M)) :
    labelOfBits M ((List.range M).map (fun k => v.val.testBit k)) = v := by
  apply Fin.ext
  rw [labelOfBits_val M _ (by simp), labelValue_bits, Nat.mod_eq_of_lt v.2]

theorem mem_neighborList {m : ℕ} (G : SimpleGraph (Fin (2 ^ m))) (π : Equiv.Perm (Fin (2 ^ m)))
    (x y : Fin (2 ^ m)) : y ∈ neighborList G π x ↔ G.Adj (π.symm x) (π.symm y) := by
  unfold neighborList; simp

theorem nodup_neighborList {m : ℕ} (G : SimpleGraph (Fin (2 ^ m))) (π : Equiv.Perm (Fin (2 ^ m)))
    (x : Fin (2 ^ m)) : (neighborList G π x).Nodup := by
  unfold neighborList; exact Finset.sort_nodup _ _

theorem walkStep_cases {m : ℕ} (G : SimpleGraph (Fin (2 ^ m))) (π : Equiv.Perm (Fin (2 ^ m)))
    (x : Fin (2 ^ m)) (i : ℕ) :
    (walkStep G π x i = (x, i, true) ∧ (neighborList G π x).length ≤ i) ∨
    (∃ h : i < (neighborList G π x).length,
      walkStep G π x i = ((neighborList G π x)[i], (neighborList G π ((neighborList G π x)[i])).idxOf x, false)) := by
  by_cases hi : i < (neighborList G π x).length
  · right
    refine ⟨hi, ?_⟩
    have hq : graphQuery G π x i = (neighborList G π x)[i] := by
      rw [graphQuery_eq, List.getD_eq_getElem _ _ hi]
    have hne : (neighborList G π x)[i] ≠ x := by
      intro h
      have hm := List.getElem_mem hi
      rw [h, mem_neighborList] at hm
      exact G.irrefl hm
    unfold walkStep; simp only [hq, if_neg hne]
  · left
    have hq : graphQuery G π x i = x := by
      rw [graphQuery_eq, List.getD_eq_default _ _ (by omega)]
    refine ⟨?_, by omega⟩
    unfold walkStep; simp only [hq, if_true]

theorem walkStep_snd_lt {m : ℕ} (G : SimpleGraph (Fin (2 ^ m))) (π : Equiv.Perm (Fin (2 ^ m)))
    (e : ℕ) (hdeg : ∀ v, (neighborList G π v).length ≤ 2 ^ e) (x : Fin (2 ^ m)) (i : ℕ)
    (hi : i < 2 ^ e) : (walkStep G π x i).2.1 < 2 ^ e := by
  rcases walkStep_cases G π x i with ⟨h, -⟩ | ⟨hi', h⟩
  · rw [h]; exact hi
  · rw [h]; simp only
    have hx : x ∈ neighborList G π ((neighborList G π x)[i]) := by
      rw [mem_neighborList]; have := List.getElem_mem hi'
      rw [mem_neighborList] at this; exact this.symm
    exact lt_of_lt_of_le (List.idxOf_lt_length_of_mem hx) (hdeg _)

theorem walkStep_invol {m : ℕ} (G : SimpleGraph (Fin (2 ^ m))) (π : Equiv.Perm (Fin (2 ^ m)))
    (x : Fin (2 ^ m)) (i : ℕ) :
    walkStep G π (walkStep G π x i).1 (walkStep G π x i).2.1 =
      (x, i, (walkStep G π x i).2.2) := by
  rcases walkStep_cases G π x i with ⟨h, -⟩ | ⟨hi, h⟩
  · rw [h]; exact h
  · rw [h]; simp only
    set y := (neighborList G π x)[i] with hy
    have hx : x ∈ neighborList G π y := by
      rw [mem_neighborList]; have := List.getElem_mem hi
      rw [mem_neighborList] at this; exact this.symm
    have hlt := List.idxOf_lt_length_of_mem hx
    rcases walkStep_cases G π y ((neighborList G π y).idxOf x) with ⟨h2, h3⟩ | ⟨hi2, h2⟩
    · omega
    · rw [h2]
      have e1 : (neighborList G π y)[(neighborList G π y).idxOf x] = x := List.getElem_idxOf hlt
      simp only [e1, Prod.mk.injEq, and_true, true_and]
      rw [hy]
      exact (nodup_neighborList G π x).idxOf_getElem i hi

theorem WbG_hW {M : ℕ} (G : SimpleGraph (Fin (2 ^ M))) (π : Equiv.Perm (Fin (2 ^ M))) (e : ℕ)
    (hdeg : ∀ v, (neighborList G π v).length ≤ 2 ^ e) (ds : List Bool) (hds : ds.length = M + e)
    (j : ℕ) (hj : j ≤ M + e) :
    WbG G π e ((List.range (M + e)).map (WbG G π e ds)) j =
      (ds ++ [WbG G π e ds (M + e)]).getD j false := by
  set x := labelOfBits M (ds.take M) with hx
  set i := labelValue ((ds.drop M).take e) with hi
  set r := walkStep G π x i with hr
  have hie : i < 2 ^ e := by
    have := labelValue_lt ((ds.drop M).take e)
    simp only [List.length_take, List.length_drop, hds] at this
    rw [hi]; convert this using 2; omega
  have hr2 : r.2.1 < 2 ^ e := walkStep_snd_lt G π e hdeg x i hie
  have hW : ∀ k, WbG G π e ds k = bitsOfR e r k := fun k => rfl
  set ds' := (List.range (M + e)).map (WbG G π e ds) with hds'
  have e1 : ds'.take M = (List.range M).map (fun k => r.1.val.testBit k) := by
    apply List.ext_getElem
    · simp [hds']
    · intro k h1 h2
      simp only [List.length_map, List.length_range] at h2
      simp only [hds', List.getElem_take, List.getElem_map, List.getElem_range, hW, bitsOfR,
        if_pos h2]
  have e2 : (ds'.drop M).take e = (List.range e).map (fun k => r.2.1.testBit k) := by
    apply List.ext_getElem
    · simp [hds']
    · intro k h1 h2
      simp only [List.length_map, List.length_range] at h2
      simp only [hds', List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range,
        hW, bitsOfR, if_neg (show ¬ M + k < M by omega), if_pos (show M + k < M + e by omega),
        show M + k - M = k by omega]
  have hl1 : labelOfBits M (ds'.take M) = r.1 := by rw [e1, labelOfBits_bits]
  have hl2 : labelValue ((ds'.drop M).take e) = r.2.1 := by
    rw [e2, labelValue_bits, Nat.mod_eq_of_lt hr2]
  have hlhs : WbG G π e ds' j = bitsOfR e (x, i, r.2.2) j := by
    unfold WbG; rw [hl1, hl2, hr, walkStep_invol]
  rw [hlhs, hW]
  have hxv : x.val = labelValue (ds.take M) := labelOfBits_val M _ (by simp [hds])
  unfold bitsOfR
  simp only
  by_cases h1 : j < M
  · rw [if_pos h1, hxv, testBit_labelValue]
    simp [List.getD_eq_getElem?_getD, List.getElem?_take, h1, List.getElem?_append_left (show j < ds.length by omega)]
  rw [if_neg h1]
  by_cases h2 : j < M + e
  · rw [if_pos h2, hi, testBit_labelValue]
    simp [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop,
      show j - M < e by omega, show M + (j - M) = j by omega,
      List.getElem?_append_left (show j < ds.length by omega)]
  rw [if_neg h2]
  have h3 : j = M + e := by omega
  subst h3
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (show ds.length ≤ M + e by omega), hds,
    bitsOfR]

end GST

set_option autoImplicit false

namespace GST
open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation SignFreeOracle.Separation.Diag

def labB (K : ℕ) (q : Bits K) : Fin (2 ^ K) := labelOfBits K (List.ofFn q)

theorem labB_val (K : ℕ) (q : Bits K) : (labB K q).val = labelValue (List.ofFn q) :=
  labelOfBits_val K _ (by simp)

theorem labB_testBit (K : ℕ) (q : Bits K) (k : Fin K) : (labB K q).val.testBit k = q k := by
  rw [labB_val, testBit_labelValue]; simp [List.getD_eq_getElem?_getD]

theorem labB_bijective (K : ℕ) : Function.Bijective (labB K) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp⟩
  intro a b h
  funext k
  rw [← labB_testBit K a k, ← labB_testBit K b k, h]

theorem sum_tail {e : ℕ} (f : Bits e → ℂ) :
    ∑ p : Bits (e + 1), f (fun t => p t.succ) = 2 * ∑ q : Bits e, f q := by
  rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (e + 1) => Bool)) (fun cq => f cq.2) _
    (fun cq => by simp [Fin.consEquiv])]
  rw [Fintype.sum_prod_type]
  simp [two_mul]

def bitsOf {M : ℕ} (v : Fin (2 ^ M)) : Bits M := fun k => v.val.testBit k

theorem bitsOf_labB (M : ℕ) (w : Bits M) : bitsOf (labB M w) = w := by
  funext k; exact labB_testBit M w k

theorem WbG_dsx {M e : ℕ} (G : SimpleGraph (Fin (2 ^ M))) (π : Equiv.Perm (Fin (2 ^ M)))
    (x : Bits M) (p : Bits (e + 1)) :
    WbG G π e (dsx M e x p) =
      bitsOfR e (walkStep G π (labB M x) (labB e (fun t => p t.succ)).val) := by
  funext k
  unfold WbG dsx
  rw [List.take_left' (by simp), List.drop_left' (by simp), List.take_of_length_le (by simp),
    labB_val]
  rfl

open Classical in
theorem walk_sum {M e : ℕ} (G : SimpleGraph (Fin (2 ^ M))) (π : Equiv.Perm (Fin (2 ^ M)))
    (hdeg : ∀ v, (neighborList G π v).length ≤ 2 ^ e) (xl : Fin (2 ^ M)) (g : Fin (2 ^ M) → ℂ) :
    ∑ t : Fin (2 ^ e), (if (walkStep G π xl t).2.2 then 0 else g (walkStep G π xl t).1) =
      ∑ v, (if G.Adj (π.symm xl) (π.symm v) then g v else 0) := by
  classical
  set L := neighborList G π xl with hL
  have hF : ∀ t : ℕ, (if (walkStep G π xl t).2.2 then 0 else g (walkStep G π xl t).1) =
      if h : t < L.length then g L[t] else 0 := by
    intro t
    rcases walkStep_cases G π xl t with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, dif_neg (by rw [hL]; omega)]; rfl
    · rw [h2, dif_pos h1]; rfl
  simp only [hF]
  rw [Fin.sum_univ_eq_sum_range (fun t => if h : t < L.length then g L[t] else 0)]
  rw [← Finset.sum_subset (Finset.range_subset_range.2 (hdeg xl))
    (fun t _ ht => by rw [dif_neg (by simpa using ht)])]
  rw [← Fin.sum_univ_eq_sum_range (fun t => if h : t < L.length then g L[t] else 0)]
  rw [Fintype.sum_congr _ (fun i : Fin L.length => g L[i.1]) (fun i => dif_pos i.2),
    Fin.sum_univ_fun_getElem]
  rw [← List.sum_toFinset _ (nodup_neighborList G π xl)]
  unfold neighborList
  rw [Finset.sort_toFinset, Finset.sum_filter]

open Classical in
theorem graph_sum {M e : ℕ} (G : SimpleGraph (Fin (2 ^ M))) (π : Equiv.Perm (Fin (2 ^ M)))
    (hdeg : ∀ v, (neighborList G π v).length ≤ 2 ^ e) (ψ : QState M) :
    ∑ x : Bits M, ∑ p : Bits (e + 1), star (ψ x) *
      (if WbG G π e (dsx M e x p) (M + e) then 0 else ψ (fun k => WbG G π e (dsx M e x p) k)) =
    2 * ∑ x : Bits M, ∑ w : Bits M,
      (if G.Adj (π.symm (labB M x)) (π.symm (labB M w)) then star (ψ x) * ψ w else 0) := by
  classical
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [WbG_dsx]
  have hb : ∀ (r : Fin (2 ^ M) × ℕ × Bool), bitsOfR e r (M + e) = r.2.2 := by
    intro r; simp [bitsOfR]
  have hk : ∀ (r : Fin (2 ^ M) × ℕ × Bool), (fun k : Fin M => bitsOfR e r k) = bitsOf r.1 := by
    intro r; funext k; simp [bitsOfR, bitsOf, k.2]
  simp only [hb, hk]
  rw [sum_tail (fun q => star (ψ x) * (if (walkStep G π (labB M x) (labB e q).val).2.2 then 0
    else ψ (bitsOf (walkStep G π (labB M x) (labB e q).val).1)))]
  congr 1
  rw [Fintype.sum_bijective (labB e) (labB_bijective e) _
    (fun t : Fin (2 ^ e) => star (ψ x) * (if (walkStep G π (labB M x) t).2.2 then 0
      else ψ (bitsOf (walkStep G π (labB M x) t).1))) (fun _ => rfl)]
  have : ∀ t : Fin (2 ^ e), star (ψ x) * (if (walkStep G π (labB M x) t).2.2 then 0
      else ψ (bitsOf (walkStep G π (labB M x) t).1)) =
      star (ψ x) * (if (walkStep G π (labB M x) t).2.2 then 0
      else (fun v => ψ (bitsOf v)) (walkStep G π (labB M x) t).1) := fun t => rfl
  rw [Fintype.sum_congr _ _ this, ← Finset.mul_sum, walk_sum G π hdeg (labB M x) (fun v => ψ (bitsOf v)),
    Finset.mul_sum]
  rw [← Fintype.sum_bijective (labB M) (labB_bijective M) _ _ (fun w => rfl)]
  apply Finset.sum_congr rfl
  intro w _
  simp only [bitsOf_labB]
  split_ifs <;> simp

end GST

set_option autoImplicit false

namespace GST
open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation SignFreeOracle.Separation.Diag
open Matrix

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

end GST

set_option autoImplicit false

namespace GST
open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation SignFreeOracle.Separation.Diag
open Matrix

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

end GST

set_option autoImplicit false

namespace GST
open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation SignFreeOracle.Separation.Diag

theorem hdeg_of_maxDegree {M : ℕ} (G : SimpleGraph (Fin (2 ^ M))) (π : Equiv.Perm (Fin (2 ^ M)))
    (D : ℕ) (h : maxDegree G ≤ D) (v : Fin (2 ^ M)) : (neighborList G π v).length ≤ D := by
  classical
  unfold neighborList
  rw [Finset.length_sort]
  refine le_trans ?_ h
  unfold maxDegree
  refine le_trans ?_ (le_ciSup (Set.finite_range _).bddAbove (π.symm v))
  rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
  exact le_of_eq (Fintype.card_congr ((π.symm).subtypeEquiv (fun z => Iff.rfl)))

open Classical in
theorem accept_graph (Gs : (m : ℕ) → SimpleGraph (Fin (2 ^ m)))
    (πs : (m : ℕ) → Equiv.Perm (Fin (2 ^ m))) (n M e : ℕ) (hM : 1 ≤ M)
    (hdeg : maxDegree (Gs M) ≤ 2 ^ e) (xin : Bits n) (ψ : QState M) (hψ : Normalized ψ) :
    (circ n M e).accept (joinedOracle Gs πs) xin ψ =
      1 / 2 + adjExpectation (Gs M) (πs M) ψ / 2 ^ (e + 1) := by
  have hd := hdeg_of_maxDegree (Gs M) (πs M) _ hdeg
  rw [accept_circ n M e (joinedOracle Gs πs) (WbG (Gs M) (πs M) e)
    (fun ds hds j _ => oracle_hO Gs πs M e hM ds hds j)
    (fun ds hds j hj => WbG_hW (Gs M) (πs M) e hd ds hds j hj) xin ψ hψ]
  rw [graph_sum (Gs M) (πs M) hd ψ, adjExp_eq]
  rw [show ∀ z : ℂ, (2 * z).re = 2 * z.re from fun z => by simp]
  ring

end GST

set_option autoImplicit false

namespace GST
open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation SignFreeOracle.Separation.Diag

noncomputable def CC (n : ℕ) : StoqCircuit n := circ n (mOf n) (eOf n)

theorem gates_length (n M e : ℕ) : (gates n M e).length = 9 * (M + e) + 3 := by
  simp [gates, onesG, qG, swG, tdG, taG]; ring

theorem log_le (n : ℕ) : Nat.log 2 n ≤ n := Nat.log_le_self 2 n

theorem mOf_le (n : ℕ) : mOf n ≤ 15 * n ^ 5 := by
  unfold mOf
  have h := log_le n
  have : Nat.log 2 n ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left h 2
  calc 15 * n ^ 3 * Nat.log 2 n ^ 2 ≤ 15 * n ^ 3 * n ^ 2 := Nat.mul_le_mul_left _ this
    _ = 15 * n ^ 5 := by ring

theorem size_bound (n : ℕ) :
    n + mOf n + (3 * (mOf n + eOf n) + 5) + (eOf n + 1) ≤ 200 * (n + 1) ^ 5 ∧
      9 * (mOf n + eOf n) + 3 ≤ 200 * (n + 1) ^ 5 := by
  have h1 := mOf_le n
  have h2 : eOf n ≤ n + 1 := by unfold eOf; have := log_le n; omega
  have h3 : n ^ 5 ≤ (n + 1) ^ 5 := Nat.pow_le_pow_left (by omega) 5
  have h4 : n + 1 ≤ (n + 1) ^ 5 := by
    calc n + 1 = (n + 1) ^ 1 := (pow_one _).symm
      _ ≤ (n + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  constructor <;> omega

theorem mOf_pos (n : ℕ) (hn : 2 ≤ n) : 1 ≤ mOf n := by
  unfold mOf
  have := Nat.log_pos (b := 2) (by norm_num) hn
  have : 0 < 15 * n ^ 3 * Nat.log 2 n ^ 2 := by positivity
  omega

theorem pow_eOf_le (n : ℕ) (hn : n ≠ 0) : 2 ^ (eOf n + 1) ≤ 4 * n := by
  unfold eOf
  have := Nat.pow_log_le_self 2 hn
  rw [pow_succ, pow_succ]; omega

theorem lt_pow_eOf (n : ℕ) : 2 * n < 2 ^ (eOf n + 1) := by
  unfold eOf
  have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) n
  rw [pow_succ 2 (Nat.log 2 n + 1)]; omega

theorem main_of_uniform (Gs : (m : ℕ) → SimpleGraph (Fin (2 ^ m)))
    (πs : (m : ℕ) → Equiv.Perm (Fin (2 ^ m))) (hU : UniformStoq CC) :
    graphLang Gs ∈ StoqMA (joinedOracle Gs πs) := by
  refine ⟨fun _ => (3 : ℝ) / 2 ^ 2, fun _ => (9 : ℝ) / 2 ^ 4, Polynomial.C 6,
    Polynomial.C 200 * (Polynomial.X + 1) ^ 5, CC,
    SignFreeOracle.OTMKit.efficientThreshold_dyadic 3 2,
    SignFreeOracle.OTMKit.efficientThreshold_dyadic 9 4, hU, ?_, ?_⟩
  · intro m
    have hs := size_bound m
    refine ⟨by simp, by norm_num, by norm_num, by norm_num, by simp; norm_num, ?_, ?_⟩
    · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_one]
      exact hs.1
    · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_one]
      show (gates _ _ _).length ≤ _
      rw [gates_length]; exact hs.2
  · intro x
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨h1, h2, h3⟩ := hx
      obtain ⟨ψ, hψ, hP⟩ := exists_psi_perron (Gs (mOf x.length)) (πs (mOf x.length))
      refine ⟨ψ, hψ, ?_⟩
      show _ ≤ (circ x.length (mOf x.length) (eOf x.length)).accept _ _ ψ
      rw [accept_graph Gs πs _ _ _ (mOf_pos x.length (by omega)) h2 _ ψ hψ, hP]
      have hb := pow_eOf_le x.length (by omega)
      have hb' : ((2 : ℝ) ^ (eOf x.length + 1)) ≤ 4 * (x.length : ℝ) := by exact_mod_cast hb
      have hpos : (0 : ℝ) < 2 ^ (eOf x.length + 1) := by positivity
      show (3 : ℝ) / 2 ^ 2 ≤ _
      have : (3 : ℝ) / 2 ^ 2 = 1 / 2 + 1 / 4 := by norm_num
      rw [this, add_le_add_iff_left, le_div_iff₀ hpos]
      linarith
    · obtain ⟨h1, h2, h3⟩ := hx
      intro ψ hψ
      show (circ x.length (mOf x.length) (eOf x.length)).accept _ _ ψ ≤ _
      rw [accept_graph Gs πs _ _ _ (mOf_pos x.length (by omega)) h2 _ ψ hψ]
      have hadj := adjExp_le_perron (Gs (mOf x.length)) (πs (mOf x.length)) ψ hψ
      have hb := lt_pow_eOf x.length
      have hb' : 2 * (x.length : ℝ) ≤ ((2 : ℝ) ^ (eOf x.length + 1)) := by exact_mod_cast hb.le
      have hpos : (0 : ℝ) < 2 ^ (eOf x.length + 1) := by positivity
      have hn : (1024 : ℝ) ≤ x.length := by exact_mod_cast h1
      have hs : (32 : ℝ) ≤ Real.sqrt x.length := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
      have hsq : Real.sqrt x.length * Real.sqrt x.length = x.length :=
        Real.mul_self_sqrt (by positivity)
      show _ ≤ (9 : ℝ) / 2 ^ 4
      have : (9 : ℝ) / 2 ^ 4 = 1 / 2 + 1 / 16 := by norm_num
      rw [this, add_le_add_iff_left, div_le_iff₀ hpos]
      nlinarith

end GST

set_option autoImplicit false

namespace GST
open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation SignFreeOracle.Separation.Diag

section
variable {N : ℕ}

theorem do_val (l : List (Fin N)) : (do let a ← l; pure (a : ℕ) : List ℕ) = l.map Fin.val := by
  induction l with
  | nil => rfl
  | cons x l ih => simp_all

theorem code_gX (d : Fin N) (t : ℕ) (ht : t < N) : (gX d t).code = codeNat 0 ++ codeNat t := by
  simp [gX, finOr, ht, StoqGate.code]

theorem code_gToff (d : Fin N) (a b t : ℕ) (ha : a < N) (hb : b < N) (ht : t < N)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    (gToff d a b t).code = codeNat 2 ++ codeNat a ++ codeNat b ++ codeNat t := by
  simp [gToff, ha, hb, ht, hab, hat, hbt, StoqGate.code]

theorem code_gQuery (d : Fin N) (addr : List ℕ) (t : ℕ)
    (h1 : ∀ a ∈ addr, a < N) (h2 : t < N) (h3 : addr.Nodup) (h4 : t ∉ addr) :
    (gQuery d addr t).code = codeNat 3 ++ codeNat addr.length ++ (addr.map codeNat).flatten ++
      codeNat t := by
  have h : (∀ a ∈ addr, a < N) ∧ t < N ∧ addr.Nodup ∧ t ∉ addr := ⟨h1, h2, h3, h4⟩
  have hm : (do let a ← addr.pmap (fun a ha => (⟨a, ha⟩ : Fin N)) h.1; pure (a : ℕ) : List ℕ) =
      addr := by
    rw [do_val, List.map_pmap]; simp [List.pmap_eq_map]
  rw [gQuery, dif_pos h]
  unfold StoqGate.code
  simp only [List.length_pmap]
  rw [hm]

end

section
variable (n M e : ℕ)

def onesW : List Bool :=
  (List.range (2 * (M + e))).flatMap (fun k => codeNat 0 ++ codeNat (iO n M e k))

def addrW (j : ℕ) : List Bool :=
  (List.range M).flatMap (fun k => codeNat (iO n M e k)) ++ codeNat (iT n M e 0) ++
  (List.range e).flatMap (fun k => codeNat (iO n M e (M + k))) ++ codeNat (iT n M e 1) ++
  (List.range (M + e)).flatMap (fun k => codeNat (iD n M e k)) ++
  (List.range j).flatMap (fun k => codeNat (iO n M e (M + e + k))) ++ codeNat (iT n M e 2)

def qW : List Bool :=
  (List.range (M + e + 1)).flatMap (fun j => codeNat 3 ++ codeNat (2 * (M + e) + 3 + j) ++
    addrW n M e j ++ codeNat (iA n M j))

def tdW : List Bool :=
  (List.range (M + e)).flatMap (fun k =>
    codeNat 2 ++ codeNat (ic n M e) ++ codeNat (iA n M k) ++ codeNat (iD n M e k))

def taW : List Bool :=
  (List.range (M + e)).flatMap (fun k =>
    codeNat 2 ++ codeNat (ic n M e) ++ codeNat (iD n M e k) ++ codeNat (iA n M k))

def swW : List Bool :=
  tdW n M e ++ taW n M e ++ tdW n M e ++
    (codeNat 2 ++ codeNat (ic n M e) ++ codeNat (iA n M (M + e)) ++ codeNat (ib n M))

def codeW : List Bool :=
  codeNat n ++ codeNat M ++ codeNat (3 * (M + e) + 5) ++ codeNat (e + 1) ++ codeNat (ic n M e) ++
    codeNat (9 * (M + e) + 3) ++
    (onesW n M e ++ qW n M e ++ swW n M e ++ qW n M e ++ onesW n M e)

theorem flatten_map_range {α : Type} (K : ℕ) (B : ℕ → α) (cd : α → List Bool)
    (w : ℕ → List Bool) (h : ∀ k < K, cd (B k) = w k) :
    (((List.range K).map B).map cd).flatten = (List.range K).flatMap w := by
  rw [List.map_map, ← List.flatMap_def]
  apply List.flatMap_congr
  intro k hk; simp only [List.mem_range] at hk; exact h k hk

theorem addr_length (j : ℕ) : (addr n M e j).length = 2 * (M + e) + 3 + j := by
  simp [addr]; ring

theorem addr_code (j : ℕ) : ((addr n M e j).map codeNat).flatten = addrW n M e j := by
  simp [addr, addrW, List.flatMap_def, List.map_map, Function.comp_def]

theorem circ_code : (circ n M e).code = codeW n M e := by
  unfold StoqCircuit.code codeW
  have hlen : (circ n M e).gates.length = 9 * (M + e) + 3 := gates_length n M e
  rw [hlen]
  congr 1
  show ((gates n M e).map StoqGate.code).flatten = _
  simp only [gates, swG, List.map_append, List.flatten_append, List.map_cons, List.map_nil,
    List.flatten_cons, List.flatten_nil, List.append_nil]
  have h1 : ((onesG n M e).map StoqGate.code).flatten = onesW n M e :=
    flatten_map_range _ _ _ _ (fun k hk => code_gX _ _ (by unfold iO NN; omega))
  have h2 : ((qG n M e).map StoqGate.code).flatten = qW n M e :=
    flatten_map_range _ _ _ _ (fun j hj => by
      rw [code_gQuery _ _ _ (addr_lt n M e j (by omega)) (by unfold iA NN; omega)
        (addr_nodup n M e j (by omega)) (iA_not_mem_addr n M e j j (by omega)),
        addr_length, addr_code])
  have h3 : ((tdG n M e).map StoqGate.code).flatten = tdW n M e :=
    flatten_map_range _ _ _ _ (fun k hk => by
      rw [code_gToff _ _ _ _ (ic_lt n M e) (by unfold iA NN; omega) (iD_lt n M e k hk)
        (by unfold ic iA; omega) (iD_ne_ic n M e k hk).symm (iD_ne_iA n M e k k hk (by omega)).symm])
  have h4 : ((taG n M e).map StoqGate.code).flatten = taW n M e :=
    flatten_map_range _ _ _ _ (fun k hk => by
      rw [code_gToff _ _ _ _ (ic_lt n M e) (iD_lt n M e k hk) (by unfold iA NN; omega)
        (iD_ne_ic n M e k hk).symm (by unfold ic iA; omega) (iD_ne_iA n M e k k hk (by omega))])
  have h5 : (gToff (dflt n M e) (ic n M e) (iA n M (M + e)) (ib n M)).code =
      codeNat 2 ++ codeNat (ic n M e) ++ codeNat (iA n M (M + e)) ++ codeNat (ib n M) :=
    code_gToff _ _ _ _ (ic_lt n M e) (by unfold iA NN; omega) (by unfold ib NN; omega)
      (by unfold ic iA; omega) (by unfold ic ib; omega) (by unfold iA ib; omega)
  rw [h1, h2, h3, h4, h5]
  simp only [swW, List.append_assoc]

end
end GST

set_option autoImplicit false

namespace GST
open OAI.RationalHitting.StackLanguage (Unary BitWord Coding)

abbrev PP {A B : Type} [Coding A] [Coding B] (f : A → B) : Prop :=
  OAI.RationalHitting.StackLanguage.Poly f

section
variable {A : Type} [Coding A]

theorem P_uc (c : ℕ) : PP (fun _ : A => (⟨c⟩ : Unary)) :=
  OAI.RationalHitting.StackLanguage.Poly.const _

theorem P_add {f g : A → Unary} (hf : PP f) (hg : PP g) :
    PP (fun a => (⟨(f a).val + (g a).val⟩ : Unary)) :=
  OAI.RationalHitting.StackLanguage.Poly.unaryAdd.comp (hf.pair hg)

theorem P_mul {f g : A → Unary} (hf : PP f) (hg : PP g) :
    PP (fun a => (⟨(f a).val * (g a).val⟩ : Unary)) :=
  OAI.RationalHitting.StackLanguage.Poly.unaryMul.comp (hf.pair hg)

theorem P_sub {f g : A → Unary} (hf : PP f) (hg : PP g) :
    PP (fun a => (⟨(f a).val - (g a).val⟩ : Unary)) :=
  OAI.RationalHitting.StackLanguage.Poly.unarySub.comp (hf.pair hg)

theorem P_lt {f g : A → Unary} (hf : PP f) (hg : PP g) :
    PP (fun a => decide ((f a).val < (g a).val)) :=
  OAI.RationalHitting.StackLanguage.Poly.unaryLt.comp (hf.pair hg)

theorem P_pow {f : A → Unary} (hf : PP f) (k : ℕ) : PP (fun a => (⟨(f a).val ^ k⟩ : Unary)) :=
  (OAI.RationalHitting.StackLanguage.Poly.unaryPow k).comp hf

theorem P_log {f : A → Unary} (hf : PP f) : PP (fun a => (⟨Nat.log 2 (f a).val⟩ : Unary)) :=
  OAI.RationalHitting.StackLanguage.Poly.unaryLogTwo.comp hf

theorem P_cond {B : Type} [Coding B] {c : A → Bool} {f g : A → B} (hc : PP c) (hf : PP f)
    (hg : PP g) : PP (fun a => if c a then f a else g a) :=
  OAI.RationalHitting.StackLanguage.Poly.cond hc hf hg

theorem P_wapp {f g : A → BitWord} (hf : PP f) (hg : PP g) :
    PP (fun a => (⟨(f a).val ++ (g a).val⟩ : BitWord)) :=
  OAI.RationalHitting.StackLanguage.Poly.wordAppend.comp (hf.pair hg)

theorem P_u2w : PP (fun u : Unary => (⟨List.replicate u.val true⟩ : BitWord)) :=
  (OAI.RationalHitting.StackLanguage.Feasible.id OAI.RationalHitting.StackLanguage.unaryCode).recode
    _ _ _ Unary.val (fun _ => rfl) (fun _ => rfl)

theorem P_cn {f : A → Unary} (hf : PP f) : PP (fun a => (⟨SignFreeOracle.Separation.codeNat (f a).val⟩ : BitWord)) :=
  P_wapp (P_u2w.comp hf) (OAI.RationalHitting.StackLanguage.Poly.const _)

theorem P_range {n : A → Unary} {f : A × Unary → BitWord} (hn : PP n) (hf : PP f) :
    PP (fun a => (⟨(List.range (n a).val).flatMap (fun i => (f (a, ⟨i⟩)).val)⟩ : BitWord)) :=
  OAI.RationalHitting.StackLanguage.Poly.wordRange (n := fun a => (n a).val) hn hf

theorem P_fst {B : Type} [Coding B] : PP (fun a : A × B => a.1) :=
  OAI.RationalHitting.StackLanguage.Poly.fst

theorem P_snd {B : Type} [Coding B] : PP (fun a : A × B => a.2) :=
  OAI.RationalHitting.StackLanguage.Poly.snd

variable {fn fk : A → Unary}

theorem P_M (hn : PP fn) : PP (fun a => (⟨SignFreeOracle.Separation.Diag.mOf (fn a).val⟩ : Unary)) := by
  unfold SignFreeOracle.Separation.Diag.mOf
  exact P_mul (P_mul (P_uc 15) (P_pow hn 3)) (P_pow (P_log hn) 2)

theorem P_E (hn : PP fn) : PP (fun a => (⟨SignFreeOracle.Separation.Diag.eOf (fn a).val⟩ : Unary)) := by
  unfold SignFreeOracle.Separation.Diag.eOf
  exact P_add (P_log hn) (P_uc 1)

theorem P_iO (hn : PP fn) (hk : PP fk) :
    PP (fun a => (⟨iO (fn a).val (SignFreeOracle.Separation.Diag.mOf (fn a).val) (SignFreeOracle.Separation.Diag.eOf (fn a).val) (fk a).val⟩ : Unary)) := by
  unfold iO
  exact P_add (P_add (P_add (P_add hn (P_mul (P_uc 2) (P_M hn))) (P_E hn)) (P_uc 5)) hk

theorem P_iT (hn : PP fn) (s : ℕ) :
    PP (fun a => (⟨iT (fn a).val (SignFreeOracle.Separation.Diag.mOf (fn a).val) (SignFreeOracle.Separation.Diag.eOf (fn a).val) s⟩ : Unary)) := by
  unfold iT
  exact P_add (P_add (P_add (P_add hn (P_mul (P_uc 2) (P_M hn))) (P_E hn)) (P_uc 2)) (P_uc s)

theorem P_iA (hn : PP fn) (hk : PP fk) :
    PP (fun a => (⟨iA (fn a).val (SignFreeOracle.Separation.Diag.mOf (fn a).val) (fk a).val⟩ : Unary)) := by
  unfold iA
  exact P_add (P_add (P_add hn (P_M hn)) (P_uc 1)) hk

theorem P_ic (hn : PP fn) :
    PP (fun a => (⟨ic (fn a).val (SignFreeOracle.Separation.Diag.mOf (fn a).val) (SignFreeOracle.Separation.Diag.eOf (fn a).val)⟩ : Unary)) := by
  unfold ic
  exact P_add (P_add (P_add hn (P_mul (P_uc 4) (P_M hn))) (P_mul (P_uc 3) (P_E hn))) (P_uc 5)

theorem P_ib (hn : PP fn) : PP (fun a => (⟨ib (fn a).val (SignFreeOracle.Separation.Diag.mOf (fn a).val)⟩ : Unary)) := by
  unfold ib
  exact P_add hn (P_M hn)

theorem P_iD (hn : PP fn) (hk : PP fk) :
    PP (fun a => (⟨iD (fn a).val (SignFreeOracle.Separation.Diag.mOf (fn a).val) (SignFreeOracle.Separation.Diag.eOf (fn a).val) (fk a).val⟩ : Unary)) := by
  have h := P_cond (P_lt hk (P_M hn)) (P_add hn hk)
    (P_add (P_add (P_add (P_add hn (P_mul (P_uc 4) (P_M hn))) (P_mul (P_uc 3) (P_E hn)))
      (P_uc 6)) (P_sub hk (P_M hn)))
  refine h.of_eq ?_
  intro a
  unfold iD
  by_cases hh : (fk a).val < SignFreeOracle.Separation.Diag.mOf (fn a).val
  · simp [hh]
  · simp [hh]

end
end GST

set_option autoImplicit false

namespace GST
open OAI.RationalHitting.StackLanguage (Unary BitWord Coding)
open SignFreeOracle.Separation SignFreeOracle.Separation.Diag

abbrev A1 := Unary × Unary
abbrev A2 := (Unary × Unary) × Unary

theorem P_onesW : PP (fun a : Unary => (⟨onesW a.val (mOf a.val) (eOf a.val)⟩ : BitWord)) := by
  have hn : PP (fun a : Unary => a) := OAI.RationalHitting.StackLanguage.Poly.id
  have h := P_range (n := fun a : Unary => (⟨2 * (mOf a.val + eOf a.val)⟩ : Unary))
    (f := fun x : A1 => (⟨codeNat 0 ++ codeNat (iO x.1.val (mOf x.1.val) (eOf x.1.val) x.2.val)⟩ : BitWord))
    (P_mul (P_uc 2) (P_add (P_M hn) (P_E hn)))
    (P_wapp (P_cn (P_uc 0)) (P_cn (P_iO (fn := fun x : A1 => x.1) (fk := fun x : A1 => x.2) P_fst P_snd)))
  exact h.of_eq (fun a => rfl)

theorem P_addrW : PP (fun x : A1 =>
    (⟨addrW x.1.val (mOf x.1.val) (eOf x.1.val) x.2.val⟩ : BitWord)) := by
  have hn : PP (fun x : A1 => x.1) := P_fst
  have hj : PP (fun x : A1 => x.2) := P_snd
  have hn2 : PP (fun y : A2 => y.1.1) := P_fst.comp P_fst
  have hk2 : PP (fun y : A2 => y.2) := P_snd
  have r1 := P_range (n := fun x : A1 => (⟨mOf x.1.val⟩ : Unary))
    (f := fun y : A2 => (⟨codeNat (iO y.1.1.val (mOf y.1.1.val) (eOf y.1.1.val) y.2.val)⟩ : BitWord))
    (P_M hn) (P_cn (P_iO hn2 hk2))
  have r2 := P_range (n := fun x : A1 => (⟨eOf x.1.val⟩ : Unary))
    (f := fun y : A2 => (⟨codeNat (iO y.1.1.val (mOf y.1.1.val) (eOf y.1.1.val)
      (mOf y.1.1.val + y.2.val))⟩ : BitWord))
    (P_E hn) (P_cn (P_iO hn2 (P_add (P_M hn2) hk2)))
  have r3 := P_range (n := fun x : A1 => (⟨mOf x.1.val + eOf x.1.val⟩ : Unary))
    (f := fun y : A2 => (⟨codeNat (iD y.1.1.val (mOf y.1.1.val) (eOf y.1.1.val) y.2.val)⟩ : BitWord))
    (P_add (P_M hn) (P_E hn)) (P_cn (P_iD hn2 hk2))
  have r4 := P_range (n := fun x : A1 => x.2)
    (f := fun y : A2 => (⟨codeNat (iO y.1.1.val (mOf y.1.1.val) (eOf y.1.1.val)
      (mOf y.1.1.val + eOf y.1.1.val + y.2.val))⟩ : BitWord))
    hj (P_cn (P_iO hn2 (P_add (P_add (P_M hn2) (P_E hn2)) hk2)))
  have t0 := P_cn (P_iT hn 0)
  have t1 := P_cn (P_iT hn 1)
  have t2 := P_cn (P_iT hn 2)
  have h := P_wapp (P_wapp (P_wapp (P_wapp (P_wapp (P_wapp r1 t0) r2) t1) r3) r4) t2
  exact h.of_eq (fun x => rfl)

theorem P_qW : PP (fun a : Unary => (⟨qW a.val (mOf a.val) (eOf a.val)⟩ : BitWord)) := by
  have hn : PP (fun a : Unary => a) := OAI.RationalHitting.StackLanguage.Poly.id
  have hn1 : PP (fun x : A1 => x.1) := P_fst
  have hj1 : PP (fun x : A1 => x.2) := P_snd
  have h := P_range (n := fun a : Unary => (⟨mOf a.val + eOf a.val + 1⟩ : Unary))
    (f := fun x : A1 => (⟨codeNat 3 ++ codeNat (2 * (mOf x.1.val + eOf x.1.val) + 3 + x.2.val) ++
      addrW x.1.val (mOf x.1.val) (eOf x.1.val) x.2.val ++
      codeNat (iA x.1.val (mOf x.1.val) x.2.val)⟩ : BitWord))
    (P_add (P_add (P_M hn) (P_E hn)) (P_uc 1))
    (P_wapp (P_wapp (P_wapp (P_cn (P_uc 3))
      (P_cn (P_add (P_add (P_mul (P_uc 2) (P_add (P_M hn1) (P_E hn1))) (P_uc 3)) hj1)))
      P_addrW) (P_cn (P_iA hn1 hj1)))
  exact h.of_eq (fun a => rfl)

theorem P_tdW : PP (fun a : Unary => (⟨tdW a.val (mOf a.val) (eOf a.val)⟩ : BitWord)) := by
  have hn : PP (fun a : Unary => a) := OAI.RationalHitting.StackLanguage.Poly.id
  have hn1 : PP (fun x : A1 => x.1) := P_fst
  have hk1 : PP (fun x : A1 => x.2) := P_snd
  have h := P_range (n := fun a : Unary => (⟨mOf a.val + eOf a.val⟩ : Unary))
    (f := fun x : A1 => (⟨codeNat 2 ++ codeNat (ic x.1.val (mOf x.1.val) (eOf x.1.val)) ++
      codeNat (iA x.1.val (mOf x.1.val) x.2.val) ++
      codeNat (iD x.1.val (mOf x.1.val) (eOf x.1.val) x.2.val)⟩ : BitWord))
    (P_add (P_M hn) (P_E hn))
    (P_wapp (P_wapp (P_wapp (P_cn (P_uc 2)) (P_cn (P_ic hn1))) (P_cn (P_iA hn1 hk1)))
      (P_cn (P_iD hn1 hk1)))
  exact h.of_eq (fun a => rfl)

theorem P_taW : PP (fun a : Unary => (⟨taW a.val (mOf a.val) (eOf a.val)⟩ : BitWord)) := by
  have hn : PP (fun a : Unary => a) := OAI.RationalHitting.StackLanguage.Poly.id
  have hn1 : PP (fun x : A1 => x.1) := P_fst
  have hk1 : PP (fun x : A1 => x.2) := P_snd
  have h := P_range (n := fun a : Unary => (⟨mOf a.val + eOf a.val⟩ : Unary))
    (f := fun x : A1 => (⟨codeNat 2 ++ codeNat (ic x.1.val (mOf x.1.val) (eOf x.1.val)) ++
      codeNat (iD x.1.val (mOf x.1.val) (eOf x.1.val) x.2.val) ++
      codeNat (iA x.1.val (mOf x.1.val) x.2.val)⟩ : BitWord))
    (P_add (P_M hn) (P_E hn))
    (P_wapp (P_wapp (P_wapp (P_cn (P_uc 2)) (P_cn (P_ic hn1))) (P_cn (P_iD hn1 hk1)))
      (P_cn (P_iA hn1 hk1)))
  exact h.of_eq (fun a => rfl)

theorem P_codeW : PP (fun a : Unary => (⟨codeW a.val (mOf a.val) (eOf a.val)⟩ : BitWord)) := by
  have hn : PP (fun a : Unary => a) := OAI.RationalHitting.StackLanguage.Poly.id
  have hsw := P_wapp (P_wapp (P_wapp P_tdW P_taW) P_tdW)
    (P_wapp (P_wapp (P_wapp (P_cn (P_uc 2)) (P_cn (P_ic hn)))
      (P_cn (P_iA (fk := fun a : Unary => (⟨mOf a.val + eOf a.val⟩ : Unary)) hn
        (P_add (P_M hn) (P_E hn))))) (P_cn (P_ib hn)))
  have hg := P_wapp (P_wapp (P_wapp (P_wapp P_onesW P_qW) hsw) P_qW) P_onesW
  have hh := P_wapp (P_wapp (P_wapp (P_wapp (P_wapp (P_wapp (P_cn hn) (P_cn (P_M hn)))
    (P_cn (P_add (P_mul (P_uc 3) (P_add (P_M hn) (P_E hn))) (P_uc 5))))
    (P_cn (P_add (P_E hn) (P_uc 1)))) (P_cn (P_ic hn)))
    (P_cn (P_add (P_mul (P_uc 9) (P_add (P_M hn) (P_E hn))) (P_uc 3)))) hg
  exact hh.of_eq (fun a => rfl)

end GST

set_option autoImplicit false

namespace GST
open SignFreeOracle.Separation SignFreeOracle.Separation.Diag

theorem uniform_CC : UniformStoq CC := by
  have hf : OAI.RationalHitting.StackLanguage.Poly
      (fun n : OAI.RationalHitting.StackLanguage.Unary =>
        (⟨(CC n.val).code⟩ : OAI.RationalHitting.StackLanguage.BitWord)) :=
    P_codeW.of_eq (fun a => by rw [CC, circ_code])
  obtain ⟨M, p, h⟩ := SignFreeOracle.OTMKit.otm_of_poly_unary (fun n => (CC n).code) hf
  exact ⟨M, p, fun m => h (fun _ => false) m⟩

end GST

theorem solution (Gs : (m : ℕ) → SimpleGraph (Fin (2 ^ m)))
    (πs : (m : ℕ) → Equiv.Perm (Fin (2 ^ m))) :
    SignFreeOracle.Separation.Diag.graphLang Gs ∈
      SignFreeOracle.Separation.StoqMA (SignFreeOracle.Separation.Diag.joinedOracle Gs πs) :=
  GST.main_of_uniform Gs πs GST.uniform_CC

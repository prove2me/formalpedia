-- Prove2me | solution 1 for APSCounting893.Main.normalized_implicit_root_coefficient_access_with_retained_oracle
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T01:41:31.327903+00:00
-- url     : https://prove2.me/submissions/7c6c6047-e4bb-4ff0-9efc-46e545eb1e1c

import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_a0.hex_0c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_BinaryDiv
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.Commute
import Mathlib.Data.Finsupp.Basic
import Theorems.hex_5b.hex_c2.Thm_APSCounting893_Main_implicit_root_numerator_coefficient_access_with_retained_oracle
import Theorems.hex_29.hex_7b.Thm_APSCounting893_Main_normalized_implicit_root_coefficient_formula
import Theorems.hex_08.hex_29.Thm_APSCounting893_Main_uniform_rational_formula_with_retained_oracle
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def boundedBinarySum (n : Word → ℕ) (term : Word × ℕ → ℕ) (x : Word) : ℕ :=
  ((List.range (min (n x) x.length)).map (fun i=>term (x,i))).sum
lemma native_bounded_sum_range :
    ComputableTidilyInPolyTime List.range encUnary (encList encNat) := by
  have h:=(map unary_to_binary).comp range
  apply h.of_enc_eq
  intro n
  congr 1
  exact (List.map_id (List.range n)).symm
lemma native_boundedBinarySum (n : Word → ℕ) (term : Word × ℕ → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (ht : ComputableTidilyInPolyTime term (encPair encBits encNat) encNat) :
    ComputableTidilyInPolyTime (boundedBinarySum n term) encBits encNat := by
  have hLength:=unary_to_binary.comp length_bits
  have hClamp : ComputableTidilyInPolyTime (fun x=>min (n x) x.length) encBits encNat := by
    apply (ite_decide (binary_le' hn hLength) hn hLength).of_enc_eq
    intro x
    by_cases hx : n x ≤ x.length
    · simp only [Function.comp_apply,hx,ite_true,min_eq_left hx]
    · simp only [Function.comp_apply,hx,ite_false,min_eq_right (by omega : x.length ≤ n x)]
  have hUnary:=binary_to_unary_bounded hClamp length_bits (fun x=>Nat.min_le_right _ _)
  exact binary_sum.comp (mapWithInput (native_bounded_sum_range.comp hUnary) ht)
lemma boundedBinarySum_of_le (n : Word → ℕ) (term : Word × ℕ → ℕ)
    (x : Word) (hn : n x ≤ x.length) :
    boundedBinarySum n term x=∑ i : Fin (n x),term (x,i.val) := by
  unfold boundedBinarySum
  rw [min_eq_left hn]
  have h (m : ℕ) : ((List.range m).map (fun i=>term (x,i))).sum=
      ∑ i∈Finset.range m,term (x,i) := by
    induction m with
    | zero=>simp
    | succ m hm=>
      simp only [List.range_succ,List.map_append,List.map_singleton,List.sum_append,List.sum_cons,
        List.sum_nil,add_zero,Finset.sum_range_succ,hm]
  rw [h]
  exact (Fin.sum_univ_eq_sum_range (fun i=>term (x,i)) (n x)).symm
end APSCounting893.Main
end Component_0

section Component_1

set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def boundedKroneckerPower (q : Word × (ℕ × ℕ)) : ℕ := q.2.1^(min q.2.2 q.1.length)
lemma native_boundedKroneckerPower :
    ComputableTidilyInPolyTime boundedKroneckerPower (encPair encBits (encPair encNat encNat)) encNat := by
  have hi := id' (encIn:=encPair encBits (encPair encNat encNat))
  have hlen := length_bits.comp hi.fst'
  have hindex := hi.snd'.snd'
  have hlength := unary_to_binary.comp hlen
  have hclamp := ite_decide (binary_le' hindex hlength) hindex hlength
  have hclamp' : ComputableTidilyInPolyTime (fun q : Word × (ℕ × ℕ)=>min q.2.2 q.1.length)
      (encPair encBits (encPair encNat encNat)) encNat := by
    apply hclamp.of_enc_eq
    intro q
    by_cases hq : q.2.2 ≤ q.1.length
    · simp only [Function.comp_apply,hq,ite_true,min_eq_left hq]
    · simp only [Function.comp_apply,hq,ite_false,min_eq_right (by omega : q.1.length ≤ q.2.2)]
  have he := binary_to_unary_bounded hclamp' hlen (fun q=>Nat.min_le_right _ _)
  exact (binary_pow' hi.snd'.fst' he).of_enc_eq (fun _=>rfl)
lemma boundedKroneckerPower_of_le (x : Word) (B i : ℕ) (hi : i ≤ x.length) :
    boundedKroneckerPower (x,(B,i))=B^i := by simp only [boundedKroneckerPower,min_eq_left hi]
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def implicitMultiBase (N : Word → ℕ) (x : Word) : ℕ:=2*N x+1
def implicitMultiDigit (N : Word → ℕ) (q : Word × ℕ) : ℕ :=
  ofBits (dropFrame q.1)/
    boundedKroneckerPower (unframe q.1,(implicitMultiBase N (unframe q.1),q.2))%
      implicitMultiBase N (unframe q.1)
lemma native_implicitMultiBase (N : Word → ℕ)
    (hN : ComputableTidilyInPolyTime N encBits encNat) :
    ComputableTidilyInPolyTime (implicitMultiBase N) encBits encNat :=
  binary_add' (binary_mul' (const 2) hN) (const 1)
lemma native_implicitMultiDigit (N : Word → ℕ)
    (hN : ComputableTidilyInPolyTime N encBits encNat) :
    ComputableTidilyInPolyTime (implicitMultiDigit N) (encPair encBits encNat) encNat := by
  have hx:=fst encBits encNat
  have hRoot:=ComputableTidilyInPolyTime.unframe.comp hx
  have hBase:=(native_implicitMultiBase N hN).comp hRoot
  have hPow:=native_boundedKroneckerPower.comp (hRoot.prod (hBase.prod (snd encBits encNat)))
  exact binary_mod' (binary_div' (bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp hx)) hPow) hBase
def implicitMultiWeight (n N : Word → ℕ) (w : Word) : ℕ :=
  boundedBinarySum (fun u=>n (unframe u)) (implicitMultiDigit N) w
lemma native_implicitMultiWeight (n N : Word → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hN : ComputableTidilyInPolyTime N encBits encNat) :
    ComputableTidilyInPolyTime (implicitMultiWeight n N) encBits encNat :=
  native_boundedBinarySum _ _ (hn.comp ComputableTidilyInPolyTime.unframe) (native_implicitMultiDigit N hN)
def rootNumeratorRadix (n d N : Word → ℕ) (x : Word) : ℕ :=
  2+2*N x*(d x+1)+n x*d x
lemma native_rootNumeratorRadix (n d N : Word → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hd : ComputableTidilyInPolyTime d encBits encNat)
    (hN : ComputableTidilyInPolyTime N encBits encNat) :
    ComputableTidilyInPolyTime (rootNumeratorRadix n d N) encBits encNat :=
  binary_add' (binary_add' (const 2)
    (binary_mul' (binary_mul' (const 2) hN) (binary_add' hd (const 1)))) (binary_mul' hn hd)
def implicitExponentCodeTerm (n d N : Word → ℕ) (q : Word × ℕ) : ℕ :=
  implicitMultiDigit N q*
    boundedKroneckerPower (unframe q.1,(rootNumeratorRadix n d N (unframe q.1),q.2))
lemma native_implicitExponentCodeTerm (n d N : Word → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hd : ComputableTidilyInPolyTime d encBits encNat)
    (hN : ComputableTidilyInPolyTime N encBits encNat) :
    ComputableTidilyInPolyTime (implicitExponentCodeTerm n d N) (encPair encBits encNat) encNat := by
  have hRoot:=ComputableTidilyInPolyTime.unframe.comp (fst encBits encNat)
  have hBase:=(native_rootNumeratorRadix n d N hn hd hN).comp hRoot
  exact binary_mul' (native_implicitMultiDigit N hN)
    (native_boundedKroneckerPower.comp (hRoot.prod (hBase.prod (snd encBits encNat))))
def implicitExponentCode (n d N : Word → ℕ) (w : Word) : ℕ :=
  N (unframe w)+rootNumeratorRadix n d N (unframe w)*
    boundedBinarySum (fun u=>n (unframe u)) (implicitExponentCodeTerm n d N) w
lemma native_implicitExponentCode (n d N : Word → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hd : ComputableTidilyInPolyTime d encBits encNat)
    (hN : ComputableTidilyInPolyTime N encBits encNat) :
    ComputableTidilyInPolyTime (implicitExponentCode n d N) encBits encNat :=
  binary_add' (hN.comp ComputableTidilyInPolyTime.unframe)
    (binary_mul' ((native_rootNumeratorRadix n d N hn hd hN).comp ComputableTidilyInPolyTime.unframe)
      (native_boundedBinarySum _ _ (hn.comp ComputableTidilyInPolyTime.unframe)
        (native_implicitExponentCodeTerm n d N hn hd hN)))
def implicitMultiCount (n N : Word → ℕ) (x : Word) : ℕ :=
  boundedKroneckerPower (x,(implicitMultiBase N x,n x))
lemma native_implicitMultiCount (n N : Word → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hN : ComputableTidilyInPolyTime N encBits encNat) :
    ComputableTidilyInPolyTime (implicitMultiCount n N) encBits encNat :=
  native_boundedKroneckerPower.comp ((id' (encIn:=encBits)).prod ((native_implicitMultiBase N hN).prod hn))
end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_getElem_binary {α γ : Type} (encA : α ↪ Word) (encI : γ ↪ Word)
    (list : γ → List α) (index : γ → ℕ) (fallback : α)
    (hl : ComputableTidilyInPolyTime list encI (encList encA))
    (hi : ComputableTidilyInPolyTime index encI encNat) :
    ComputableTidilyInPolyTime (fun x => (list x)[index x]?) encI (encOption encA) := by
  have hlen := unary_to_binary.comp ((length_list encA).comp hl)
  have hguard := binary_lt' hi hlen
  have hget := (optionSome encA).comp (listGetD_binary fallback hl hi)
  have hh := hguard.ite_decide hget (const (none : Option α))
  apply hh.of_enc_eq
  intro x
  by_cases h : index x < (list x).length
  · simp [h,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
  · simp [h,List.getElem?_eq_none (by omega : (list x).length ≤ index x)]

end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
abbrev FormulaDescriptor := ℕ × (ℕ × Word)
def encFormulaDescriptor : FormulaDescriptor ↪ Word := encPair encNat (encPair encNat encBits)
def fixedDescriptorDispatch (m : ℕ) (root : FormulaDescriptor)
    (children : Fin m → List ℕ → FormulaDescriptor) (path : List ℕ) : FormulaDescriptor :=
  if path.isEmpty then root else
    ((List.ofFn (fun i=>children i path.tail))[path.headD 0]?).getD (0,(0,[]))
lemma native_fixedDescriptorDispatch (m : ℕ) (root : FormulaDescriptor)
    (children : Fin m → List ℕ → FormulaDescriptor)
    (hChildren : ∀ i,ComputableTidilyInPolyTime (children i) (encList encNat) encFormulaDescriptor) :
    ComputableTidilyInPolyTime (fixedDescriptorDispatch m root children)
      (encList encNat) encFormulaDescriptor := by
  have hcs:=mapConst (List.finRange m) (fun i _=>(hChildren i).comp (tail (encA:=encNat)))
  have hget:=native_getElem_binary encFormulaDescriptor _ _ _ (0,(0,[])) hcs (headD (encA:=encNat) 0)
  have hval:=optionGetDWithInput hget (const (0,(0,[])))
  have hh:=(listIsEmpty (encA:=encNat)).cond (const root) hval
  exact hh.of_enc_eq (fun path=>by simp only [fixedDescriptorDispatch,List.ofFn_eq_map];rfl)
end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime ConstantFreeRationalFormula
def aggregationFormulaDescriptor (N : Word → ℕ) (tag : ℕ)
    (source : Word × ℕ → Word)
    (describe : Word × List ℕ → ℕ × (ℕ × Word)) (q : Word × List ℕ) : ℕ × (ℕ × Word) :=
  if q.2.isEmpty then (tag,(N q.1,[]))
  else if q.2.headD 0 < N q.1 then describe (source (q.1,q.2.headD 0),q.2.tail)
    else (0,(0,[]))
lemma native_aggregationFormulaDescriptor (N : Word → ℕ) (tag : ℕ)
    (source : Word × ℕ → Word)
    (describe : Word × List ℕ → ℕ × (ℕ × Word))
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hSource : ComputableTidilyInPolyTime source (encPair encBits encNat) encBits)
    (hDescribe : ComputableTidilyInPolyTime describe
      (encPair encBits (encList encNat)) encFormulaDescriptor) :
    ComputableTidilyInPolyTime (aggregationFormulaDescriptor N tag source describe)
      (encPair encBits (encList encNat)) encFormulaDescriptor := by
  have hx:=fst encBits (encList encNat)
  have hp:=snd encBits (encList encNat)
  have hn:=hN.comp hx
  have hi:=(headD (encA:=encNat) (encL:=encList encNat) 0).comp hp
  have ht:=(tail (encA:=encNat) (encL:=encList encNat)).comp hp
  have hz:=((listIsEmpty (encA:=encNat) (encL:=encList encNat)).comp hp)
  have hRoot:=(const (encMid:=encNat) tag).prod (hn.prod (const (encMid:=encBits) ([] : Word)))
  have hChild:=hDescribe.comp ((hSource.comp (hx.prod hi)).prod ht)
  exact (hz.cond hRoot ((ite_decide (binary_lt' hi hn) hChild
    (const (encMid:=encFormulaDescriptor) (0,(0,([] : Word))))))).of_enc_eq (fun _=>rfl)
lemma uniform_rational_formula_sum (N : Word → ℕ) (source : Word × ℕ → Word)
    (f : Word → ConstantFreeRationalFormula Word)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hSource : ComputableTidilyInPolyTime source (encPair encBits encNat) encBits)
    (hF : UniformRationalFormulaFamily f) :
    UniformRationalFormulaFamily (fun x=>.sum (N x) (fun i=>f (source (x,i.val)))) := by
  obtain ⟨describe,hDescribe,hSpec⟩:=hF
  refine ⟨aggregationFormulaDescriptor N 5 source describe,
    (native_aggregationFormulaDescriptor N 5 source describe hN hSource hDescribe.tidy).computableInPolyTime,?_⟩
  intro x path
  cases path with
  | nil=>rfl
  | cons j js=>
    by_cases h : j < N x
    · simp [aggregationFormulaDescriptor,atPath,child,descriptor,h,hSpec]
    · simp [aggregationFormulaDescriptor,atPath,child,descriptor,h]
lemma uniform_rational_formula_prod (N : Word → ℕ) (source : Word × ℕ → Word)
    (f : Word → ConstantFreeRationalFormula Word)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hSource : ComputableTidilyInPolyTime source (encPair encBits encNat) encBits)
    (hF : UniformRationalFormulaFamily f) :
    UniformRationalFormulaFamily (fun x=>.prod (N x) (fun i=>f (source (x,i.val)))) := by
  obtain ⟨describe,hDescribe,hSpec⟩:=hF
  refine ⟨aggregationFormulaDescriptor N 6 source describe,
    (native_aggregationFormulaDescriptor N 6 source describe hN hSource hDescribe.tidy).computableInPolyTime,?_⟩
  intro x path
  cases path with
  | nil=>rfl
  | cons j js=>
    by_cases h : j < N x
    · simp [aggregationFormulaDescriptor,atPath,child,descriptor,h,hSpec]
    · simp [aggregationFormulaDescriptor,atPath,child,descriptor,h]
end APSCounting893.Main
end Component_5

section Component_6
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime ConstantFreeRationalFormula
lemma uniform_rational_formula_one : UniformRationalFormulaFamily (fun _ : Word=>.one) := by
  let describe : Word × List ℕ → FormulaDescriptor:=fun q=>
    if q.2.isEmpty then (2,(0,[])) else (0,(0,[]))
  have hNil:=(listIsEmpty (encA:=encNat) (encL:=encList encNat)).comp (snd encBits (encList encNat))
  refine ⟨describe,(hNil.cond (const (encMid:=encFormulaDescriptor) (2,(0,([] : Word))))
    (const (encMid:=encFormulaDescriptor) (0,(0,([] : Word))))).computableInPolyTime,?_⟩
  intro x path
  cases path <;> simp [describe,atPath,descriptor,child]
def unaryFormulaDescriptor (tag : ℕ)
    (describe : Word × List ℕ → FormulaDescriptor) (q : Word × List ℕ) : FormulaDescriptor :=
  aggregationFormulaDescriptor (fun _=>1) tag (fun p : Word × ℕ=>p.1) describe q
lemma native_unaryFormulaDescriptor (tag : ℕ) (describe : Word × List ℕ → FormulaDescriptor)
    (hDescribe : ComputableTidilyInPolyTime describe
      (encPair encBits (encList encNat)) encFormulaDescriptor) :
    ComputableTidilyInPolyTime (unaryFormulaDescriptor tag describe)
      (encPair encBits (encList encNat)) encFormulaDescriptor :=
  native_aggregationFormulaDescriptor (fun _=>1) tag (fun p : Word × ℕ=>p.1)
    describe (const 1) (fst encBits encNat) hDescribe
lemma uniform_rational_formula_neg (f : Word → ConstantFreeRationalFormula Word)
    (hF : UniformRationalFormulaFamily f) :
    UniformRationalFormulaFamily (fun x=>.neg (f x)) := by
  obtain ⟨describe,hd,hSpec⟩:=hF
  refine ⟨unaryFormulaDescriptor 3 describe,
    (native_unaryFormulaDescriptor 3 describe hd.tidy).computableInPolyTime,?_⟩
  intro x path
  cases path with
  | nil=>simp [unaryFormulaDescriptor,aggregationFormulaDescriptor,atPath,descriptor]
  | cons i path=>
    by_cases hi : i=0
    · subst i
      simpa [unaryFormulaDescriptor,aggregationFormulaDescriptor,atPath,child] using hSpec x path
    · simp [unaryFormulaDescriptor,aggregationFormulaDescriptor,atPath,child,hi,descriptor,Nat.lt_one_iff]
lemma uniform_rational_formula_inv (f : Word → ConstantFreeRationalFormula Word)
    (hF : UniformRationalFormulaFamily f) :
    UniformRationalFormulaFamily (fun x=>.inv (f x)) := by
  obtain ⟨describe,hd,hSpec⟩:=hF
  refine ⟨unaryFormulaDescriptor 4 describe,
    (native_unaryFormulaDescriptor 4 describe hd.tidy).computableInPolyTime,?_⟩
  intro x path
  cases path with
  | nil=>simp [unaryFormulaDescriptor,aggregationFormulaDescriptor,atPath,descriptor]
  | cons i path=>
    by_cases hi : i=0
    · subst i
      simpa [unaryFormulaDescriptor,aggregationFormulaDescriptor,atPath,child] using hSpec x path
    · simp [unaryFormulaDescriptor,aggregationFormulaDescriptor,atPath,child,hi,descriptor,Nat.lt_one_iff]
end APSCounting893.Main
end Component_6

section Component_7
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma uniform_rational_formula_native_conditional (flag : Word → Bool)
    (hFlag : ComputableTidilyInPolyTime flag encBits encBool)
    (f g : Word → ConstantFreeRationalFormula Word)
    (hF : UniformRationalFormulaFamily f) (hG : UniformRationalFormulaFamily g) :
    UniformRationalFormulaFamily (fun x=>if flag x then f x else g x) := by
  obtain ⟨df,hdf,hdf_spec⟩:=hF
  obtain ⟨dg,hdg,hdg_spec⟩:=hG
  refine ⟨fun q=>if flag q.1 then df q else dg q,?_,?_⟩
  · exact ((hFlag.comp (fst encBits (encList encNat))).cond hdf.tidy hdg.tidy).computableInPolyTime
  · intro x path
    by_cases h : flag x=true
    · simp only [h,ite_true,hdf_spec]
    · simp only [if_neg h,hdg_spec]
end APSCounting893.Main
end Component_7

section Component_8
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma uniform_rational_formula_precompose
    (f : Word → ConstantFreeRationalFormula Word) (g : Word → Word)
    (hF : UniformRationalFormulaFamily f) (hG : ComputableTidilyInPolyTime g encBits encBits) :
    UniformRationalFormulaFamily (fun x=>f (g x)) := by
  obtain ⟨describe,hd,hSpec⟩:=hF
  refine ⟨fun q=>describe (g q.1,q.2),?_,?_⟩
  · exact (hd.tidy.comp ((hG.comp (fst encBits (encList encNat))).prod
      (snd encBits (encList encNat)))).computableInPolyTime
  · intro x path
    exact hSpec (g x) path
end APSCounting893.Main
end Component_8

section Component_9
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def differenceIndexWord (q : Word × ℕ) : Word:=frame q.1++q.2.bits
lemma native_differenceIndexWord :
    ComputableTidilyInPolyTime differenceIndexWord (encPair encBits encNat) encBits :=
  bitsAppend ((bitsFrame encBits).comp (fst encBits encNat)) (natBits.comp (snd encBits encNat))
end APSCounting893.Main
end Component_9

section Component_10
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime ConstantFreeRationalFormula
def nativeInputFormulaDescriptor (source : Word → Word) (q : Word × List ℕ) : FormulaDescriptor :=
  if q.2.isEmpty then (1,(0,source q.1)) else (0,(0,[]))
lemma uniform_native_input_formula (source : Word → Word)
    (hSource : ComputableTidilyInPolyTime source encBits encBits) :
    UniformRationalFormulaFamily (fun x=>.input (source x)) := by
  have hx:=fst encBits (encList encNat)
  have hp:=snd encBits (encList encNat)
  have hNil:=(listIsEmpty (encA:=encNat) (encL:=encList encNat)).comp hp
  have hRoot:=(const (encMid:=encNat) 1).prod
    ((const (encMid:=encNat) 0).prod (hSource.comp hx))
  have hDesc:=hNil.cond hRoot (const (encMid:=encFormulaDescriptor) (0,(0,([] : Word))))
  refine ⟨nativeInputFormulaDescriptor source,hDesc.computableInPolyTime,?_⟩
  intro x path
  cases path with
  | nil=>rfl
  | cons j js=>simp [nativeInputFormulaDescriptor,atPath,child,descriptor]
end APSCounting893.Main
end Component_10

section Component_11
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def formulaNodeCode (x : Word) (path : List ℕ) : Word := encPair encBits (encList encNat) (x,path)
lemma native_formulaNodeCode : ComputableTidilyInPolyTime (fun p : Word × List ℕ=>formulaNodeCode p.1 p.2) (encPair encBits (encList encNat)) encBits := encode (encPair encBits (encList encNat))
end APSCounting893.Main
end Component_11

section Component_12
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime ConstantFreeRationalFormula
noncomputable def implicitRootSignedTerm (n N : Word → ℕ) (u : Word) :
    ConstantFreeRationalFormula Word :=
  if implicitMultiWeight n N u ≤ 2*N (unframe u) then
    if implicitMultiWeight n N u%2=1 then .neg (.input (formulaNodeCode u []))
    else .input (formulaNodeCode u [])
  else .sum 0 (fun _=>.one)
noncomputable def implicitRootSumFormula (n N : Word → ℕ) (x : Word) :
    ConstantFreeRationalFormula Word :=
  .sum (implicitMultiCount n N x)
    (fun t=>implicitRootSignedTerm n N (differenceIndexWord (x,t.val)))
lemma uniform_implicit_root_sum_formula (n N : Word → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hN : ComputableTidilyInPolyTime N encBits encNat) :
    UniformRationalFormulaFamily (implicitRootSumFormula n N) := by
  have hWeight:=native_implicitMultiWeight n N hn hN
  have hInput : UniformRationalFormulaFamily (fun u=>.input (formulaNodeCode u [])) :=
    uniform_native_input_formula _ (native_formulaNodeCode.comp
      ((id' (encIn:=encBits)).prod (const (encMid:=encList encNat) [])))
  have hOdd:=(decide_eq' (binary_mod' hWeight (const 2)) (const 1))
  have hSignedRaw:=uniform_rational_formula_native_conditional
    (fun u=>decide (implicitMultiWeight n N u%2=1)) hOdd _ _
    (uniform_rational_formula_neg _ hInput) hInput
  have hSigned : UniformRationalFormulaFamily (fun u=>
      if implicitMultiWeight n N u%2=1 then .neg (.input (formulaNodeCode u []))
      else .input (formulaNodeCode u [])) := by
    simpa only [decide_eq_true_eq] using hSignedRaw
  have hZero : UniformRationalFormulaFamily (fun _ : Word=>.sum 0 (fun _=>.one)) :=
    uniform_rational_formula_sum (fun _ : Word=>0) (fun q : Word × ℕ=>q.1) (fun _=>.one)
      (const 0) (fst encBits encNat) uniform_rational_formula_one
  have hAllowed:=binary_le' hWeight (binary_mul' (const 2) (hN.comp ComputableTidilyInPolyTime.unframe))
  have hTermRaw:=uniform_rational_formula_native_conditional
    (fun u=>decide (implicitMultiWeight n N u ≤ 2*N (unframe u))) hAllowed _ _ hSigned hZero
  have hTerm : UniformRationalFormulaFamily (implicitRootSignedTerm n N) := by
    change UniformRationalFormulaFamily (fun u=>
      if implicitMultiWeight n N u ≤ 2*N (unframe u) then
        if implicitMultiWeight n N u%2=1 then .neg (.input (formulaNodeCode u []))
        else .input (formulaNodeCode u [])
      else .sum 0 (fun _=>.one))
    simpa only [decide_eq_true_eq] using hTermRaw
  exact uniform_rational_formula_sum (implicitMultiCount n N) differenceIndexWord _
    (native_implicitMultiCount n N hn hN) native_differenceIndexWord hTerm
lemma implicit_root_sum_formula_depth (n N : Word → ℕ) (x : Word) :
    (implicitRootSumFormula n N x).depth ≤ 2 := by
  change Finset.univ.sup (fun t : Fin (implicitMultiCount n N x)=>
    (implicitRootSignedTerm n N (differenceIndexWord (x,t.val))).depth)+1 ≤ 2
  apply Nat.add_le_add_right (Finset.sup_le _) 1
  intro t ht
  unfold implicitRootSignedTerm
  split_ifs <;> simp [depth]
lemma neg_one_pow_mul_mod_two (m : ℕ) (q : ℚ) :
    (if m%2=1 then -q else q)=(-1 : ℚ)^m*q := by
  rw [neg_one_pow_eq_pow_mod_two]
  have hm:=Nat.mod_lt m (by omega : 0 < 2)
  interval_cases h : m%2 <;> simp [h]
lemma implicit_root_signed_term_value (n N : Word → ℕ) (u : Word) (v : Word → ℚ) :
    (implicitRootSignedTerm n N u).eval v=
      if implicitMultiWeight n N u ≤ 2*N (unframe u) then
        (-1 : ℚ)^(implicitMultiWeight n N u)*v (formulaNodeCode u [])
      else 0 := by
  unfold implicitRootSignedTerm
  split_ifs with hAllowed hOdd
  · simpa only [eval,if_pos hOdd] using
      neg_one_pow_mul_mod_two (implicitMultiWeight n N u) (v (formulaNodeCode u []))
  · simpa only [eval,if_neg hOdd] using
      neg_one_pow_mul_mod_two (implicitMultiWeight n N u) (v (formulaNodeCode u []))
  · simp [eval]
lemma implicit_root_sum_formula_value (n N : Word → ℕ) (x : Word) (v : Word → ℚ) :
    (implicitRootSumFormula n N x).eval v=
      ∑ t : Fin (implicitMultiCount n N x),
        if implicitMultiWeight n N (differenceIndexWord (x,t.val)) ≤
            2*N (unframe (differenceIndexWord (x,t.val))) then
          (-1 : ℚ)^(implicitMultiWeight n N (differenceIndexWord (x,t.val)))*
            v (formulaNodeCode (differenceIndexWord (x,t.val)) [])
        else 0 := by
  simp only [implicitRootSumFormula,eval,implicit_root_signed_term_value]
end APSCounting893.Main
end Component_12

section Component_13
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma list_range_map_sum_fin (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum=∑ i : Fin n,f i.val := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero=>simp
  | succ n hn=>
    simp only [List.range_succ,List.map_append,List.map_singleton,List.sum_append,List.sum_cons,
      List.sum_nil,add_zero,Finset.sum_range_succ,hn]
lemma implicitMultiDigit_frame (N : Word → ℕ) (x : Word) (t k : ℕ) (hk : k ≤ x.length) :
    implicitMultiDigit N (frame x++t.bits,k)=t/(2*N x+1)^k%(2*N x+1) := by
  simp only [implicitMultiDigit,unframe_frame_append,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]
  rw [boundedKroneckerPower_of_le x _ k hk]
  rfl
lemma implicitMultiWeight_frame (n N : Word → ℕ) (x : Word) (t : ℕ)
    (hn : n x ≤ x.length) :
    implicitMultiWeight n N (frame x++t.bits)=
      ∑ i : Fin (n x),t/(2*N x+1)^i.val%(2*N x+1) := by
  have hLen : n x ≤ (frame x++t.bits).length := by
    simp only [List.length_append,length_frame]
    omega
  simp only [implicitMultiWeight,boundedBinarySum,unframe_frame_append]
  rw [min_eq_left hLen,list_range_map_sum_fin]
  apply Finset.sum_congr rfl
  intro i hi
  exact implicitMultiDigit_frame N x t i.val ((Nat.le_of_lt i.isLt).trans hn)
noncomputable def implicitTargetExponent {n : ℕ} (N : ℕ) (b : Fin n → ℕ) :
    Fin (n+1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.cases N b)
@[simp] lemma implicitTargetExponent_zero {n : ℕ} (N : ℕ) (b : Fin n → ℕ) :
    implicitTargetExponent N b 0=N := by
  simp [implicitTargetExponent,Finsupp.equivFunOnFinite_symm_apply_apply]
@[simp] lemma implicitTargetExponent_succ {n : ℕ} (N : ℕ) (b : Fin n → ℕ) (i : Fin n) :
    implicitTargetExponent N b i.succ=b i := by
  simp [implicitTargetExponent,Finsupp.equivFunOnFinite_symm_apply_apply]
lemma implicitTargetExponent_eq {n : ℕ} (N : ℕ) (b : Fin n → ℕ) :
    implicitTargetExponent N b=Finsupp.single 0 N+
      (Finsupp.onFinset Finset.univ b (by intro i hi;exact Finset.mem_univ i)).mapDomain Fin.succ := by
  classical
  apply Finsupp.ext
  intro k
  refine Fin.cases ?_ (fun i=>?_) k
  · have hZero : (0 : Fin (n+1))∉Set.range (Fin.succ : Fin n → Fin (n+1)) := by
      rintro ⟨i,hi⟩
      exact Fin.succ_ne_zero i hi
    simp only [implicitTargetExponent_zero,Finsupp.add_apply,Finsupp.single_eq_same,
      Finsupp.mapDomain_of_notMem_range _ _ hZero,add_zero]
  · simp only [implicitTargetExponent_succ,Finsupp.add_apply,
      Finsupp.single_eq_of_ne (Fin.succ_ne_zero i),
      Finsupp.mapDomain_apply (Fin.succ_injective n),Finsupp.onFinset_apply,zero_add]
lemma implicitTargetExponent_packed {n : ℕ} (W N : ℕ) (b : Fin n → ℕ) :
    (∑ k : Fin (n+1),implicitTargetExponent N b k*W^k.val)=
      N+W*(∑ i : Fin n,b i*W^i.val) := by
  rw [Fin.sum_univ_succ]
  simp only [implicitTargetExponent_zero,implicitTargetExponent_succ,Fin.val_zero,pow_zero,
    mul_one,Fin.val_succ,pow_succ]
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  ring
lemma implicitExponentCode_frame (n d N : Word → ℕ) (x : Word) (t : ℕ)
    (hn : n x ≤ x.length) :
    implicitExponentCode n d N (frame x++t.bits)=
      ∑ k : Fin (n x+1),
        implicitTargetExponent (N x) (fun i=>t/(2*N x+1)^i.val%(2*N x+1)) k*
          (rootNumeratorRadix n d N x)^k.val := by
  have hLen : n x ≤ (frame x++t.bits).length := by
    simp only [List.length_append,length_frame]
    omega
  rw [implicitTargetExponent_packed]
  simp only [implicitExponentCode,boundedBinarySum,unframe_frame_append]
  rw [min_eq_left hLen,list_range_map_sum_fin]
  congr 2
  apply Finset.sum_congr rfl
  intro i hi
  simp only [implicitExponentCodeTerm,unframe_frame_append]
  rw [implicitMultiDigit_frame N x t i.val ((Nat.le_of_lt i.isLt).trans hn),
    boundedKroneckerPower_of_le x _ i.val ((Nat.le_of_lt i.isLt).trans hn)]
end APSCounting893.Main
end Component_13

section Component_14
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma implicit_root_sum_formula_value_valid
    (n N : Word → ℕ) (x : Word) (v : Word → ℚ) (hn : n x ≤ x.length) :
    (implicitRootSumFormula n N x).eval v=
      ∑ t : Fin ((2*N x+1)^(n x)),
        if (∑ i : Fin (n x),t.val/(2*N x+1)^i.val%(2*N x+1)) ≤ 2*N x then
          (-1 : ℚ)^(∑ i : Fin (n x),t.val/(2*N x+1)^i.val%(2*N x+1))*
            v (formulaNodeCode (frame x++t.val.bits) [])
        else 0 := by
  have hCount : implicitMultiCount n N x=(2*N x+1)^(n x) := by
    exact boundedKroneckerPower_of_le x _ _ hn
  unfold implicitRootSumFormula
  rw [hCount]
  simp only [ConstantFreeRationalFormula.eval,implicit_root_signed_term_value,differenceIndexWord,
    unframe_frame_append,implicitMultiWeight_frame n N x _ hn]
end APSCounting893.Main
end Component_14

section Component_15
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_rationalNodeMagnitude : ComputableTidilyInPolyTime rationalNodeMagnitude encBits encBits :=
  bitsAppend (const [false,false]) (id' (encIn:=encBits))
lemma native_rationalNodeSign : ComputableTidilyInPolyTime rationalNodeSign encBits encBits :=
  bitsAppend (const [false,true,false]) (id' (encIn:=encBits))
lemma native_rationalNodeDenominator : ComputableTidilyInPolyTime rationalNodeDenominator encBits encBits :=
  bitsAppend (const [false,true,true]) (id' (encIn:=encBits))
lemma native_rationalNodePayload : ComputableTidilyInPolyTime rationalNodePayload encBits encBits :=
  ((headD (encA:=encBool) (encL:=encBits) false).comp bitsTail).cond
    (bitsTail.comp (bitsTail.comp bitsTail)) (bitsTail.comp bitsTail)
end APSCounting893.Main
end Component_15

section Component_16
set_option autoImplicit false
set_option maxRecDepth 4096
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma normalized_implicit_root_coefficient_access_with_retained_oracle_proof
    (F n d N I : Word → ℕ) (coeff : Word × (ℕ × ℕ) → Word) (j c h : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c h x.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hd : ComputableTidilyInPolyTime d encBits encNat)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hI : ComputableTidilyInPolyTime I encBits encNat)
    (hCoeff : ComputableTidilyInPolyTime coeff (encPair encBits (encPair encNat encNat)) encBits) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+98781) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 51 true++x)=F x) ∧
      ∀ (x : Word) (H : Fin (n x) → MvPolynomial (Fin (n x+1)) ℚ)
        (rho : Fin (n x) → PowerSeries ℚ) (i : Fin (n x)),
        n x+1 ≤ x.length → I x=i.val →
        (∀ k,(H k).totalDegree ≤ d x+1) →
        (∀ k,(H k).coeff 0=0) →
        (∀ k l : Fin (n x),(H k).coeff (Finsupp.single l.succ 1)=if k=l then 1 else 0) →
        (∀ k,PowerSeries.constantCoeff (rho k)=0) →
        (∀ k,MvPolynomial.aeval (Fin.cases PowerSeries.X rho) (H k)=0) →
        (∀ (k : Fin (n x)) (t : Fin ((d x+2)^(n x+1))),
          rationalNodeValue F (coeff (x,(k.val,t.val)))=
            (H k).coeff (Finsupp.equivFunOnFinite.symm (fun l=>t.val/(d x+2)^l.val%(d x+2)))) →
        rationalNodeValue G (formulaNodeCode x [])=PowerSeries.coeff (N x) (rho i) := by
  let n' : Word → ℕ:=fun w=>n (unframe w)
  let d' : Word → ℕ:=fun w=>d (unframe w)
  let N' : Word → ℕ:=fun w=>N (unframe w)
  let I' : Word → ℕ:=fun w=>I (unframe w)
  let coeff' : Word × (ℕ × ℕ) → Word:=fun q=>coeff (unframe q.1,q.2)
  have hc' : ComputableTidilyInPolyTime coeff' (encPair encBits (encPair encNat encNat)) encBits :=
    hCoeff.comp ((ComputableTidilyInPolyTime.unframe.comp (fst encBits (encPair encNat encNat))).prod
      (snd encBits (encPair encNat encNat)))
  obtain ⟨J,cj,dj,hJ,hJHeight,hJPos,hJCarry,hNumerator⟩:=
    implicit_root_numerator_coefficient_access_with_retained_oracle F n' d' N' I'
      (implicitExponentCode n d N) (implicitMultiDigit N) coeff' j c h hBits hHeight hPositive
      (hn.comp ComputableTidilyInPolyTime.unframe)
      (hd.comp ComputableTidilyInPolyTime.unframe)
      (hN.comp ComputableTidilyInPolyTime.unframe)
      (hI.comp ComputableTidilyInPolyTime.unframe)
      (native_implicitExponentCode n d N hn hd hN) (native_implicitMultiDigit N hN) hc'
  let mag : Word × Word → Word:=fun q=>rationalNodeMagnitude q.2
  let sign : Word × Word → Word:=fun q=>rationalNodeSign q.2
  let den : Word × Word → Word:=fun q=>rationalNodeDenominator q.2
  obtain ⟨G,C,D,hG,hGHeight,hGPos,hGCarry,hValue⟩:=
    uniform_rational_formula_with_retained_oracle J (implicitRootSumFormula n N)
      mag sign den 2 (j+89899) cj dj hJ hJHeight (fun _ u=>hJPos u)
      (native_rationalNodeMagnitude.comp (snd encBits encBits))
      (native_rationalNodeSign.comp (snd encBits encBits))
      (native_rationalNodeDenominator.comp (snd encBits encBits))
      (uniform_implicit_root_sum_formula n N hn hN) (implicit_root_sum_formula_depth n N)
  refine ⟨G,C,D,?_,hGHeight,hGPos,?_,?_⟩
  · have hLevel : j+89899+4+4439*2=j+98781:=by omega
    rw [hLevel] at hG
    exact hG
  · intro x
    exact (hGCarry (List.replicate 47 true++x)).trans (hJCarry x)
  · intro x H rho i hLength hIndex hDegree hZero hJac hConst hRoot hCoeffs
    have hnLength : n x ≤ x.length:=by omega
    let Delta:=(Matrix.of (fun k l : Fin (n x)=>MvPolynomial.pderiv l.succ (H k))).det
    let term : (Fin (n x) → Fin (2*N x+1)) → ℚ:=fun b=>
      if (∑ k : Fin (n x),(b k).val) ≤ 2*N x then
        (-1 : ℚ)^(∑ k : Fin (n x),(b k).val)*
          (MvPolynomial.X i.succ*(∏ k : Fin (n x),(H k-MvPolynomial.X k.succ)^((b k).val))*Delta).coeff
            (implicitTargetExponent (N x) (fun k=>(b k).val))
      else 0
    have hRho:=normalized_implicit_root_coefficient_formula H hZero hJac rho hConst hRoot i (N x)
    simp_rw [←implicitTargetExponent_eq] at hRho
    change PowerSeries.coeff (N x) (rho i)=∑ b,term b at hRho
    have hEnum :
        (∑ t : Fin ((2*N x+1)^(n x)),
          term (finFunctionFinEquiv.symm t))=∑ b,term b :=
      Equiv.sum_comp finFunctionFinEquiv.symm term
    have hv:=hValue x
    change rationalNodeValue G (formulaNodeCode x [])=
      (implicitRootSumFormula n N x).eval (fun u=>rationalNodeValue J u) at hv
    rw [hv,implicit_root_sum_formula_value_valid n N x _ hnLength,hRho,←hEnum]
    apply Finset.sum_congr rfl
    intro t ht
    let beta : Fin (n x) → Fin (2*N x+1):=finFunctionFinEquiv.symm t
    let w:=frame x++t.val.bits
    let weight:=∑ k : Fin (n x),(beta k).val
    change (if weight ≤ 2*N x then
      (-1 : ℚ)^weight*rationalNodeValue J (formulaNodeCode w []) else 0)=term beta
    dsimp only [term]
    by_cases hAllowed : weight ≤ 2*N x
    · rw [if_pos hAllowed,if_pos hAllowed]
      apply congrArg (fun q=>(-1 : ℚ)^weight*q)
      have hRootWord : unframe w=x:=unframe_frame_append _ _
      let Spec (root : Word) : Prop :=
        ∀ (P : Fin (n root) → MvPolynomial (Fin (n root+1)) ℚ)
          (i : Fin (n root)) (e : Fin (n root+1) →₀ ℕ),
          n root+1 ≤ w.length → I root=i.val →
          (∀ k,(P k).totalDegree ≤ d root+1) →
          (∑ k : Fin (n root),implicitMultiDigit N (w,k.val)) ≤ 2*N root →
          (∀ k,e k < rootNumeratorRadix n d N root) →
          implicitExponentCode n d N w=
            (∑ k : Fin (n root+1),e k*(rootNumeratorRadix n d N root)^k.val) →
          (∀ (k : Fin (n root)) (t : Fin ((d root+2)^(n root+1))),
            rationalNodeValue F (coeff (root,(k.val,t.val)))=
              (P k).coeff (Finsupp.equivFunOnFinite.symm (fun l=>
                t.val/(d root+2)^l.val%(d root+2)))) →
          let Delta:=(Matrix.of (fun k l : Fin (n root)=>MvPolynomial.pderiv l.succ (P k))).det
          let R:=MvPolynomial.X i.succ*
            (∏ k : Fin (n root),(P k-MvPolynomial.X k.succ)^(implicitMultiDigit N (w,k.val)))*Delta
          rationalNodeValue J (formulaNodeCode w [])=R.coeff e
      have hSpec : Spec (unframe w):=hNumerator w
      have hDecoded : Spec x:=Eq.mp (congrArg Spec hRootWord) hSpec
      have hDigits (k : Fin (n x)) : implicitMultiDigit N (w,k.val)=(beta k).val := by
        exact implicitMultiDigit_frame N x t.val k.val ((Nat.le_of_lt k.isLt).trans hnLength)
      have hwLength : n x+1 ≤ w.length := by
        apply hLength.trans
        simp only [w,List.length_append,length_frame]
        omega
      have hWeight : (∑ k : Fin (n x),implicitMultiDigit N (w,k.val)) ≤ 2*N x := by
        simpa only [hDigits] using hAllowed
      have hRadix : 2*N x < rootNumeratorRadix n d N x := by
        have hm:=Nat.mul_le_mul_left (2*N x) (by omega : 1 ≤ d x+1)
        simp only [mul_one] at hm
        dsimp only [rootNumeratorRadix]
        omega
      have he : ∀ k : Fin (n x+1),
          implicitTargetExponent (N x) (fun k=>(beta k).val) k < rootNumeratorRadix n d N x := by
        intro k
        refine Fin.cases ?_ (fun l=>?_) k
        · rw [implicitTargetExponent_zero]
          omega
        · rw [implicitTargetExponent_succ]
          have hb:=(beta l).isLt
          omega
      have hPacked : implicitExponentCode n d N w=
          ∑ k : Fin (n x+1),implicitTargetExponent (N x) (fun k=>(beta k).val) k*
            (rootNumeratorRadix n d N x)^k.val :=
        implicitExponentCode_frame n d N x t.val hnLength
      have hActual:=hDecoded H i (implicitTargetExponent (N x) (fun k=>(beta k).val))
        hwLength hIndex hDegree hWeight he hPacked hCoeffs
      simpa only [hDigits] using hActual
    · rw [if_neg hAllowed,if_neg hAllowed]
end APSCounting893.Main
end Component_16

open APSCounting893.Main
open Turing.MultiTapeTM
theorem solution
    (F n d N I : Word → ℕ) (coeff : Word × (ℕ × ℕ) → Word) (j c h : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c h x.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hd : ComputableTidilyInPolyTime d encBits encNat)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hI : ComputableTidilyInPolyTime I encBits encNat)
    (hCoeff : ComputableTidilyInPolyTime coeff (encPair encBits (encPair encNat encNat)) encBits) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+98781) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 51 true++x)=F x) ∧
      ∀ (x : Word) (H : Fin (n x) → MvPolynomial (Fin (n x+1)) ℚ)
        (rho : Fin (n x) → PowerSeries ℚ) (i : Fin (n x)),
        n x+1 ≤ x.length → I x=i.val →
        (∀ k,(H k).totalDegree ≤ d x+1) →
        (∀ k,(H k).coeff 0=0) →
        (∀ k l : Fin (n x),(H k).coeff (Finsupp.single l.succ 1)=if k=l then 1 else 0) →
        (∀ k,PowerSeries.constantCoeff (rho k)=0) →
        (∀ k,MvPolynomial.aeval (Fin.cases PowerSeries.X rho) (H k)=0) →
        (∀ (k : Fin (n x)) (t : Fin ((d x+2)^(n x+1))),
          rationalNodeValue F (coeff (x,(k.val,t.val)))=
            (H k).coeff (Finsupp.equivFunOnFinite.symm (fun l=>t.val/(d x+2)^l.val%(d x+2)))) →
        rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=PowerSeries.coeff (N x) (rho i) := by
  exact normalized_implicit_root_coefficient_access_with_retained_oracle_proof F n d N I coeff j c h hBits hHeight hPositive hn hd hN hI hCoeff

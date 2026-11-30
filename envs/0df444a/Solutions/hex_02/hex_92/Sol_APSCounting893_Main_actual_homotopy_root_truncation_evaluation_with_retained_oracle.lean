-- Prove2me | solution 1 for APSCounting893.Main.actual_homotopy_root_truncation_evaluation_with_retained_oracle
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T01:51:45.621345+00:00
-- url     : https://prove2.me/submissions/995a0c1a-ea06-47c4-a859-1f2eb600706a

import Definitions.hex_0d.hex_4e.Def_APSCounting893_Main_PolynomialSystemNormalizationData
import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.PowerSeries.Trunc
import Theorems.hex_3a.hex_0a.Thm_APSCounting893_Main_actual_homotopy_root_coefficient_access_with_retained_oracle
import Theorems.hex_08.hex_29.Thm_APSCounting893_Main_uniform_rational_formula_with_retained_oracle
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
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
end Component_0

section Component_1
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
end Component_1

section Component_2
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
end Component_2

section Component_3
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
end Component_3

section Component_4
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
end Component_4

section Component_5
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
end Component_5

section Component_6
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime ConstantFreeRationalFormula
def differenceIndexWord (q : Word × ℕ) : Word:=frame q.1++q.2.bits
lemma native_differenceIndexWord :
    ComputableTidilyInPolyTime differenceIndexWord (encPair encBits encNat) encBits :=
  bitsAppend ((bitsFrame encBits).comp (fst encBits encNat)) (natBits.comp (snd encBits encNat))
noncomputable def naturalConstantFormula (N : Word → ℕ) (x : Word) : ConstantFreeRationalFormula Word:=
  .sum (N x) (fun _=>.one)
lemma natural_constant_formula_uniform (N : Word → ℕ)
    (hN : ComputableTidilyInPolyTime N encBits encNat) :
    UniformRationalFormulaFamily (naturalConstantFormula N) :=
  uniform_rational_formula_sum N (fun q : Word × ℕ=>q.1) (fun _=>.one)
    hN (fst encBits encNat) uniform_rational_formula_one
lemma natural_constant_formula_value (N : Word → ℕ) (x : Word) (values : Word → ℚ) :
    (naturalConstantFormula N x).eval values=(N x : ℚ) := by
  simp [naturalConstantFormula,eval]
lemma natural_constant_formula_depth (N : Word → ℕ) (x : Word) :
    (naturalConstantFormula N x).depth ≤ 1 := by
  simp [naturalConstantFormula,ConstantFreeRationalFormula.depth]
end APSCounting893.Main
end Component_6

section Component_7
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime ConstantFreeRationalFormula
noncomputable def naturalPowerFormula (a e : Word → ℕ) (x : Word) :
    ConstantFreeRationalFormula Word :=
  .prod (e x) (fun _=>naturalConstantFormula a x)
lemma natural_power_formula_uniform (a e : Word → ℕ)
    (ha : ComputableTidilyInPolyTime a encBits encNat)
    (he : ComputableTidilyInPolyTime e encBits encNat) :
    UniformRationalFormulaFamily (naturalPowerFormula a e) :=
  uniform_rational_formula_prod e (fun q : Word × ℕ=>q.1) (naturalConstantFormula a)
    he (fst encBits encNat) (natural_constant_formula_uniform a ha)
lemma natural_power_formula_value (a e : Word → ℕ) (x : Word) (v : Word → ℚ) :
    (naturalPowerFormula a e x).eval v=(a x : ℚ)^(e x) := by
  simp [naturalPowerFormula,eval,natural_constant_formula_value]
lemma natural_power_formula_depth (a e : Word → ℕ) (x : Word) :
    (naturalPowerFormula a e x).depth ≤ 2 := by
  change Finset.univ.sup (fun _ : Fin (e x)=>(naturalConstantFormula a x).depth)+1 ≤ 2
  exact Nat.add_le_add_right (Finset.sup_le (fun _ _=>natural_constant_formula_depth a x)) 1

end APSCounting893.Main
end Component_7

section Component_8
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime ConstantFreeRationalFormula
noncomputable def binaryRationalBranch
    (f g : Word → ConstantFreeRationalFormula Word) (z : Word) :
    ConstantFreeRationalFormula Word :=
  if ofBits (dropFrame z)=0 then f (unframe z) else g (unframe z)
noncomputable def binaryRationalFormula (prod : Bool)
    (f g : Word → ConstantFreeRationalFormula Word) (x : Word) :
    ConstantFreeRationalFormula Word :=
  if prod then .prod 2 (fun i=>binaryRationalBranch f g (differenceIndexWord (x,i.val)))
  else .sum 2 (fun i=>binaryRationalBranch f g (differenceIndexWord (x,i.val)))
lemma binary_rational_formula_uniform (prod : Bool)
    (f g : Word → ConstantFreeRationalFormula Word)
    (hF : UniformRationalFormulaFamily f) (hG : UniformRationalFormulaFamily g) :
    UniformRationalFormulaFamily (binaryRationalFormula prod f g) := by
  have hb:=uniform_rational_formula_native_conditional
    (fun z=>decide (ofBits (dropFrame z)=0))
    (decide_eq' (bitsToNat.comp ComputableTidilyInPolyTime.dropFrame) (const 0)) _ _
    (uniform_rational_formula_precompose _ unframe hF ComputableTidilyInPolyTime.unframe)
    (uniform_rational_formula_precompose _ unframe hG ComputableTidilyInPolyTime.unframe)
  have hb' : UniformRationalFormulaFamily (binaryRationalBranch f g) := by
    change UniformRationalFormulaFamily (fun z=>if ofBits (dropFrame z)=0 then f (unframe z) else g (unframe z))
    simpa only [decide_eq_true_eq] using hb
  cases prod
  · exact uniform_rational_formula_sum (fun _ : Word=>2) differenceIndexWord _
      (const 2) native_differenceIndexWord hb'
  · exact uniform_rational_formula_prod (fun _ : Word=>2) differenceIndexWord _
      (const 2) native_differenceIndexWord hb'
lemma binary_rational_branch_zero (f g : Word → ConstantFreeRationalFormula Word) (x : Word) :
    binaryRationalBranch f g (differenceIndexWord (x,0))=f x := by
  simp only [binaryRationalBranch,differenceIndexWord,unframe_frame_append,dropFrame_frame_append,
    ofBits,Nat.foldr_bit_bits,ite_true]
lemma binary_rational_branch_one (f g : Word → ConstantFreeRationalFormula Word) (x : Word) :
    binaryRationalBranch f g (differenceIndexWord (x,1))=g x := by
  simp only [binaryRationalBranch,differenceIndexWord,unframe_frame_append,dropFrame_frame_append,
    ofBits,Nat.foldr_bit_bits,Nat.one_ne_zero,ite_false]
lemma binary_rational_formula_add_value (f g : Word → ConstantFreeRationalFormula Word)
    (x : Word) (v : Word → ℚ) :
    (binaryRationalFormula false f g x).eval v=(f x).eval v+(g x).eval v := by
  simp only [binaryRationalFormula,Bool.false_eq_true,ite_false,eval,Fin.sum_univ_two,
    Fin.val_zero,Fin.val_one,binary_rational_branch_zero,binary_rational_branch_one]
lemma binary_rational_formula_mul_value (f g : Word → ConstantFreeRationalFormula Word)
    (x : Word) (v : Word → ℚ) :
    (binaryRationalFormula true f g x).eval v=(f x).eval v*(g x).eval v := by
  simp only [binaryRationalFormula,ite_true,eval,Fin.prod_univ_two,
    Fin.val_zero,Fin.val_one,binary_rational_branch_zero,binary_rational_branch_one]
lemma binary_rational_formula_depth (prod : Bool) (f g : Word → ConstantFreeRationalFormula Word)
    (D : ℕ) (hf : ∀ x,(f x).depth ≤ D) (hg : ∀ x,(g x).depth ≤ D) (x : Word) :
    (binaryRationalFormula prod f g x).depth ≤ D+1 := by
  have hBranch : ∀ z,(binaryRationalBranch f g z).depth ≤ D := by
    intro z
    dsimp only [binaryRationalBranch]
    split_ifs
    · exact hf _
    · exact hg _
  have hh : Finset.univ.sup (fun i : Fin 2=>
      (binaryRationalBranch f g (differenceIndexWord (x,i.val))).depth)+1 ≤ D+1 :=
    Nat.add_le_add_right (Finset.sup_le (fun i hi=>hBranch _)) 1
  cases prod <;> exact hh
end APSCounting893.Main
end Component_8

section Component_9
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
end Component_9

section Component_10
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime ConstantFreeRationalFormula
def truncationCoefficientAddress (source : Word × ℕ → Word) (u : Word) : Word :=
  source (unframe u,ofBits (dropFrame u))
noncomputable def truncationTermFormula (a : Word → ℕ) (source : Word × ℕ → Word) :
    Word → ConstantFreeRationalFormula Word :=
  binaryRationalFormula true (fun u=>.input (truncationCoefficientAddress source u))
    (naturalPowerFormula (fun u=>a (unframe u)) (fun u=>ofBits (dropFrame u)))
noncomputable def truncationEvaluationFormula (M a : Word → ℕ)
    (source : Word × ℕ → Word) (x : Word) : ConstantFreeRationalFormula Word :=
  .sum (M x+1) (fun k=>truncationTermFormula a source (differenceIndexWord (x,k.val)))
lemma uniform_truncation_evaluation_formula (M a : Word → ℕ) (source : Word × ℕ → Word)
    (hM : ComputableTidilyInPolyTime M encBits encNat)
    (ha : ComputableTidilyInPolyTime a encBits encNat)
    (hs : ComputableTidilyInPolyTime source (encPair encBits encNat) encBits) :
    UniformRationalFormulaFamily (truncationEvaluationFormula M a source) := by
  have hAddress : ComputableTidilyInPolyTime (truncationCoefficientAddress source) encBits encBits :=
    hs.comp (ComputableTidilyInPolyTime.unframe.prod (bitsToNat.comp ComputableTidilyInPolyTime.dropFrame))
  have hTerm:=binary_rational_formula_uniform true _ _
    (uniform_native_input_formula _ hAddress)
    (natural_power_formula_uniform _ _ (ha.comp ComputableTidilyInPolyTime.unframe)
      (bitsToNat.comp ComputableTidilyInPolyTime.dropFrame))
  exact uniform_rational_formula_sum (fun x=>M x+1) differenceIndexWord _
    (binary_add' hM (const 1)) native_differenceIndexWord hTerm
lemma truncation_evaluation_formula_depth (M a : Word → ℕ) (source : Word × ℕ → Word)
    (x : Word) : (truncationEvaluationFormula M a source x).depth ≤ 4 := by
  change Finset.univ.sup (fun k : Fin (M x+1)=>
    (truncationTermFormula a source (differenceIndexWord (x,k.val))).depth)+1 ≤ 4
  apply Nat.add_le_add_right (Finset.sup_le _) 1
  intro k hk
  exact binary_rational_formula_depth true _ _ 2 (fun _=>by simp [depth])
    (natural_power_formula_depth _ _) _
lemma truncation_evaluation_formula_value (M a : Word → ℕ) (source : Word × ℕ → Word)
    (x : Word) (v : Word → ℚ) :
    (truncationEvaluationFormula M a source x).eval v=
      ∑ k : Fin (M x+1),v (source (x,k.val))*(a x : ℚ)^k.val := by
  simp only [truncationEvaluationFormula,eval,truncationTermFormula,
    binary_rational_formula_mul_value,natural_power_formula_value,truncationCoefficientAddress,
    differenceIndexWord,unframe_frame_append,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]
lemma truncation_evaluation_formula_series_value (M a : Word → ℕ) (source : Word × ℕ → Word)
    (x : Word) (v : Word → ℚ) (rho : PowerSeries ℚ)
    (hCoeffs : ∀ k : Fin (M x+1),v (source (x,k.val))=PowerSeries.coeff k.val rho) :
    (truncationEvaluationFormula M a source x).eval v=
      Polynomial.eval (a x : ℚ) (PowerSeries.trunc (M x+1) rho) := by
  rw [truncation_evaluation_formula_value]
  change _=Polynomial.eval₂ (RingHom.id ℚ) (a x : ℚ) _
  rw [PowerSeries.eval₂_trunc_eq_sum_range]
  simp only [RingHom.id_apply]
  rw [←Fin.sum_univ_eq_sum_range (fun k=>PowerSeries.coeff k rho*(a x : ℚ)^k) (M x+1)]
  apply Finset.sum_congr rfl
  intro k hk
  rw [hCoeffs]
end APSCounting893.Main
end Component_10

section Component_11
set_option autoImplicit false
namespace APSCounting893.Main
noncomputable def polynomialAtParameter {K : Type} [CommRing K] (n : ℕ) :
    Polynomial K →+* MvPolynomial (Fin (n+1)) K :=
  Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)
noncomputable def flattenPolynomialParameter {K : Type} [CommRing K] {n : ℕ}
    (p : MvPolynomial (Fin n) (Polynomial K)) : MvPolynomial (Fin (n+1)) K :=
  MvPolynomial.eval₂Hom (polynomialAtParameter n) (fun j=>MvPolynomial.X j.succ) p
end APSCounting893.Main
end Component_11

section Component_12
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
end Component_12

section Component_13
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def formulaNodeCode (x : Word) (path : List ℕ) : Word := encPair encBits (encList encNat) (x,path)
lemma native_formulaNodeCode : ComputableTidilyInPolyTime (fun p : Word × List ℕ=>formulaNodeCode p.1 p.2) (encPair encBits (encList encNat)) encBits := encode (encPair encBits (encList encNat))
end APSCounting893.Main
end Component_13

section Component_14
set_option autoImplicit false
set_option maxRecDepth 4096
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma actual_homotopy_root_truncation_evaluation_with_retained_oracle_proof
    (F n d M a I : Word → ℕ) (rootSource : Word → Word)
    (coeff : Word × (ℕ × ℕ) → Word) (j c h : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c h x.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hd : ComputableTidilyInPolyTime d encBits encNat)
    (hM : ComputableTidilyInPolyTime M encBits encNat)
    (ha : ComputableTidilyInPolyTime a encBits encNat)
    (hI : ComputableTidilyInPolyTime I encBits encNat)
    (hRootSource : ComputableTidilyInPolyTime rootSource encBits encBits)
    (hCoeff : ComputableTidilyInPolyTime coeff (encPair encBits (encPair encNat encNat)) encBits) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+125425) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 62 true++x)=F x) ∧
      ∀ (x : Word) (U V : Fin (n x) → MvPolynomial (Fin (n x)) ℚ)
        (r : Fin (n x) → ℚ) (rho : Fin (n x) → PowerSeries ℚ) (i : Fin (n x)),
        n x+1 ≤ x.length → I x=i.val →
        (∀ k,(U k).totalDegree ≤ d x) → (∀ k,(V k).totalDegree ≤ d x) →
        (∀ k,MvPolynomial.eval r (U k)=0) →
        (Matrix.of (fun u v : Fin (n x)=>MvPolynomial.eval r (MvPolynomial.pderiv v (U u)))).det≠0 →
        (∀ k,PowerSeries.constantCoeff (rho k)=r k) →
        (∀ k,MvPolynomial.aeval rho
          ((1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (U k)+
            MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (V k))=0) →
        rationalNodeValue F (rootSource x)=r i →
        let A : Matrix (Fin (n x)) (Fin (n x)) ℚ:=
          Matrix.of (fun u v=>MvPolynomial.eval r (MvPolynomial.pderiv v (U u)))
        let H : Fin (n x) → MvPolynomial (Fin (n x)) (Polynomial ℚ):=fun k=>
          (1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (U k)+
            MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (V k)
        let Q:=shiftScalePolynomialSystem H (fun k=>Polynomial.C (r k))
          (Matrix.of (fun u v=>Polynomial.C (A⁻¹ u v)))
        let P : Fin (n x) → MvPolynomial (Fin (n x+1)) ℚ:=fun k=>flattenPolynomialParameter (Q k)
        (∀ (k : Fin (n x)) (t : Fin ((d x+2)^(n x+1))),
          rationalNodeValue F (coeff (x,(k.val,t.val)))=
            (P k).coeff (Finsupp.equivFunOnFinite.symm (fun l=>t.val/(d x+2)^l.val%(d x+2)))) →
        rationalNodeValue G (formulaNodeCode x [])=
          Polynomial.eval (a x : ℚ) (PowerSeries.trunc (M x+1) (rho i)) := by
  let coeff' : Word × (ℕ × ℕ) → Word:=fun q=>coeff (unframe q.1,q.2)
  have hc' : ComputableTidilyInPolyTime coeff' (encPair encBits (encPair encNat encNat)) encBits :=
    hCoeff.comp ((ComputableTidilyInPolyTime.unframe.comp (fst encBits (encPair encNat encNat))).prod
      (snd encBits (encPair encNat encNat)))
  obtain ⟨J,cj,dj,hJ,hJHeight,hJPos,hJCarry,hCoefficient⟩:=
    actual_homotopy_root_coefficient_access_with_retained_oracle F
      (fun y=>n (unframe y)) (fun y=>d (unframe y)) (fun y=>ofBits (dropFrame y))
      (fun y=>I (unframe y)) (fun y=>rootSource (unframe y)) coeff' j c h
      hBits hHeight hPositive (hn.comp ComputableTidilyInPolyTime.unframe)
      (hd.comp ComputableTidilyInPolyTime.unframe) (bitsToNat.comp ComputableTidilyInPolyTime.dropFrame)
      (hI.comp ComputableTidilyInPolyTime.unframe) (hRootSource.comp ComputableTidilyInPolyTime.unframe) hc'
  let source : Word × ℕ → Word:=fun q=>formulaNodeCode (frame q.1++q.2.bits) []
  have hSource : ComputableTidilyInPolyTime source (encPair encBits encNat) encBits := by
    have hw:=bitsAppend ((bitsFrame encBits).comp (fst encBits encNat)) (natBits.comp (snd encBits encNat))
    exact native_formulaNodeCode.comp (hw.prod (const (encMid:=encList encNat) []))
  let mag : Word × Word → Word:=fun q=>rationalNodeMagnitude q.2
  let sign : Word × Word → Word:=fun q=>rationalNodeSign q.2
  let den : Word × Word → Word:=fun q=>rationalNodeDenominator q.2
  obtain ⟨G,C,D,hG,hGHeight,hGPos,hGCarry,hValue⟩:=
    uniform_rational_formula_with_retained_oracle J (truncationEvaluationFormula M a source)
      mag sign den 4 (j+107665) cj dj hJ hJHeight (fun _ u=>hJPos u)
      (native_rationalNodeMagnitude.comp (snd encBits encBits))
      (native_rationalNodeSign.comp (snd encBits encBits))
      (native_rationalNodeDenominator.comp (snd encBits encBits))
      (uniform_truncation_evaluation_formula M a source hM ha hSource)
      (truncation_evaluation_formula_depth M a source)
  refine ⟨G,C,D,?_,hGHeight,hGPos,?_,?_⟩
  · have hLevel : j+107665+4+4439*4=j+125425:=by omega
    rw [hLevel] at hG
    exact hG
  · intro x
    exact (hGCarry (List.replicate 56 true++x)).trans (hJCarry x)
  · intro x U V r rho i hLength hIndex hU hV hInitialRoot hDet hConst hRoot hInitialCoordinate
    dsimp only
    intro hCoeffs
    have hv:=hValue x
    change rationalNodeValue G (formulaNodeCode x [])=
      (truncationEvaluationFormula M a source x).eval (fun u=>rationalNodeValue J u) at hv
    rw [hv]
    apply truncation_evaluation_formula_series_value M a source x _ (rho i)
    intro k
    let y:=frame x++k.val.bits
    have hRootWord : unframe y=x:=unframe_frame_append _ _
    let Spec (root : Word) : Prop :=
      ∀ (U V : Fin (n root) → MvPolynomial (Fin (n root)) ℚ)
        (r : Fin (n root) → ℚ) (rho : Fin (n root) → PowerSeries ℚ) (i : Fin (n root)),
        n root+1 ≤ y.length → I root=i.val →
        (∀ k,(U k).totalDegree ≤ d root) → (∀ k,(V k).totalDegree ≤ d root) →
        (∀ k,MvPolynomial.eval r (U k)=0) →
        (Matrix.of (fun u v : Fin (n root)=>MvPolynomial.eval r (MvPolynomial.pderiv v (U u)))).det≠0 →
        (∀ k,PowerSeries.constantCoeff (rho k)=r k) →
        (∀ k,MvPolynomial.aeval rho
          ((1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (U k)+
            MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (V k))=0) →
        rationalNodeValue F (rootSource root)=r i →
        let A : Matrix (Fin (n root)) (Fin (n root)) ℚ:=
          Matrix.of (fun u v=>MvPolynomial.eval r (MvPolynomial.pderiv v (U u)))
        let H : Fin (n root) → MvPolynomial (Fin (n root)) (Polynomial ℚ):=fun k=>
          (1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (U k)+
            MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (V k)
        let Q:=shiftScalePolynomialSystem H (fun k=>Polynomial.C (r k))
          (Matrix.of (fun u v=>Polynomial.C (A⁻¹ u v)))
        let P : Fin (n root) → MvPolynomial (Fin (n root+1)) ℚ:=fun k=>flattenPolynomialParameter (Q k)
        (∀ (k : Fin (n root)) (t : Fin ((d root+2)^(n root+1))),
          rationalNodeValue F (coeff (root,(k.val,t.val)))=
            (P k).coeff (Finsupp.equivFunOnFinite.symm (fun l=>t.val/(d root+2)^l.val%(d root+2)))) →
        rationalNodeValue J (formulaNodeCode y [])=
          PowerSeries.coeff (ofBits (dropFrame y)) (rho i)
    have hSpec : Spec (unframe y):=hCoefficient y
    have hDecoded : Spec x:=Eq.mp (congrArg Spec hRootWord) hSpec
    have hyLength : n x+1 ≤ y.length := by
      apply hLength.trans
      simp only [y,List.length_append,length_frame]
      omega
    have hActual:=hDecoded U V r rho i hyLength hIndex hU hV hInitialRoot hDet hConst hRoot
      hInitialCoordinate hCoeffs
    simpa only [source,y,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits] using hActual
end APSCounting893.Main
end Component_14

open APSCounting893.Main
open Turing.MultiTapeTM
theorem solution
    (F n d M a I : Word → ℕ) (rootSource : Word → Word)
    (coeff : Word × (ℕ × ℕ) → Word) (j c h : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c h x.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hd : ComputableTidilyInPolyTime d encBits encNat)
    (hM : ComputableTidilyInPolyTime M encBits encNat)
    (ha : ComputableTidilyInPolyTime a encBits encNat)
    (hI : ComputableTidilyInPolyTime I encBits encNat)
    (hRootSource : ComputableTidilyInPolyTime rootSource encBits encBits)
    (hCoeff : ComputableTidilyInPolyTime coeff (encPair encBits (encPair encNat encNat)) encBits) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+125425) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 62 true++x)=F x) ∧
      ∀ (x : Word) (U V : Fin (n x) → MvPolynomial (Fin (n x)) ℚ)
        (r : Fin (n x) → ℚ) (rho : Fin (n x) → PowerSeries ℚ) (i : Fin (n x)),
        n x+1 ≤ x.length → I x=i.val →
        (∀ k,(U k).totalDegree ≤ d x) → (∀ k,(V k).totalDegree ≤ d x) →
        (∀ k,MvPolynomial.eval r (U k)=0) →
        (Matrix.of (fun u v : Fin (n x)=>MvPolynomial.eval r (MvPolynomial.pderiv v (U u)))).det≠0 →
        (∀ k,PowerSeries.constantCoeff (rho k)=r k) →
        (∀ k,MvPolynomial.aeval rho
          ((1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (U k)+
            MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (V k))=0) →
        rationalNodeValue F (rootSource x)=r i →
        let A : Matrix (Fin (n x)) (Fin (n x)) ℚ:=
          Matrix.of (fun u v=>MvPolynomial.eval r (MvPolynomial.pderiv v (U u)))
        let H : Fin (n x) → MvPolynomial (Fin (n x)) (Polynomial ℚ):=fun k=>
          (1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (U k)+
            MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (V k)
        let Q:=shiftScalePolynomialSystem H (fun k=>Polynomial.C (r k))
          (Matrix.of (fun u v=>Polynomial.C (A⁻¹ u v)))
        let P : Fin (n x) → MvPolynomial (Fin (n x+1)) ℚ:=fun k=>MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (fun l : Fin (n x)=>MvPolynomial.X l.succ) (Q k)
        (∀ (k : Fin (n x)) (t : Fin ((d x+2)^(n x+1))),
          rationalNodeValue F (coeff (x,(k.val,t.val)))=
            (P k).coeff (Finsupp.equivFunOnFinite.symm (fun l=>t.val/(d x+2)^l.val%(d x+2)))) →
        rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=
          Polynomial.eval (a x : ℚ) (PowerSeries.trunc (M x+1) (rho i)) := by
  exact actual_homotopy_root_truncation_evaluation_with_retained_oracle_proof F n d M a I rootSource coeff j c h hBits hHeight hPositive hn hd hM ha hI hRootSource hCoeff

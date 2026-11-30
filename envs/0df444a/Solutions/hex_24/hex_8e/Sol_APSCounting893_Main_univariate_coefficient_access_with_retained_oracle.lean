-- Prove2me | solution 1 for APSCounting893.Main.univariate_coefficient_access_with_retained_oracle
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T23:54:20.529857+00:00
-- url     : https://prove2.me/submissions/20356e8e-0c34-4998-81a1-c9afdc53c39a

import Definitions.hex_b9.hex_66.Def_APSCounting893_Main_BinaryOracleArithmetic
import Definitions.hex_12.hex_08.Def_APSCounting893_Main_ModularJacobianComputation
import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_a0.hex_0c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_BinaryDiv
import Definitions.hex_49.hex_b4.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Nat_Words
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic
import Theorems.hex_64.hex_f2.Thm_APSCounting893_Main_interpolation_weights_with_retained_oracle
import Theorems.hex_08.hex_29.Thm_APSCounting893_Main_uniform_rational_formula_with_retained_oracle
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_modAdd : ComputableTidilyInPolyTime
    (fun q : ℕ × (ℕ × ℕ) => modAdd q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encNat encNat)) encNat := by
  have hi := id' (encIn:=encPair encNat (encPair encNat encNat))
  exact binary_mod' (binary_add' hi.snd'.fst' hi.snd'.snd') hi.fst'

lemma native_modMul : ComputableTidilyInPolyTime
    (fun q : ℕ × (ℕ × ℕ) => modMul q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encNat encNat)) encNat := by
  have hi := id' (encIn:=encPair encNat (encPair encNat encNat))
  exact binary_mod' (binary_mul' hi.snd'.fst' hi.snd'.snd') hi.fst'

lemma native_modSub : ComputableTidilyInPolyTime
    (fun q : ℕ × (ℕ × ℕ) => modSub q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encNat encNat)) encNat := by
  have hi := id' (encIn:=encPair encNat (encPair encNat encNat))
  have hp := hi.fst'
  exact binary_mod' (binary_sub' (binary_add' (binary_mod' hi.snd'.fst' hp) hp)
    (binary_mod' hi.snd'.snd' hp)) hp

lemma native_modSigned : ComputableTidilyInPolyTime
    (fun q : ℕ × (Bool × ℕ) => modSigned q.1 q.2)
    (encPair encNat (encPair encBool encNat)) encNat := by
  have hi := id' (encIn:=encPair encNat (encPair encBool encNat))
  have hnegative := native_modSub.comp (hi.fst'.prod ((const 0).prod hi.snd'.snd'))
  have hpositive := binary_mod' hi.snd'.snd' hi.fst'
  exact hi.snd'.fst'.cond hnegative hpositive

lemma native_residueJetAdd : ComputableTidilyInPolyTime
    (fun q : ℕ × (ResidueJet × ResidueJet) => residueJetAdd q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encResidueJet encResidueJet)) encResidueJet := by
  have hi := id' (encIn:=encPair encNat (encPair encResidueJet encResidueJet))
  exact (native_modAdd.comp (hi.fst'.prod (hi.snd'.fst'.fst'.prod hi.snd'.snd'.fst'))).prod
    (native_modAdd.comp (hi.fst'.prod (hi.snd'.fst'.snd'.prod hi.snd'.snd'.snd')))

lemma native_residueJetSub : ComputableTidilyInPolyTime
    (fun q : ℕ × (ResidueJet × ResidueJet) => residueJetSub q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encResidueJet encResidueJet)) encResidueJet := by
  have hi := id' (encIn:=encPair encNat (encPair encResidueJet encResidueJet))
  exact (native_modSub.comp (hi.fst'.prod (hi.snd'.fst'.fst'.prod hi.snd'.snd'.fst'))).prod
    (native_modSub.comp (hi.fst'.prod (hi.snd'.fst'.snd'.prod hi.snd'.snd'.snd')))

lemma native_residueJetMul : ComputableTidilyInPolyTime
    (fun q : ℕ × (ResidueJet × ResidueJet) => residueJetMul q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encResidueJet encResidueJet)) encResidueJet := by
  have hi := id' (encIn:=encPair encNat (encPair encResidueJet encResidueJet))
  have hprod := native_modMul.comp (hi.fst'.prod (hi.snd'.fst'.fst'.prod hi.snd'.snd'.fst'))
  have hleft := native_modMul.comp (hi.fst'.prod (hi.snd'.fst'.fst'.prod hi.snd'.snd'.snd'))
  have hright := native_modMul.comp (hi.fst'.prod (hi.snd'.fst'.snd'.prod hi.snd'.snd'.fst'))
  exact hprod.prod (native_modAdd.comp (hi.fst'.prod (hleft.prod hright)))

end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_residueFractionAdd : ComputableTidilyInPolyTime
    (fun q : ℕ × (ResidueFraction × ResidueFraction) => residueFractionAdd q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encResidueFraction encResidueFraction)) encResidueFraction := by
  unfold residueFractionAdd residueJetAdd residueJetMul modAdd modMul encResidueFraction encResidueJet
  fun_prop

lemma native_residueFractionSub : ComputableTidilyInPolyTime
    (fun q : ℕ × (ResidueFraction × ResidueFraction) => residueFractionSub q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encResidueFraction encResidueFraction)) encResidueFraction := by
  unfold residueFractionSub residueJetSub residueJetMul modAdd modMul modSub encResidueFraction encResidueJet
  fun_prop

lemma native_residueFractionMul : ComputableTidilyInPolyTime
    (fun q : ℕ × (ResidueFraction × ResidueFraction) => residueFractionMul q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encResidueFraction encResidueFraction)) encResidueFraction := by
  unfold residueFractionMul residueJetMul modAdd modMul encResidueFraction encResidueJet
  fun_prop

lemma native_residueFractionDiv : ComputableTidilyInPolyTime
    (fun q : ℕ × (ResidueFraction × ResidueFraction) => residueFractionDiv q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encResidueFraction encResidueFraction)) encResidueFraction := by
  unfold residueFractionDiv residueJetMul modAdd modMul encResidueFraction encResidueJet
  fun_prop

end APSCounting893.Main
end Component_1

section Component_2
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
end Component_2

section Component_3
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
end Component_3

section Component_4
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
end Component_4

section Component_5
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
end Component_5

section Component_6
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime ConstantFreeRationalFormula
def weightedSumIndexWord (p : Word × ℕ) : Word:=frame p.1++p.2.bits
lemma native_weightedSumIndexWord :
    ComputableTidilyInPolyTime weightedSumIndexWord (encPair encBits encNat) encBits :=
  bitsAppend ((bitsFrame encBits).comp (fst encBits encNat)) (natBits.comp (snd encBits encNat))
def weightedSumLeafWord (z : Word) : Word:=
  decide (ofBits (dropFrame z)=0)::unframe z
lemma native_weightedSumLeafWord :
    ComputableTidilyInPolyTime weightedSumLeafWord encBits encBits :=
  bitsCons (decide_eq' (bitsToNat.comp ComputableTidilyInPolyTime.dropFrame) (const 0))
    ComputableTidilyInPolyTime.unframe
noncomputable def weightedSumTermFormula (u : Word) : ConstantFreeRationalFormula Word:=
  .prod 2 (fun q=>.input (weightedSumLeafWord (weightedSumIndexWord (u,q.val))))
noncomputable def weightedSumFormula (N : Word → ℕ) (x : Word) : ConstantFreeRationalFormula Word:=
  .sum (N x) (fun t=>weightedSumTermFormula (weightedSumIndexWord (x,t.val)))
lemma uniform_weighted_sum_formula (N : Word → ℕ)
    (hN : ComputableTidilyInPolyTime N encBits encNat) :
    UniformRationalFormulaFamily (weightedSumFormula N) := by
  have hInput:=uniform_native_input_formula weightedSumLeafWord native_weightedSumLeafWord
  have hTerm:=uniform_rational_formula_prod (fun _ : Word=>2) weightedSumIndexWord
    (fun z=>.input (weightedSumLeafWord z)) (const 2) native_weightedSumIndexWord hInput
  exact uniform_rational_formula_sum N weightedSumIndexWord weightedSumTermFormula
    hN native_weightedSumIndexWord hTerm
lemma weighted_sum_formula_depth (N : Word → ℕ) (x : Word) :
    (weightedSumFormula N x).depth ≤ 2 := by
  simp [weightedSumFormula,weightedSumTermFormula,ConstantFreeRationalFormula.depth]
lemma weighted_sum_formula_value (N : Word → ℕ) (x : Word) (v : Word → ℚ) :
    (weightedSumFormula N x).eval v=
      ∑ t : Fin (N x),v (true::weightedSumIndexWord (x,t.val))*
        v (false::weightedSumIndexWord (x,t.val)) := by
  simp only [weightedSumFormula,weightedSumTermFormula,ConstantFreeRationalFormula.eval]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Fin.prod_univ_two]
  change v (weightedSumLeafWord (weightedSumIndexWord (weightedSumIndexWord (x,t.val),0)))*
    v (weightedSumLeafWord (weightedSumIndexWord (weightedSumIndexWord (x,t.val),1)))=_
  have hLeaf (u : Word) (k : ℕ) :
      weightedSumLeafWord (weightedSumIndexWord (u,k))=(decide (k=0))::u := by
    simp only [weightedSumLeafWord,weightedSumIndexWord,unframe_frame_append,
      dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]
  rw [hLeaf,hLeaf]
  rfl
end APSCounting893.Main
end Component_6

section Component_7
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_rationalNodeMagnitude : ComputableTidilyInPolyTime rationalNodeMagnitude encBits encBits :=
  bitsAppend (const [false,false]) (id' (encIn:=encBits))
lemma native_rationalNodeSign : ComputableTidilyInPolyTime rationalNodeSign encBits encBits :=
  bitsAppend (const [false,true,false]) (id' (encIn:=encBits))
lemma native_rationalNodeDenominator : ComputableTidilyInPolyTime rationalNodeDenominator encBits encBits :=
  bitsAppend (const [false,true,true]) (id' (encIn:=encBits))
end APSCounting893.Main
end Component_7

section Component_8
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
def formulaNodeCode (x : Word) (path : List ℕ) : Word := encPair encBits (encList encNat) (x,path)
end APSCounting893.Main
end Component_8

section Component_9
set_option autoImplicit false
namespace APSCounting893.Main
lemma lagrange_integer_grid_coefficient (p : Polynomial ℚ) (d : ℕ) (hDegree : p.natDegree ≤ d) (e : ℕ) :
    p.coeff e=∑ i : Fin (d+1),p.eval ((i.val : ℚ)+1)*
      (Lagrange.basis Finset.univ (fun j : Fin (d+1)=>(j.val+1 : ℚ)) i).coeff e := by
  have hInj : Function.Injective (fun j : Fin (d+1)=>((j.val : ℚ)+1)) := by
    intro i j h
    apply Fin.ext
    exact_mod_cast (add_right_cancel h)
  have hDeg : p.degree < ((Finset.univ : Finset (Fin (d+1))).card : WithBot ℕ) := by
    apply lt_of_le_of_lt (Polynomial.degree_le_natDegree)
    simp only [Finset.card_univ,Fintype.card_fin]
    exact_mod_cast (Nat.lt_succ_of_le hDegree)
  have hh:=congrArg (fun q : Polynomial ℚ=>q.coeff e) (Lagrange.eq_interpolate (s:=Finset.univ) hInj.injOn hDeg)
  simpa only [Lagrange.interpolate_apply,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul] using hh
end APSCounting893.Main
end Component_9

section Component_10
set_option autoImplicit false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def retainedInterpolationField (field : Word → Word)
    (V : Word × ℕ → Word) (N E : Word → ℕ) (p : Word × Word) : Word :=
  let t:=ofBits (dropFrame p.2.tail)
  if p.2.headD false then true::true::field (V (p.1,t))
  else field (frame (frame (N p.1).bits++t.bits)++(E p.1).bits)
lemma native_retainedInterpolationField (field : Word → Word)
    (V : Word × ℕ → Word) (N E : Word → ℕ)
    (hField : ComputableTidilyInPolyTime field encBits encBits)
    (hV : ComputableTidilyInPolyTime V (encPair encBits encNat) encBits)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hE : ComputableTidilyInPolyTime E encBits encNat) :
    ComputableTidilyInPolyTime (retainedInterpolationField field V N E)
      (encPair encBits encBits) encBits := by
  have hx:=fst encBits encBits
  have hi:=snd encBits encBits
  have ht:=bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp (bitsTail.comp hi))
  have hLeft:=bitsCons (const true) (bitsCons (const true) (hField.comp (hV.comp (hx.prod ht))))
  have hWeight:=bitsAppend
    ((bitsFrame encBits).comp
      (bitsAppend ((bitsFrame encBits).comp (natBits.comp (hN.comp hx))) (natBits.comp ht)))
    (natBits.comp (hE.comp hx))
  exact ((headD (encA:=encBool) (encL:=encBits) false).comp hi).cond hLeft (hField.comp hWeight)

noncomputable def retainedGridBasisCoefficient (d a e : ℕ) : ℚ:=
  (Lagrange.basis Finset.univ (fun i : Fin (d+1)=>(i.val : ℚ)+1)
    ⟨a%(d+1),Nat.mod_lt _ (Nat.zero_lt_succ d)⟩).coeff e

lemma univariate_coefficient_access_with_retained_oracle_proof
    (F : Word → ℕ) (V : Word × ℕ → Word) (N E : Word → ℕ) (j c d : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hV : ComputableTidilyInPolyTime V (encPair encBits encNat) encBits)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hE : ComputableTidilyInPolyTime E encBits encNat) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+9951) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 6 true++x)=F x) ∧
      ∀ (x : Word) (p : Polynomial ℚ),p.natDegree ≤ N x →
        (∀ t : Fin (N x+1),rationalNodeValue F (V (x,t.val))=p.eval ((t.val : ℚ)+1)) →
        rationalNodeValue G (formulaNodeCode x [])=p.coeff (E x) := by
  obtain ⟨J,cj,dj,hJBits,hJHeight,hJPos,hCarry,hWeight⟩:=
    interpolation_weights_with_retained_oracle F j c d hBits hHeight
  let mag:=retainedInterpolationField rationalNodeMagnitude V N E
  let sign:=retainedInterpolationField rationalNodeSign V N E
  let den:=retainedInterpolationField rationalNodeDenominator V N E
  have hm:=native_retainedInterpolationField rationalNodeMagnitude V N E
    native_rationalNodeMagnitude hV hN hE
  have hs:=native_retainedInterpolationField rationalNodeSign V N E native_rationalNodeSign hV hN hE
  have hd:=native_retainedInterpolationField rationalNodeDenominator V N E
    native_rationalNodeDenominator hV hN hE
  have hDen : ∀ x i,0 < J (den (x,i)) := by
    intro x i
    dsimp only [den,retainedInterpolationField]
    split_ifs
    · rw [hCarry]
      exact hPositive _
    · exact hJPos _
  have hCount : ComputableTidilyInPolyTime (fun x=>N x+1) encBits encNat :=
    binary_add' hN (const 1)
  obtain ⟨G,C,D,hG,hGHeight,hGPos,hGCarry,hGValue⟩:=
    uniform_rational_formula_with_retained_oracle J (weightedSumFormula (fun x=>N x+1))
      mag sign den 2 (j+1069) cj dj hJBits hJHeight hDen hm hs hd
      (uniform_weighted_sum_formula _ hCount) (weighted_sum_formula_depth _)
  refine ⟨G,C,D,?_,hGHeight,hGPos,?_,?_⟩
  · have hLevel : j+1069+4+4439*2=j+9951 := by omega
    rw [hLevel] at hG
    exact hG
  · intro x
    have h:=hGCarry (true::true::x)
    exact h.trans (hCarry x)
  · intro x p hp hValues
    have hOut:=hGValue x
    change rationalNodeValue G (formulaNodeCode x [])=_ at hOut
    rw [hOut,weighted_sum_formula_value]
    rw [lagrange_integer_grid_coefficient p (N x) hp (E x)]
    apply Finset.sum_congr rfl
    intro t ht
    let v : Word → ℚ:=fun i=>
      (if (J (sign (x,i))).testBit 0 then -(J (mag (x,i)) : ℚ)
        else (J (mag (x,i)) : ℚ))/(J (den (x,i)) : ℚ)
    change v (true::weightedSumIndexWord (x,t.val))*
      v (false::weightedSumIndexWord (x,t.val))=_
    have hLeft : v (true::weightedSumIndexWord (x,t.val))=
        rationalNodeValue F (V (x,t.val)) := by
      simp only [v,mag,sign,den,retainedInterpolationField,weightedSumIndexWord,List.tail_cons,
        List.headD_cons,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits,ite_true,hCarry]
      rfl
    have hRight : v (false::weightedSumIndexWord (x,t.val))=
        rationalNodeValue J (frame (frame (N x).bits++t.val.bits)++(E x).bits) := by
      simp only [v,mag,sign,den,retainedInterpolationField,weightedSumIndexWord,List.tail_cons,
        List.headD_cons,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits,Bool.false_eq_true,
        ite_false]
      rfl
    rw [hLeft,hRight,hValues]
    congr 1
    let w:=frame (frame (N x).bits++t.val.bits)++(E x).bits
    have h:=hWeight w
    change rationalNodeValue J w=retainedGridBasisCoefficient
      (ofBits (unframe (unframe w))) (ofBits (dropFrame (unframe w))) (ofBits (dropFrame w)) at h
    simp only [w,unframe_frame_append,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits] at h
    rw [h]
    unfold retainedGridBasisCoefficient
    have hi : (⟨t.val%(N x+1),Nat.mod_lt _ (Nat.zero_lt_succ (N x))⟩ : Fin (N x+1))=t :=
      Fin.ext (Nat.mod_eq_of_lt t.isLt)
    rw [hi]
end APSCounting893.Main
end Component_10

open APSCounting893.Main
open Turing.MultiTapeTM
theorem solution
    (F : Word → ℕ) (V : Word × ℕ → Word) (N E : Word → ℕ) (j c d : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hV : ComputableTidilyInPolyTime V (encPair encBits encNat) encBits)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hE : ComputableTidilyInPolyTime E encBits encNat) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+9951) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 6 true++x)=F x) ∧
      ∀ (x : Word) (p : Polynomial ℚ),p.natDegree ≤ N x →
        (∀ t : Fin (N x+1),rationalNodeValue F (V (x,t.val))=p.eval ((t.val : ℚ)+1)) →
        rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=p.coeff (E x) := by
  exact univariate_coefficient_access_with_retained_oracle_proof F V N E j c d hBits hHeight hPositive hV hN hE

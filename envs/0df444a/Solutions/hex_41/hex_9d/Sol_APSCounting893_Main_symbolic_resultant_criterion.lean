-- Prove2me | solution 1 for APSCounting893.Main.symbolic_resultant_criterion
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T09:13:46.436862+00:00
-- url     : https://prove2.me/submissions/6e0a81ee-3003-4c8b-a10c-403d844129aa

import Definitions.hex_44.hex_ad.Def_APSCounting893_Main_AuxiliaryResultantData
import Definitions.hex_0e.hex_67.Def_APSCounting893_Main_CoefficientLanguages
import Definitions.hex_19.hex_c9.Def_APSCounting893_Main_Resultant
import Definitions.hex_9d.hex_93.Def_APSCounting893_Main_SampledResultant
import Definitions.hex_af.hex_2d.Def_APSCounting893_Main_SymbolicSampledResultant
import Mathlib
import Theorems.hex_0d.hex_1e.Thm_APSCounting893_Main_generic_resultant_parameters
import Theorems.hex_b2.hex_82.Thm_APSCounting893_Main_nested_trailing_specialization
import Theorems.hex_81.hex_5a.Thm_APSCounting893_Main_resultant_criterion_for_aps
import Theorems.hex_78.hex_30.Thm_APSCounting893_Main_symbolic_sampled_resultant_properties
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main

lemma imageClosure_algDim_cast {n m k : ℕ} (F : PolynomialMap ℂ n m) (h : m=k) :
    RSCapacity.algDim (imageClosure (fun j : Fin k => F (Fin.cast h.symm j))) =
      RSCapacity.algDim (imageClosure F) := by
  subst k
  rfl

lemma ReducedCircuit.rawMap_dimension (I : ReducedCircuit) :
    RSCapacity.algDim (imageClosure I.rawMap.F) = ((I.n : ℕ∞) : WithBot ℕ∞) := by
  exact (imageClosure_algDim_cast (rationalComplexPolynomials I.C) I.outputCount).trans I.dimension

end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

noncomputable def polynomialGateValue (P : CoefficientPresentation) {n : ℕ}
    (prior : List (MvPolynomial (Fin n) P.Field)) : ArithmeticGate n → Option (MvPolynomial (Fin n) P.Field)
  | .variable i => some (MvPolynomial.X i)
  | .constant cs => some (MvPolynomial.C (P.scalar cs))
  | .add a b => do return (← prior[a]?) + (← prior[b]?)
  | .sub a b => do return (← prior[a]?) - (← prior[b]?)
  | .mul a b => do return (← prior[a]?) * (← prior[b]?)
  | .div _ _ => none

noncomputable def polynomialCircuitStep (P : CoefficientPresentation) {n : ℕ}
    (acc : Option (List (MvPolynomial (Fin n) P.Field))) (g : ArithmeticGate n) :
    Option (List (MvPolynomial (Fin n) P.Field)) := do
  let prior ← acc
  let value ← polynomialGateValue P prior g
  return prior ++ [value]

noncomputable def polynomialCircuitValues (P : CoefficientPresentation) {n : ℕ}
    (C : ArithmeticCircuit n) : Option (List (MvPolynomial (Fin n) P.Field)) :=
  C.gates.foldl (polynomialCircuitStep P) (some [])

lemma polynomialGateValue_fraction {n : ℕ} (P : CoefficientPresentation)
    (prior : List (MvPolynomial (Fin n) P.Field)) (g : ArithmeticGate n)
    (hg : match g with | .div _ _ => False | _ => True) :
    gateValue P (prior.map (algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n))) g =
      (polynomialGateValue P prior g).map (algebraMap _ (CircuitFunctionField P n)) := by
  cases g with
  | «variable» i => rfl
  | «constant» cs => rfl
  | add a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [gateValue,polynomialGateValue,List.getElem?_map,ha,hb,map_add]
  | sub a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [gateValue,polynomialGateValue,List.getElem?_map,ha,hb,map_sub]
  | mul a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [gateValue,polynomialGateValue,List.getElem?_map,ha,hb,map_mul]
  | div a b => exact hg.elim

lemma polynomialCircuitValues_fraction {n : ℕ} (P : CoefficientPresentation) (C : ArithmeticCircuit n)
    (hdf : ∀ g ∈ C.gates, match g with | .div _ _ => False | _ => True) :
    circuitValues P C = (polynomialCircuitValues P C).map
      (List.map (algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n))) := by
  let f := algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n)
  have hstep (acc : Option (List (MvPolynomial (Fin n) P.Field))) (g : ArithmeticGate n)
      (hg : match g with | .div _ _ => False | _ => True) :
      (do
        let prior ← acc.map (List.map f)
        let value ← gateValue P prior g
        pure (prior ++ [value])) = (polynomialCircuitStep P acc g).map (List.map f) := by
    cases acc with
    | none => rfl
    | some prior =>
      change (gateValue P (prior.map f) g).bind (fun value => some (prior.map f ++ [value])) = _
      rw [polynomialGateValue_fraction P prior g hg]
      cases hval : polynomialGateValue P prior g <;>
        simp [polynomialCircuitStep,hval,f]
  have hfold (gs : List (ArithmeticGate n))
      (hgs : ∀ g ∈ gs, match g with | .div _ _ => False | _ => True)
      (acc : Option (List (MvPolynomial (Fin n) P.Field))) :
      gs.foldl (fun acc g => do
        let prior ← acc
        let value ← gateValue P prior g
        pure (prior ++ [value])) (acc.map (List.map f)) =
      (gs.foldl (polynomialCircuitStep P) acc).map (List.map f) := by
    induction gs generalizing acc with
    | nil => rfl
    | cons g gs ih =>
      rw [List.foldl_cons,List.foldl_cons,hstep acc g (hgs g (by simp))]
      exact ih (fun g hg => hgs g (by simp [hg])) _
  exact hfold C.gates hdf (some [])

end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma polynomialGateValue_degree {n : ℕ} (P : CoefficientPresentation)
    (prior : List (MvPolynomial (Fin n) P.Field)) (g : ArithmeticGate n)
    (f : MvPolynomial (Fin n) P.Field) (hf : polynomialGateValue P prior g=some f) :
    f.totalDegree ≤ gateFormalDegree (prior.map MvPolynomial.totalDegree) g := by
  cases g with
  | «variable» i =>
    simp only [polynomialGateValue,Option.some.injEq] at hf
    subst f
    simp [gateFormalDegree]
  | «constant» cs =>
    simp only [polynomialGateValue,Option.some.injEq] at hf
    subst f
    simp [gateFormalDegree]
  | add a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [polynomialGateValue,ha,hb] at hf
    subst f
    simpa [gateFormalDegree,List.getElem?_map,ha,hb] using MvPolynomial.totalDegree_add _ _
  | sub a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [polynomialGateValue,ha,hb] at hf
    subst f
    simpa [gateFormalDegree,List.getElem?_map,ha,hb] using MvPolynomial.totalDegree_sub _ _
  | mul a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [polynomialGateValue,ha,hb] at hf
    subst f
    simpa [gateFormalDegree,List.getElem?_map,ha,hb] using MvPolynomial.totalDegree_mul _ _
  | div a b => simp [polynomialGateValue] at hf

end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main

lemma list_getD_le_of_forall₂ {xs ys : List ℕ} (h : List.Forall₂ (· ≤ ·) xs ys) (i : ℕ) :
    (xs[i]?).getD 0 ≤ (ys[i]?).getD 0 := by
  induction h generalizing i with
  | nil => simp
  | @cons a b xs ys hab htail ih =>
    cases i with
    | zero => simpa using hab
    | succ i => simpa using ih i

lemma gateFormalDegree_mono {n : ℕ} {xs ys : List ℕ} (h : List.Forall₂ (· ≤ ·) xs ys)
    (g : ArithmeticGate n) : gateFormalDegree xs g ≤ gateFormalDegree ys g := by
  cases g with
  | «variable» i => rfl
  | «constant» cs => rfl
  | add a b | sub a b | div a b => exact max_le_max (list_getD_le_of_forall₂ h a) (list_getD_le_of_forall₂ h b)
  | mul a b => exact Nat.add_le_add (list_getD_le_of_forall₂ h a) (list_getD_le_of_forall₂ h b)

end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma polynomialCircuitFold_none {n : ℕ} (P : CoefficientPresentation) (gs : List (ArithmeticGate n)) :
    gs.foldl (polynomialCircuitStep P) none=none := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change gs.foldl (polynomialCircuitStep P) none=none
    exact ih

lemma polynomialCircuitFold_degrees {n : ℕ} (P : CoefficientPresentation) (gs : List (ArithmeticGate n))
    (prior : List (MvPolynomial (Fin n) P.Field)) (ds : List ℕ)
    (hprior : List.Forall₂ (· ≤ ·) (prior.map MvPolynomial.totalDegree) ds)
    (out : List (MvPolynomial (Fin n) P.Field))
    (hout : gs.foldl (polynomialCircuitStep P) (some prior)=some out) :
    List.Forall₂ (· ≤ ·) (out.map MvPolynomial.totalDegree)
      (gs.foldl (fun ds g => ds++[gateFormalDegree ds g]) ds) := by
  induction gs generalizing prior ds with
  | nil =>
    have heq : prior=out := Option.some.inj hout
    subst out
    exact hprior
  | cons g gs ih =>
    cases hv : polynomialGateValue P prior g with
    | none =>
      have hs : polynomialCircuitStep P (some prior) g=none := by simp [polynomialCircuitStep,hv]
      rw [List.foldl_cons,hs,polynomialCircuitFold_none] at hout
      cases hout
    | some v =>
      have hs : polynomialCircuitStep P (some prior) g=some (prior++[v]) := by simp [polynomialCircuitStep,hv]
      rw [List.foldl_cons,hs] at hout
      rw [List.foldl_cons]
      apply ih (prior++[v]) (ds++[gateFormalDegree ds g]) ?_ hout
      rw [List.map_append]
      apply List.rel_append hprior
      exact .cons ((polynomialGateValue_degree P prior g v hv).trans (gateFormalDegree_mono hprior g)) .nil

lemma polynomialCircuitValues_degrees {n : ℕ} (P : CoefficientPresentation) (C : ArithmeticCircuit n)
    (prior : List (MvPolynomial (Fin n) P.Field)) (hp : polynomialCircuitValues P C=some prior) :
    List.Forall₂ (· ≤ ·) (prior.map MvPolynomial.totalDegree) (formalDegrees C) :=
  polynomialCircuitFold_degrees P C.gates [] [] .nil prior hp

end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma circuitPolynomials_eq_of_polynomial_values {n : ℕ} (P : CoefficientPresentation)
    (C : ArithmeticCircuit n) (prior : List (MvPolynomial (Fin n) P.Field))
    (hv : circuitValues P C = some (prior.map (algebraMap _ (CircuitFunctionField P n))))
    (j : Fin C.outputs.length) : circuitPolynomials P C j=(prior[C.outputs[j]]?).getD 0 := by
  classical
  let f := algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n)
  let v := ((circuitValues P C).getD [])[C.outputs[j]]?.getD 0
  let p := (prior[C.outputs[j]]?).getD 0
  have hp : f p=v := by
    dsimp only [v,p]
    rw [hv]
    simp only [Option.getD_some,List.getElem?_map]
    cases hh : prior[C.outputs[j]]? <;> simp [f,hh]
  have hex : ∃ p : MvPolynomial (Fin n) P.Field, f p=v := ⟨p,hp⟩
  have hchosen : f (circuitPolynomials P C j)=v := by
    unfold circuitPolynomials
    dsimp only
    rw [dif_pos hex]
    exact Classical.choose_spec hex
  exact (IsFractionRing.injective _ _) (hchosen.trans hp.symm)

lemma polynomialCircuitValues_exists_of_valid_divisionFree {n : ℕ} (P : CoefficientPresentation)
    (C : ArithmeticCircuit n) (hvalid : ValidCircuit P C)
    (hdf : ∀ g ∈ C.gates, match g with | .div _ _ => False | _ => True) :
    ∃ prior : List (MvPolynomial (Fin n) P.Field), polynomialCircuitValues P C=some prior ∧
      ∀ j : Fin C.outputs.length, circuitPolynomials P C j=(prior[C.outputs[j]]?).getD 0 := by
  have hv:=polynomialCircuitValues_fraction P C hdf
  obtain ⟨values,hvalues,_⟩:=hvalid.2
  cases hp : polynomialCircuitValues P C with
  | none => rw [hp,Option.map_none,hvalues] at hv;cases hv
  | some prior =>
    refine ⟨prior,rfl,?_⟩
    have heq : circuitValues P C=some (prior.map (algebraMap _ (CircuitFunctionField P n))) := by
      simpa only [hp,Option.map_some] using hv
    exact circuitPolynomials_eq_of_polynomial_values P C prior heq

end APSCounting893.Main
end Component_5

section Component_6
set_option autoImplicit false
open MvPolynomial
namespace APSCounting893.Main
lemma coefficientMap_totalDegree_le {K L σ : Type} [CommSemiring K] [CommSemiring L]
    (f : K →+* L) (p : MvPolynomial σ K) :
    (MvPolynomial.map f p).totalDegree ≤ p.totalDegree := by
  classical
  exact Finset.sup_mono (MvPolynomial.support_map_subset f p)
end APSCounting893.Main
end Component_6

section Component_7
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace APSCounting893.Main

lemma divisionFree_circuitPolynomials_totalDegree_le {n : ℕ} (P : CoefficientPresentation)
    (C : ArithmeticCircuit n) (hvalid : ValidCircuit P C)
    (hdf : ∀ g ∈ C.gates, match g with | .div _ _ => False | _ => True)
    (j : Fin C.outputs.length) : (circuitPolynomials P C j).totalDegree≤outputFormalDegree C j := by
  obtain ⟨prior,hp,hchosen⟩:=polynomialCircuitValues_exists_of_valid_divisionFree P C hvalid hdf
  rw [hchosen j]
  have hh:=list_getD_le_of_forall₂ (polynomialCircuitValues_degrees P C prior hp) C.outputs[j]
  change _≤((formalDegrees C)[C.outputs[j]]?).getD 0
  cases ha : prior[C.outputs[j]]? <;>
    simpa only [List.getElem?_map,ha,Option.map_none,Option.map_some,Option.getD_none,Option.getD_some,MvPolynomial.totalDegree_zero] using hh

lemma ReducedCircuit.output_degree_le (I : ReducedCircuit) (j : Fin (I.n+1)) :
    (I.rawMap.F j).totalDegree ≤ max 1 (outputFormalDegree I.C (Fin.cast I.outputCount.symm j)) := by
  have hh:=divisionFree_circuitPolynomials_totalDegree_le .rational I.C I.valid I.divisionFree (Fin.cast I.outputCount.symm j)
  have hm := (coefficientMap_totalDegree_le (algebraMap ℚ ℂ) (circuitPolynomials .rational I.C (Fin.cast I.outputCount.symm j))).trans hh
  change _ ≤ max 1 (outputFormalDegree I.C (Fin.cast I.outputCount.symm j))
  exact hm.trans (le_max_right _ _)

end APSCounting893.Main
end Component_7

section Component_8
set_option autoImplicit false
namespace APSCounting893.Main

noncomputable def ReducedCircuit.geometry (I : ReducedCircuit) : ReducedMap where
  toRawMap := I.rawMap
  positive := I.positive
  degree_ge_two := le_max_left _ _
  degree_bound := by
    intro j
    apply (I.output_degree_le j).trans
    apply max_le
    · exact (by
        change 1 ≤ max 2 (Finset.univ.sup (outputFormalDegree I.C))
        omega)
    · change outputFormalDegree I.C (Fin.cast I.outputCount.symm j) ≤
        max 2 (Finset.univ.sup (outputFormalDegree I.C))
      exact (Finset.le_sup (f:=outputFormalDegree I.C) (Finset.mem_univ _)).trans (le_max_right _ _)
  dimension := I.rawMap_dimension

end APSCounting893.Main
end Component_8

section Component_9
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace APSCounting893.Main

lemma encodeNat_length_pos (n : ℕ) : 0<(encodeNat n).length := by
  simp [encodeNat]

lemma arithmeticGate_encode_length_pos {n : ℕ} (g : ArithmeticGate n) : 0<g.encode.length := by
  cases g <;> simp [ArithmeticGate.encode,encodeNat]

lemma gates_length_le_flatMap_encode {n : ℕ} (gs : List (ArithmeticGate n)) :
    gs.length≤(gs.flatMap ArithmeticGate.encode).length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have hg:=arithmeticGate_encode_length_pos g
    simp only [List.length_cons,List.flatMap_cons,List.length_append]
    omega

lemma circuit_gates_length_le_encode {n : ℕ} (C : ArithmeticCircuit n) : C.gates.length≤C.encode.length := by
  have hh:=gates_length_le_flatMap_encode C.gates
  simp only [ArithmeticCircuit.encode,encodeList,List.length_append]
  omega

lemma output_count_le_encode {n : ℕ} (C : ArithmeticCircuit n) : C.outputs.length≤C.encode.length := by
  have hh : C.outputs.length≤(C.outputs.flatMap encodeNat).length := by
    induction C.outputs with
    | nil => rfl
    | cons o os ih =>
      have ho:=encodeNat_length_pos o
      simp only [List.length_cons,List.flatMap_cons,List.length_append]
      omega
  simp only [ArithmeticCircuit.encode,encodeList,List.length_append]
  omega

lemma ReducedCircuit.dimension_le_encode (I : ReducedCircuit) : I.n+1≤I.C.encode.length := by
  rw [←I.outputCount]
  exact output_count_le_encode I.C

end APSCounting893.Main
end Component_9

section Component_10
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace APSCounting893.Main

lemma natList_getD_bound (xs : List ℕ) (M : ℕ) (h : ∀ d ∈ xs,d≤M) (i : ℕ) : (xs[i]?).getD 0≤M := by
  cases hi : xs[i]? with
  | none => simp [hi]
  | some v => simpa only [hi,Option.getD_some] using h v (List.mem_of_getElem? hi)

lemma gateFormalDegree_le_double {n : ℕ} (xs : List ℕ) (M : ℕ) (hM : 1≤M)
    (h : ∀ d ∈ xs,d≤M) (g : ArithmeticGate n) : gateFormalDegree xs g≤2*M := by
  cases g with
  | «variable» i => change 1≤2*M;omega
  | «constant» cs => exact Nat.zero_le _
  | add a b | sub a b | div a b =>
    exact (max_le (natList_getD_bound xs M h a) (natList_getD_bound xs M h b)).trans (by omega)
  | mul a b =>
    have ha:=natList_getD_bound xs M h a
    have hb:=natList_getD_bound xs M h b
    change (xs[a]?).getD 0+(xs[b]?).getD 0≤2*M
    omega

lemma formalDegree_fold_bound {n : ℕ} (gs : List (ArithmeticGate n)) (xs : List ℕ) (M : ℕ)
    (hM : 1≤M) (h : ∀ d ∈ xs,d≤M) :
    ∀ d ∈ gs.foldl (fun xs g => xs++[gateFormalDegree xs g]) xs,d≤2^gs.length*M := by
  induction gs generalizing xs M with
  | nil => simpa using h
  | cons g gs ih =>
    have hnew : ∀ d ∈ xs++[gateFormalDegree xs g],d≤2*M := by
      intro d hd
      rcases List.mem_append.mp hd with hd|hd
      · exact (h d hd).trans (by omega)
      · have heq : d=gateFormalDegree xs g := by simpa using hd
        rw [heq]
        exact gateFormalDegree_le_double xs M hM h g
    intro d hd
    have hh:=ih (xs++[gateFormalDegree xs g]) (2*M) (by omega) hnew d hd
    simpa [pow_succ,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hh

lemma formalDegrees_entry_le_exponential {n : ℕ} (C : ArithmeticCircuit n) (i : ℕ) :
    ((formalDegrees C)[i]?).getD 0≤2^C.gates.length := by
  apply natList_getD_bound
  simpa only [formalDegrees,mul_one] using formalDegree_fold_bound C.gates [] 1 le_rfl (by simp)

lemma outputFormalDegree_le_exponential {n : ℕ} (C : ArithmeticCircuit n) (j : Fin C.outputs.length) :
    outputFormalDegree C j≤2^C.gates.length := formalDegrees_entry_le_exponential C C.outputs[j]

end APSCounting893.Main
end Component_10

section Component_11
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace APSCounting893.Main

lemma outputFormalDegree_le_input_exponential {n : ℕ} (C : ArithmeticCircuit n)
    (j : Fin C.outputs.length) : outputFormalDegree C j ≤ 2 ^ C.encode.length := by
  exact (outputFormalDegree_le_exponential C j).trans
    (Nat.pow_le_pow_right (by omega) (circuit_gates_length_le_encode C))

lemma ReducedCircuit.degree_le_input_exponential (I : ReducedCircuit) :
    I.rawMap.d ≤ 2 ^ (I.C.encode.length+1) := by
  have hone : 1 ≤ 2^I.C.encode.length := Nat.one_le_pow _ _ (by omega)
  change max 2 (Finset.univ.sup (outputFormalDegree I.C)) ≤ _
  apply max_le
  · rw [pow_succ]; omega
  · apply (Finset.sup_le ?_).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
    intro j hj
    exact outputFormalDegree_le_input_exponential I.C j

lemma ReducedCircuit.output_degree_le_input_exponential (I : ReducedCircuit) (j : Fin (I.n+1)) :
    (I.rawMap.F j).totalDegree ≤ 2 ^ (I.C.encode.length+1) := by
  apply (I.output_degree_le j).trans
  apply max_le
  · exact Nat.one_le_pow _ _ (by omega)
  · exact (outputFormalDegree_le_input_exponential I.C _).trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))

lemma ReducedCircuit.dimension_le_input_length (I : ReducedCircuit) : I.n ≤ I.C.encode.length := by
  have := I.dimension_le_encode
  omega

lemma ReducedCircuit.homogenizingDegrees_pos (I : ReducedCircuit)
    (i : Fin (I.n + (I.n+1))) : 0 < I.homogenizingDegrees i := by
  unfold ReducedCircuit.homogenizingDegrees
  generalize Fin.cast (Nat.add_comm _ _) i = j
  refine Fin.addCases ?_ ?_ j
  · intro j
    simp
  · intro j
    simp

lemma ReducedCircuit.homogenizingDegrees_le (I : ReducedCircuit)
    (i : Fin (I.n + (I.n+1))) : I.homogenizingDegrees i ≤ I.rawMap.d := by
  unfold ReducedCircuit.homogenizingDegrees
  generalize Fin.cast (Nat.add_comm _ _) i = j
  refine Fin.addCases ?_ ?_ j
  · intro j
    simp only [Fin.addCases_left]
    change max 1 (outputFormalDegree I.C _) ≤ max 2 (Finset.univ.sup (outputFormalDegree I.C))
    exact max_le_max (by omega) (Finset.le_sup (f := outputFormalDegree I.C) (Finset.mem_univ _))
  · intro j
    simp only [Fin.addCases_right]
    change 1 ≤ max 2 _
    omega

end APSCounting893.Main
end Component_11

section Component_12
set_option autoImplicit false
set_option maxHeartbeats 500000
open MvPolynomial
namespace APSCounting893.Main

lemma homogenizeAll_coefficient_map {K L : Type} [CommRing K] [CommRing L] {n : ℕ}
    (f : K →+* L) (d : ℕ) (p : MvPolynomial (Fin n) K) :
    MvPolynomial.map f (homogenizeAll d p)=homogenizeAll d (MvPolynomial.map f p) := by
  classical
  unfold homogenizeAll
  rw [map_sum]
  simp only [MvPolynomial.map_monomial,MvPolynomial.coeff_map]
  apply (Finset.sum_subset (MvPolynomial.support_map_subset f p) ?_).symm
  intro e he hne
  have hz : f (p.coeff e)=0 := by
    by_contra hn
    exact hne (by simpa only [MvPolynomial.mem_support_iff,MvPolynomial.coeff_map] using hn)
  rw [hz]
  exact MvPolynomial.monomial_zero

end APSCounting893.Main
end Component_12

section Component_13
set_option autoImplicit false
set_option maxHeartbeats 800000
open MvPolynomial
namespace APSCounting893.Main


lemma equationWithAux_eq_auxiliaryEquation (F : RawMap) (c alpha : Fin F.n → ℂ)
    (i : Fin (F.n+(F.n+1))) : equationWithAux F c alpha i=auxiliaryEquation F.F c alpha i := by
  unfold equationWithAux affineLineEquations auxiliaryEquation
  generalize Fin.cast (Nat.add_comm _ _) i = j
  refine Fin.addCases ?_ ?_ j
  · intro j
    simp only [Fin.addCases_left,map_sub,MvPolynomial.map_X,MvPolynomial.map_rename,MvPolynomial.map_map]
    congr 2
    apply congrArg (fun f => MvPolynomial.map f (F.F j))
    ext z
    simp
  · intro j
    simp [Fin.addCases_right]

lemma auxiliaryEquation_map {K L : Type} [CommRing K] [CommRing L] {n : ℕ}
    (f : K →+* L) (F : Fin (n+1) → MvPolynomial (Fin n) K) (c alpha : Fin n → K)
    (i : Fin (n+(n+1))) :
    MvPolynomial.map (MvPolynomial.map f) (auxiliaryEquation F c alpha i)=
      auxiliaryEquation (fun j => MvPolynomial.map f (F j)) (fun j => f (c j)) (fun j => f (alpha j)) i := by
  unfold auxiliaryEquation
  generalize Fin.cast (Nat.add_comm _ _) i = j
  refine Fin.addCases ?_ ?_ j
  · intro j
    simp only [Fin.addCases_left,map_sub,MvPolynomial.map_X,MvPolynomial.map_rename,MvPolynomial.map_map]
    congr 2
    apply congrArg (fun g => MvPolynomial.map g (F j))
    ext z
    simp
  · intro j
    simp [Fin.addCases_right]


lemma auxiliaryHForm_map {K L : Type} [CommRing K] [CommRing L] {n : ℕ}
    (f : K →+* L) (lambda : Fin (n+1) → K) :
    MvPolynomial.map (MvPolynomial.map f) (auxiliaryHForm lambda)=auxiliaryHForm (fun j => f (lambda j)) := by
  simp [auxiliaryHForm,map_sum]

end APSCounting893.Main
end Component_13

section Component_14
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

lemma auxiliaryEquation_output_degree {K : Type} [CommRing K] [Nontrivial K] {n : ℕ}
    (F : Fin (n+1) → MvPolynomial (Fin n) K) (c alpha : Fin n → K) (j : Fin (n+1)) :
    (auxiliaryEquation F c alpha (Fin.cast (Nat.add_comm _ _) (j.castAdd n))).totalDegree ≤
      max 1 (F j).totalDegree := by
  simp only [auxiliaryEquation,Fin.cast_cast,Fin.cast_eq_self,Fin.addCases_left]
  apply (MvPolynomial.totalDegree_sub _ _).trans
  apply max_le_max
  · exact (MvPolynomial.totalDegree_X _).le
  · exact (MvPolynomial.totalDegree_rename_le _ _).trans (coefficientMap_totalDegree_le _ _)

lemma auxiliaryEquation_normalization_degree {K : Type} [CommRing K] [Nontrivial K] {n : ℕ}
    (F : Fin (n+1) → MvPolynomial (Fin n) K) (c alpha : Fin n → K) (j : Fin n) :
    (auxiliaryEquation F c alpha (Fin.cast (Nat.add_comm _ _) (j.natAdd (n+1)))).totalDegree ≤ 1 := by
  simp only [auxiliaryEquation,Fin.cast_cast,Fin.cast_eq_self,Fin.addCases_right]
  apply (MvPolynomial.totalDegree_sub _ _).trans
  apply max_le
  · apply (MvPolynomial.totalDegree_sub _ _).trans
    apply max_le
    · simp
    · apply (MvPolynomial.totalDegree_mul _ _).trans
      simp
  · rw [MvPolynomial.totalDegree_C]
    omega

lemma ReducedCircuit.homogenizingDegrees_valid (I : ReducedCircuit) (c alpha : Fin I.n → ℂ) :
    HomogenizingDegrees I.rawMap c alpha I.homogenizingDegrees := by
  intro i
  refine ⟨I.homogenizingDegrees_pos i,I.homogenizingDegrees_le i,?_⟩
  change (equationWithAux I.rawMap c alpha i).totalDegree ≤ I.homogenizingDegrees i
  have he:=equationWithAux_eq_auxiliaryEquation I.rawMap c alpha i
  change (equationWithAux I.rawMap c alpha i)=auxiliaryEquation I.rawMap.F c alpha i at he
  rw [he]
  have hh : Fin.cast (Nat.add_comm (I.n+1) I.n)
      (Fin.cast (Nat.add_comm I.n (I.n+1)) i)=i := rfl
  rw [←hh]
  generalize Fin.cast (Nat.add_comm I.n (I.n+1)) i = j
  refine Fin.addCases ?_ ?_ j
  · intro j
    apply (auxiliaryEquation_output_degree I.rawMap.F c alpha j).trans
    simp only [ReducedCircuit.homogenizingDegrees,Fin.cast_cast,Fin.cast_eq_self,Fin.addCases_left]
    exact max_le (le_max_left _ _) (I.output_degree_le j)
  · intro j
    simp only [ReducedCircuit.homogenizingDegrees,Fin.cast_cast,Fin.cast_eq_self,Fin.addCases_right]
    have hd:=auxiliaryEquation_normalization_degree I.rawMap.F c alpha j
    change (auxiliaryEquation I.rawMap.F c alpha (Fin.cast (Nat.add_comm (I.n+1) I.n) (j.natAdd (I.n+1)))).totalDegree ≤ 1
    exact hd


end APSCounting893.Main
end Component_14

section Component_15
set_option autoImplicit false
namespace APSCounting893.Main

lemma sample_parameter_independence {n : ℕ}
    (c alpha : Fin n → ℂ) (lambda : Fin (n+1) → ℂ)
    (h : AlgebraicIndependent ℚ (Sum.elim lambda (Sum.elim alpha c))) :
    AlgebraicIndependent ℚ (Fin.addCases (Fin.addCases c alpha) lambda) := by
  let e : Fin (n+n+(n+1)) ≃ (Fin (n+1) ⊕ (Fin n ⊕ Fin n)) :=
    { toFun := Fin.addCases
        (Fin.addCases (fun i => Sum.inr (Sum.inr i)) (fun i => Sum.inr (Sum.inl i)))
        Sum.inl
      invFun := Sum.elim (fun i => i.natAdd (n+n))
        (Sum.elim (fun i => (i.natAdd n).castAdd (n+1))
          (fun i => (i.castAdd n).castAdd (n+1)))
      left_inv := by
        intro i
        refine Fin.addCases ?_ ?_ i
        · intro j
          refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp only [Fin.addCases_left,Fin.addCases_right,Sum.elim_inl,Sum.elim_inr]
        · intro j
          simp only [Fin.addCases_left,Fin.addCases_right,Sum.elim_inl,Sum.elim_inr]
      right_inv := by
        intro i
        rcases i with i | i
        · simp only [Fin.addCases_left,Fin.addCases_right,Sum.elim_inl,Sum.elim_inr]
        · rcases i with i | i <;> simp only [Fin.addCases_left,Fin.addCases_right,Sum.elim_inl,Sum.elim_inr] }
  have hFunction :
      (Sum.elim lambda (Sum.elim alpha c) ∘ e) =
        Fin.addCases (Fin.addCases c alpha) lambda := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp only [e,Equiv.coe_fn_mk,Function.comp_apply,Fin.addCases_left,Fin.addCases_right,
        Sum.elim_inl,Sum.elim_inr]
    · intro j
      simp only [e,Equiv.coe_fn_mk,Function.comp_apply,Fin.addCases_left,Fin.addCases_right,
        Sum.elim_inl,Sum.elim_inr]
  rw [←hFunction]
  exact h.comp e e.injective

end APSCounting893.Main
end Component_15

section Component_16
set_option autoImplicit false
namespace APSCounting893.Main

lemma resultant_criterion_eval_zero (R : Aux) :
    (resultantCriterion R).eval 0 =
      MvPolynomial.eval (fun _ : Fin 4 => (0 : ℂ)) (nestedTrailing [0,1,2] R) := by
  let h : Aux →+* Polynomial ℂ :=
    MvPolynomial.eval₂Hom Polynomial.C (fun i => if i=3 then Polynomial.X else 0)
  have hComp : (Polynomial.evalRingHom (0 : ℂ)).comp h =
      MvPolynomial.eval (fun _ : Fin 4 => (0 : ℂ)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [h]
    · intro i
      by_cases hi : i=3 <;> simp [h,hi]
  exact congrArg (fun f : Aux →+* ℂ => f (nestedTrailing [0,1,2] R)) hComp

end APSCounting893.Main
end Component_16

section Component_17
set_option autoImplicit false
namespace APSCounting893.Main

lemma parameter_zero_slice_eval_field {K : Type} [Field K] [Algebra ℚ K] {s k : ℕ}
    (Q : MvPolynomial (Fin (s+(k+1))) ℚ) (theta : Fin s → K) :
    MvPolynomial.eval₂ (algebraMap ℚ K) theta
      (MvPolynomial.eval₂Hom MvPolynomial.C
        (Fin.addCases MvPolynomial.X (fun _ : Fin (k+1) => 0)) Q) =
      MvPolynomial.eval (fun _ : Fin (k+1) => (0 : K))
        (specializeParameters theta Q) := by
  let freeze : MvPolynomial (Fin (s+(k+1))) ℚ →+* MvPolynomial (Fin s) ℚ :=
    MvPolynomial.eval₂Hom MvPolynomial.C
      (Fin.addCases MvPolynomial.X (fun _ : Fin (k+1) => 0))
  have hComp :
      (MvPolynomial.eval₂Hom (algebraMap ℚ K) theta).comp freeze =
        (MvPolynomial.eval (fun _ : Fin (k+1) => (0 : K))).comp
          (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap ℚ K))
            (Fin.addCases (fun i => MvPolynomial.C (theta i)) MvPolynomial.X)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [freeze]
    · intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [freeze]
  exact congrArg (fun f : MvPolynomial (Fin (s+(k+1))) ℚ →+* K => f Q) hComp

end APSCounting893.Main
end Component_17

section Component_18
set_option autoImplicit false
set_option maxHeartbeats 800000
open MvPolynomial
namespace APSCounting893.Main



lemma perturbedEquation_eq_auxiliary (F : RawMap) (c alpha : Fin F.n → ℂ)
    (degrees : Fin (F.n+(F.n+1)) → ℕ) (i : Fin (F.n+(F.n+1))) :
    perturbedEquation F c alpha degrees i=auxiliaryPerturbedEquation F.F c alpha degrees i := by
  simp only [perturbedEquation,homogenizedEquation,auxiliaryPerturbedEquation,
    equationWithAux_eq_auxiliaryEquation]

lemma resultantFor_eq_auxiliary (F : RawMap) (c alpha : Fin F.n → ℂ)
    (lambda : Fin (F.n+1) → ℂ) (degrees : Fin (F.n+(F.n+1)) → ℕ) :
    resultantFor F c alpha lambda degrees=auxiliaryResultant F.F c alpha lambda degrees := by
  unfold resultantFor auxiliaryResultant
  apply congrArg (homogeneousResultant _)
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.lastCases_last]
    rfl
  · simp only [Fin.lastCases_castSucc,perturbedEquation_eq_auxiliary]

lemma auxiliaryPerturbedEquation_map {K L : Type} [CommRing K] [CommRing L] {n : ℕ}
    (f : K →+* L) (F : Fin (n+1) → MvPolynomial (Fin n) K) (c alpha : Fin n → K)
    (degrees : Fin (n+(n+1)) → ℕ) (i : Fin (n+(n+1))) :
    MvPolynomial.map (MvPolynomial.map f) (auxiliaryPerturbedEquation F c alpha degrees i)=
      auxiliaryPerturbedEquation (fun j => MvPolynomial.map f (F j))
        (fun j => f (c j)) (fun j => f (alpha j)) degrees i := by
  simp only [auxiliaryPerturbedEquation,map_add,homogenizeAll_coefficient_map,auxiliaryEquation_map,
    map_mul,map_pow,MvPolynomial.map_C,MvPolynomial.map_X]

lemma homogeneousResultant_coefficient_map {K L : Type} [CommRing K] [CommRing L]
    (f : K →+* L) {n : ℕ} (d : Fin n → ℕ) (G : Fin n → MvPolynomial (Fin n) K) :
    f (homogeneousResultant d G)=homogeneousResultant d (fun i => MvPolynomial.map f (G i)) := by
  unfold homogeneousResultant
  rw [MvPolynomial.eval₂_comp_left]
  have hcast : f.comp (Int.castRingHom K)=Int.castRingHom L := by ext z;simp
  rw [hcast]
  apply MvPolynomial.eval₂Hom_congr rfl _ rfl
  funext v
  rw [MvPolynomial.coeff_map]
  rfl

lemma auxiliaryResultant_map {K L : Type} [CommRing K] [CommRing L] {n : ℕ}
    (f : K →+* L) (F : Fin (n+1) → MvPolynomial (Fin n) K) (c alpha : Fin n → K)
    (lambda : Fin (n+1) → K) (degrees : Fin (n+(n+1)) → ℕ) :
    MvPolynomial.map f (auxiliaryResultant F c alpha lambda degrees)=
      auxiliaryResultant (fun j => MvPolynomial.map f (F j))
        (fun j => f (c j)) (fun j => f (alpha j)) (fun j => f (lambda j)) degrees := by
  unfold auxiliaryResultant
  rw [homogeneousResultant_coefficient_map]
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.lastCases_last,auxiliaryHForm_map]
  · simp only [Fin.lastCases_castSucc,auxiliaryPerturbedEquation_map]

end APSCounting893.Main
end Component_18

section Component_19

set_option autoImplicit false
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma symbolic_resultant_criterion_proof (I : ReducedCircuit) :
    hasAPS I.rawMap.F ↔
      MvPolynomial.eval₂Hom MvPolynomial.C
        (Fin.addCases MvPolynomial.X (fun _ : Fin 4 => 0))
        (nestedTrailing (List.ofFn
          (fun i : Fin 3 => i.castSucc.natAdd (I.n+I.n+(I.n+1))))
          (symbolicSampledResultant I)) = 0 := by
  classical
  let s := I.n+I.n+(I.n+1)
  let R := symbolicSampledResultant I
  let Q := nestedTrailing (List.ofFn (fun i : Fin 3 => i.castSucc.natAdd s)) R
  let p : MvPolynomial (Fin s) ℚ := MvPolynomial.eval₂Hom MvPolynomial.C
    (Fin.addCases MvPolynomial.X (fun _ : Fin 4 => 0)) Q
  have hR : R≠0 := (symbolic_sampled_resultant_properties I).1
  obtain ⟨D,lambda,hSeparate,hIndependent⟩ := generic_resultant_parameters I.geometry
  let theta : Fin s → ℂ := Fin.addCases (Fin.addCases D.c D.alpha) lambda
  have hTheta : AlgebraicIndependent ℚ theta :=
    sample_parameter_independence D.c D.alpha lambda hIndependent
  have hSpecial : specializeParameters (k:=3) theta R =
      resultantFor I.rawMap D.c D.alpha lambda I.homogenizingDegrees := by
    rw [(symbolic_sampled_resultant_properties I).2 ℂ theta]
    simp only [theta,Fin.addCases_left,Fin.addCases_right]
    exact (resultantFor_eq_auxiliary I.rawMap D.c D.alpha lambda I.homogenizingDegrees).symm
  obtain ⟨A,hA,hStable⟩ := nested_trailing_specialization s 3 R.totalDegree R hR le_rfl
  have hAvoid (i : Fin 3) : MvPolynomial.eval₂ (algebraMap ℚ ℂ) theta (A i) ≠ 0 := by
    intro hz
    exact (hA i).1 (hTheta.eq_zero_of_aeval_eq_zero (A i) hz)
  have hStableTheta := hStable ℂ theta hAvoid
  have hEval :
      MvPolynomial.eval₂ (algebraMap ℚ ℂ) theta p =
        (resultantCriterion (resultantFor I.rawMap D.c D.alpha lambda
          I.homogenizingDegrees)).eval 0 := by
    rw [resultant_criterion_eval_zero]
    have hSlice := parameter_zero_slice_eval_field (k:=3) Q theta
    dsimp only [Q] at hSlice
    rw [hStableTheta,hSpecial] at hSlice
    exact hSlice
  obtain ⟨S,c,M,hS,hc,hM,hFactor,hCriterion⟩ :=
    resultant_criterion_for_aps I.geometry D lambda hSeparate I.homogenizingDegrees
      (I.homogenizingDegrees_valid D.c D.alpha)
  have hCriterionRaw : hasAPS I.rawMap.F ↔
      (resultantCriterion (resultantFor I.rawMap D.c D.alpha lambda
        I.homogenizingDegrees)).eval 0 = 0 := by
    simpa only [ReducedCircuit.geometry] using hCriterion
  change hasAPS I.rawMap.F ↔ p=0
  constructor
  · intro hAPS
    apply hTheta.eq_zero_of_aeval_eq_zero p
    rw [MvPolynomial.aeval_def,hEval]
    exact hCriterionRaw.mp hAPS
  · intro hp
    apply hCriterionRaw.mpr
    rw [←hEval,hp,MvPolynomial.eval₂_zero]

end APSCounting893.Main
end Component_19

open APSCounting893.Main
theorem solution (I : ReducedCircuit) :
    hasAPS I.rawMap.F ↔
      MvPolynomial.eval₂Hom MvPolynomial.C
        (Fin.addCases MvPolynomial.X (fun _ : Fin 4 => 0))
        (nestedTrailing (List.ofFn
          (fun i : Fin 3 => i.castSucc.natAdd (I.n+I.n+(I.n+1))))
          (symbolicSampledResultant I)) = 0 := by
  exact symbolic_resultant_criterion_proof I

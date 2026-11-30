-- Prove2me | solution 1 for APSCounting893.Main.finite_field_prime_circuit_reduction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T18:15:26.947931+00:00
-- url     : https://prove2.me/submissions/6fb603e4-9275-48f0-8102-cfe77882d81f

import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
import Definitions.hex_77.hex_04.Def_APSCounting893_Main_CoefficientLiftCircuitBuilder
import Definitions.hex_5e.hex_6a.Def_APSCounting893_Main_ConstantParameterCircuitBuilder
import Definitions.hex_b0.hex_68.Def_APSCounting893_Main_FiniteFieldReductionCircuit
import Definitions.hex_f6.hex_ad.Def_APSCounting893_Main_RationalAffineSparse
import Definitions.hex_9d.hex_93.Def_APSCounting893_Main_SampledResultant
import Definitions.hex_c5.hex_8f.Def_APSCounting893_Main_WeightedParameterSystem
import Mathlib
import Theorems.hex_5a.hex_03.Thm_APSCounting893_Main_compose_circuit_correctness
import Theorems.hex_9c.hex_5f.Thm_APSCounting893_Main_division_free_circuit_validity_characterization
import Theorems.hex_d3.hex_63.Thm_APSCounting893_Main_finite_field_weighted_coefficient_lift_aps
import Theorems.hex_02.hex_26.Thm_APSCounting893_Main_origin_relations_descent
import Theorems.hex_47.hex_a5.Thm_APSCounting893_Main_sparse_circuit_correctness
import Theorems.hex_4f.hex_60.Thm_APSCounting893_Main_weighted_parameter_circuit_correctness_over
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main
lemma coefficient_presentation_degree_pos (P : CoefficientPresentation) : 0<P.degree := by
  cases P with
  | rational => exact Nat.zero_lt_one
  | number f hf => exact Irreducible.natDegree_pos hf
  | finite p hp f hf =>
    letI : Fact p.Prime := ⟨hp⟩
    exact Irreducible.natDegree_pos hf
lemma valid_scalar_one (P : CoefficientPresentation) : P.ValidScalar [1] := by
  refine ⟨by have h := coefficient_presentation_degree_pos P; simp only [List.length_singleton]; omega,?_⟩
  cases P with
  | rational => trivial
  | number f hf => trivial
  | finite p hp f hf =>
    intro q hq
    have hq1 : q=1 := List.mem_singleton.mp hq
    subst q
    simp only [Rat.den_one,Rat.num_one]
    exact ⟨trivial,by norm_num,by exact_mod_cast hp.one_lt⟩
lemma scalar_one (P : CoefficientPresentation) : P.scalar [1]=1 := by
  simp [CoefficientPresentation.scalar]
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma finite_presentation_base_hom (p : ℕ) (hp : p.Prime)
    (g : Polynomial (ZMod p)) (hg : Irreducible g) :
    ∃ σ : ZMod p →+* (CoefficientPresentation.finite p hp g hg).Field,
      Function.Injective σ ∧
      ∀ a : ZMod p,σ a=(a.val : (CoefficientPresentation.finite p hp g hg).Field) := by
  letI : Fact p.Prime := ⟨hp⟩
  let Q := CoefficientPresentation.finite p hp g hg
  let σ : ZMod p →+* Q.Field := AdjoinRoot.of g
  refine ⟨σ,σ.injective,?_⟩
  intro a
  exact (congrArg σ (ZMod.natCast_zmod_val a)).symm.trans (map_natCast σ a.val)
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma scalar_singleton_nat (P : CoefficientPresentation) (a : ℕ) :
    P.scalar [(a : ℚ)]=(a : P.Field) := by
  simp [CoefficientPresentation.scalar]
lemma finite_polynomial_coordinate_data (p : ℕ) (hp : p.Prime)
    (f g : Polynomial (ZMod p)) (hg : Irreducible g) :
    let Q := CoefficientPresentation.finite p hp g hg
    ∃ σ : ZMod p →+* Q.Field,Function.Injective σ ∧
      (f.map σ).natDegree=f.natDegree ∧
      (finitePolynomialCoordinateList f).length=(f.map σ).natDegree+1 ∧
      (∀ k : Fin (finitePolynomialCoordinateList f).length,
        Q.scalar [(finitePolynomialCoordinateList f)[k]]=(f.map σ).coeff k.val) ∧
      ∀ q∈finitePolynomialCoordinateList f,Q.ValidScalar [q] := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  dsimp only
  let Q := CoefficientPresentation.finite p hp g hg
  obtain ⟨σ,hInjective,hValues⟩ := finite_presentation_base_hom p hp g hg
  have hDegree : (f.map σ).natDegree=f.natDegree :=
    Polynomial.natDegree_map_eq_of_injective hInjective f
  refine ⟨σ,hInjective,hDegree,?_,?_,?_⟩
  · rw [finite_polynomial_coordinate_list_length,hDegree]
  · intro k
    have hCoordinate : (finitePolynomialCoordinateList f)[k]=((f.coeff k.val).val : ℚ) := by
      change ((List.range (f.natDegree+1)).map (fun i => ((f.coeff i).val : ℚ)))[k.val]'_=_
      rw [List.getElem_map,List.getElem_range]
    rw [hCoordinate,scalar_singleton_nat,Polynomial.coeff_map,hValues]
  · intro q hq
    change q∈(List.range (f.natDegree+1)).map (fun i => ((f.coeff i).val : ℚ)) at hq
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
    refine ⟨?_,?_⟩
    · have hd := coefficient_presentation_degree_pos Q
      change 1≤Q.degree
      omega
    · intro r hr
      have he : r=((f.coeff i).val : ℚ) := List.mem_singleton.mp hr
      subst r
      have hv := (f.coeff i).val_lt
      simp only [Rat.den_natCast,Rat.num_natCast]
      exact ⟨trivial,by positivity,by exact_mod_cast hv⟩
end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma rational_scalar_eq_head (cs : List ℚ) : CoefficientPresentation.rational.scalar cs=cs.headD 0 := by
  cases cs with
  | nil => rfl
  | cons q qs =>
    unfold CoefficientPresentation.scalar CoefficientPresentation.generator
    rw [Finset.sum_eq_single 0]
    · change (q.num : ℚ)/(q.den : ℚ)*1=q
      rw [mul_one,Rat.num_div_den]
    · intro i hi hi0
      simp only [zero_pow hi0,mul_zero]
    · intro h
      exact (h (Finset.mem_range.mpr (by simp))).elim

end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma foldl_add_mapped_sum {α R : Type} [AddMonoid R] (f : α → R) (l : List α) (x : R) :
    l.foldl (fun s a => s+f a) x=x+(l.map f).sum := by
  induction l generalizing x with
  | nil => simp
  | cons a l ih => simp only [List.foldl_cons,ih,List.map_cons,List.sum_cons,add_assoc]
lemma variable_basis_product {n : ℕ} (j : Fin n) :
    (∏ i : Fin n,(MvPolynomial.X i : MvPolynomial (Fin n) ℚ)^(if i=j then 1 else 0))=
      MvPolynomial.X j := by
  classical
  rw [Finset.prod_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · simp
lemma rational_affine_sparse_valid {n m : ℕ} (a : Fin m × Fin n → ℚ) (b : Fin m → ℚ) :
    validSparse .rational (rationalAffineSparse a b) := by
  intro terms hTerms term hTerm
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hTerms
  rcases List.mem_cons.mp hTerm with rfl|hTerm
  · simp [CoefficientPresentation.ValidScalar,CoefficientPresentation.degree]
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hTerm
    simp [CoefficientPresentation.ValidScalar,CoefficientPresentation.degree]
lemma rational_affine_sparse_polynomials {n m : ℕ} (a : Fin m × Fin n → ℚ) (b : Fin m → ℚ)
    (j : Fin m) :
    sparsePolynomials .rational (rationalAffineSparse a b)
      (Fin.cast (rational_affine_sparse_length a b).symm j)=
      MvPolynomial.C (b j)+∑ i : Fin n,MvPolynomial.C (a (j,i))*MvPolynomial.X i := by
  have hGet : (rationalAffineSparse a b)[Fin.cast (rational_affine_sparse_length a b).symm j]=
      ({coefficient := [b j],exponent := fun _ => 0} : SparseTerm n)::
        List.ofFn (fun i : Fin n =>
          ({coefficient := [a (j,i)],exponent := fun k => if k=i then 1 else 0} : SparseTerm n)) := by
    simp only [rationalAffineSparse,Fin.getElem_fin,List.getElem_ofFn]
    rfl
  unfold sparsePolynomials
  rw [hGet,foldl_add_mapped_sum]
  simp only [List.map_cons,List.sum_cons,List.map_ofFn,List.sum_ofFn,rational_scalar_eq_head,
    List.headD_cons,pow_zero,Finset.prod_const_one,mul_one,zero_add,Function.comp_def]
  change MvPolynomial.C (b j)+
    ∑ i : Fin n,MvPolynomial.C (a (j,i))*
      (∏ k : Fin n,(MvPolynomial.X k : MvPolynomial (Fin n) ℚ)^(if k=i then 1 else 0))=_
  simp only [variable_basis_product]
  rfl
end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma variable_basis_power_product {n : ℕ} (j : Fin n) (k : ℕ) :
    (∏ i : Fin n,(MvPolynomial.X i : MvPolynomial (Fin n) ℚ)^(if i=j then k else 0))=
      MvPolynomial.X j^k := by
  classical
  rw [Finset.prod_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · simp
lemma power_basis_sparse_valid {n : ℕ} (cs : List ℚ) (j : Fin n) :
    ∀ t∈powerBasisSparse cs j,CoefficientPresentation.rational.ValidScalar t.coefficient := by
  intro t ht
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp ht
  simp [CoefficientPresentation.ValidScalar,CoefficientPresentation.degree]
lemma power_basis_sparse_polynomial {n : ℕ} (cs : List ℚ) (j : Fin n) :
    @Eq (MvPolynomial (Fin n) ℚ)
      ((powerBasisSparse cs j).foldl (fun f term =>
      f+MvPolynomial.C (R:=ℚ) (CoefficientPresentation.rational.scalar term.coefficient)*
        ∏ i : Fin n,MvPolynomial.X i^term.exponent i) 0)
      (
      ∑ k : Fin cs.length,MvPolynomial.C (cs[k])*MvPolynomial.X j^k.val) := by
  classical
  rw [foldl_add_mapped_sum]
  simp only [zero_add,powerBasisSparse,List.map_ofFn,List.sum_ofFn,
    rational_scalar_eq_head,List.headD_cons]
  apply Finset.sum_congr rfl
  intro k _
  exact congrArg (fun q => MvPolynomial.C (cs[k])*q) (variable_basis_power_product j k.val)
lemma coefficient_parameter_sparse_valid (n : ℕ) (labels : List (List ℚ)) :
    validSparse .rational (coefficientParameterSparse n labels) := by
  intro terms hTerms
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hTerms
  change ∀ t : SparseTerm (n+1),t∈(Fin.addCases
      (fun i : Fin n => [{coefficient := [1],exponent := fun k => if k=i.castSucc then 1 else 0}])
      (fun k : Fin (labels.length+1) => powerBasisSparse ((labels[k.val]?).getD []) (Fin.last n)) i : List (SparseTerm (n+1))) →
      CoefficientPresentation.rational.ValidScalar t.coefficient
  refine Fin.addCases (fun i => ?_) (fun k => ?_) i
  · intro t ht
    simp only [Fin.addCases_left,List.mem_singleton] at ht
    subst t
    simp [CoefficientPresentation.ValidScalar,CoefficientPresentation.degree]
  · intro t ht
    simp only [Fin.addCases_right] at ht
    exact power_basis_sparse_valid _ _ t ht
lemma coefficient_parameter_sparse_polynomial (n : ℕ) (labels : List (List ℚ))
    (i : Fin (n+(labels.length+1))) :
    @Eq (MvPolynomial (Fin (n+1)) ℚ)
      (sparsePolynomials .rational (coefficientParameterSparse n labels)
      (Fin.cast (coefficient_parameter_sparse_length n labels).symm i))
      (
      Fin.addCases (fun k : Fin n => MvPolynomial.X k.castSucc)
        (fun k : Fin (labels.length+1) =>
          let cs := ((labels[k.val]?).getD [])
          ∑ r : Fin cs.length,MvPolynomial.C (cs[r])*MvPolynomial.X (Fin.last n)^r.val) i) := by
  classical
  have hGet : (coefficientParameterSparse n labels)[Fin.cast (coefficient_parameter_sparse_length n labels).symm i]=
      Fin.addCases
        (fun i : Fin n => [{coefficient := [1],exponent := fun k => if k=i.castSucc then 1 else 0}])
        (fun k : Fin (labels.length+1) => powerBasisSparse ((labels[k.val]?).getD []) (Fin.last n)) i := by
    simp only [coefficientParameterSparse,Fin.getElem_fin,Fin.val_cast,List.getElem_ofFn]
  unfold sparsePolynomials
  rw [hGet]
  refine Fin.addCases (fun i => ?_) (fun k => ?_) i
  · simp only [Fin.addCases_left,List.foldl_cons,List.foldl_nil,zero_add]
    change (MvPolynomial.C (CoefficientPresentation.rational.scalar [1]) : MvPolynomial (Fin (n+1)) ℚ)*
      (∏ k : Fin (n+1),(MvPolynomial.X k : MvPolynomial (Fin (n+1)) ℚ)^
        (if k=i.castSucc then 1 else 0))=(MvPolynomial.X i.castSucc : MvPolynomial (Fin (n+1)) ℚ)
    rw [rational_scalar_eq_head,List.headD_cons,MvPolynomial.C_1,one_mul,variable_basis_product]
  · simp only [Fin.addCases_right]
    convert power_basis_sparse_polynomial ((labels[k.val]?).getD []) (Fin.last n) using 1 <;> rfl
end APSCounting893.Main
end Component_5

section Component_6
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma parameterize_constant_no_division {n : ℕ} (labels : List (List ℚ)) (g : ArithmeticGate n) :
    (match g.parameterizeConstant labels with | .div _ _ => False | _ => True) ↔
      (match g with | .div _ _ => False | _ => True) := by
  cases g <;> rfl
lemma parameterize_constant_scalar_valid {n : ℕ} (Q : CoefficientPresentation)
    (labels : List (List ℚ)) (g : ArithmeticGate n) :
    (match g.parameterizeConstant labels with | .constant cs => Q.ValidScalar cs | _ => True) := by
  cases g <;> trivial
lemma parameterize_constant_references {n : ℕ} (labels : List (List ℚ))
    (k : ℕ) (g : ArithmeticGate n) :
    (match g.parameterizeConstant labels with
      | .add a b | .sub a b | .mul a b | .div a b => a < k ∧ b < k | _ => True) ↔
    (match g with
      | .add a b | .sub a b | .mul a b | .div a b => a < k ∧ b < k | _ => True) := by
  cases g <;> rfl
lemma constant_parameter_circuit_validity (P Q : CoefficientPresentation) {n : ℕ}
    (C : ArithmeticCircuit n) (hValid : ValidCircuit P C)
    (hNoDiv : ∀ g∈C.gates,match g with | .div _ _ => False | _ => True) :
    ValidCircuit Q (constantParameterCircuit C) ∧
      (∀ g∈(constantParameterCircuit C).gates,match g with | .div _ _ => False | _ => True) := by
  have hTargetNoDiv : ∀ g∈(constantParameterCircuit C).gates,
      match g with | .div _ _ => False | _ => True := by
    intro g hg
    change g∈C.gates.map (ArithmeticGate.parameterizeConstant C.constantLabels) at hg
    obtain ⟨g0,hg0,rfl⟩ := List.mem_map.mp hg
    have h := hNoDiv g0 hg0
    cases g0 <;> first | trivial | exact h
  refine ⟨?_,hTargetNoDiv⟩
  obtain ⟨hScalars,hReferences,hOutputs⟩ :=
    (division_free_circuit_validity_characterization P C hNoDiv).mp hValid
  apply (division_free_circuit_validity_characterization Q (constantParameterCircuit C) (by
    intro g hg
    have h := hTargetNoDiv g hg
    cases g <;> first | trivial | exact h)).mpr
  refine ⟨?_,?_,?_⟩
  · intro g hg
    change g∈C.gates.map (ArithmeticGate.parameterizeConstant C.constantLabels) at hg
    obtain ⟨g0,hg0,rfl⟩ := List.mem_map.mp hg
    cases g0 <;> trivial
  · intro i
    have hi : i.val < C.gates.length := by simpa using i.isLt
    let j : Fin C.gates.length := ⟨i.val,hi⟩
    have hGate : (constantParameterCircuit C).gates[i]=
        (C.gates[j]).parameterizeConstant C.constantLabels := by
      change (C.gates.map (ArithmeticGate.parameterizeConstant C.constantLabels))[i.val]'(by simpa only [List.length_map] using hi)=
        (C.gates[i.val]'hi).parameterizeConstant C.constantLabels
      rw [List.getElem_map]
    rw [hGate]
    have hRef := hReferences j
    cases hOriginal : C.gates[j] <;>
      simp only [hOriginal,ArithmeticGate.parameterizeConstant] at hRef ⊢ <;>
      first | trivial | exact hRef
  · intro o ho
    simpa using hOutputs o ho
end APSCounting893.Main
end Component_6

section Component_7
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma coefficient_lift_circuit_polynomial_data_over (P Q : CoefficientPresentation) {n : ℕ}
    (C : ArithmeticCircuit n) (hValid : ValidCircuit P C)
    (hNoDiv : ∀ g∈C.gates,match g with | .div _ _ => False | _ => True)
    (hSparse : validSparse Q (coefficientParameterSparse n C.constantLabels)) :
    ValidCircuit Q (coefficientLiftCircuit C) ∧
      (∀ g∈(coefficientLiftCircuit C).gates,match g with | .div _ _ => False | _ => True) ∧
      ∃ hOutCount : (coefficientLiftCircuit C).outputs.length=C.outputs.length,
        ∀ j : Fin C.outputs.length,
          circuitPolynomials Q (coefficientLiftCircuit C) (Fin.cast hOutCount.symm j)=
            MvPolynomial.eval₂Hom MvPolynomial.C
              (fun i => sparsePolynomials Q (coefficientParameterSparse n C.constantLabels)
                (Fin.cast (coefficient_parameter_sparse_length n C.constantLabels).symm i))
              (circuitPolynomials Q (constantParameterCircuit C) j) := by
  let S := coefficientParameterSparse n C.constantLabels
  let B := sparseToArithmeticCircuit S
  obtain ⟨hC,hCNoDiv⟩ := constant_parameter_circuit_validity P Q C hValid hNoDiv
  obtain ⟨hB,hBNoDiv,hBAPS,hBCount,hBPolys⟩ :=
    sparse_circuit_correctness Q S hSparse
  have hCount : B.outputs.length=n+(C.constantLabels.length+1) :=
    hBCount.trans (coefficient_parameter_sparse_length n C.constantLabels)
  obtain ⟨hD,hDNoDiv,hDCount,hDPolys⟩ :=
    compose_circuit_correctness Q (constantParameterCircuit C) B
      hC hB (by
        intro g hg
        have h := hCNoDiv g hg
        cases g <;> first | trivial | exact h) (by
        intro g hg
        have h := hBNoDiv g hg
        cases g <;> first | trivial | exact h) hCount
  have hU : (fun i => circuitPolynomials Q B (Fin.cast hCount.symm i))=
      fun i => sparsePolynomials Q S
        (Fin.cast (coefficient_parameter_sparse_length n C.constantLabels).symm i) := by
    funext i
    have h := hBPolys (Fin.cast (coefficient_parameter_sparse_length n C.constantLabels).symm i)
    convert h using 1 <;> congr 1
  refine ⟨hD,?_,hDCount,?_⟩
  · intro g hg
    have h := hDNoDiv g hg
    cases g <;> first | trivial | exact h
  · intro j
    have h := hDPolys j
    rw [hU] at h
    exact h
end APSCounting893.Main
end Component_7

section Component_8
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma coefficient_parameter_sparse_valid_over (Q : CoefficientPresentation)
    (n : ℕ) (labels : List (List ℚ))
    (hScalars : ∀ cs∈labels,∀ q∈cs,Q.ValidScalar [q]) :
    validSparse Q (coefficientParameterSparse n labels) := by
  classical
  intro terms hTerms
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hTerms
  change ∀ t : SparseTerm (n+1),t∈(Fin.addCases
      (fun i : Fin n => [{coefficient := [1],exponent := fun k => if k=i.castSucc then 1 else 0}])
      (fun k : Fin (labels.length+1) => powerBasisSparse ((labels[k.val]?).getD []) (Fin.last n))
        i : List (SparseTerm (n+1))) → Q.ValidScalar t.coefficient
  refine Fin.addCases (fun i => ?_) (fun k => ?_) i
  · intro t ht
    simp only [Fin.addCases_left,List.mem_singleton] at ht
    subst t
    exact valid_scalar_one Q
  · intro t ht
    simp only [Fin.addCases_right] at ht
    obtain ⟨l,rfl⟩ := List.mem_ofFn.mp ht
    have hSelected : ∀ q∈((labels[k.val]?).getD []),Q.ValidScalar [q] := by
      cases hLookup : labels[k.val]? with
      | none => simp only [Option.getD_none,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
      | some cs =>
        simp only [Option.getD_some]
        exact hScalars cs (List.mem_of_getElem? hLookup)
    exact hSelected _ (List.getElem_mem _)
lemma constant_label_valid (P : CoefficientPresentation) {n : ℕ}
    (C : ArithmeticCircuit n) (hValid : ValidCircuit P C)
    (cs : List ℚ) (hcs : cs∈C.constantLabels) : P.ValidScalar cs := by
  change cs∈C.gates.filterMap _ at hcs
  obtain ⟨g,hg,h⟩ := List.mem_filterMap.mp hcs
  cases g <;> simp only [Option.some.injEq,reduceCtorEq] at h
  rename_i ds
  subst ds
  exact hValid.1 (.constant cs) hg
lemma finite_valid_scalar_singleton_transfer
    (p : ℕ) (hp : p.Prime) (f g : Polynomial (ZMod p)) (hf : Irreducible f) (hg : Irreducible g)
    (cs : List ℚ) (hcs : (CoefficientPresentation.finite p hp f hf).ValidScalar cs)
    (q : ℚ) (hq : q∈cs) :
    (CoefficientPresentation.finite p hp g hg).ValidScalar [q] := by
  refine ⟨?_,?_⟩
  · have h := coefficient_presentation_degree_pos (CoefficientPresentation.finite p hp g hg)
    simp only [List.length_singleton]
    omega
  · intro r hr
    have he : r=q := List.mem_singleton.mp hr
    subst r
    exact hcs.2 q hq
lemma finite_coefficient_parameter_sparse_valid
    (p : ℕ) (hp : p.Prime) (f g : Polynomial (ZMod p)) (hf : Irreducible f) (hg : Irreducible g)
    {n : ℕ} (C : ArithmeticCircuit n) (hValid : ValidCircuit (.finite p hp f hf) C) :
    validSparse (.finite p hp g hg) (coefficientParameterSparse n C.constantLabels) := by
  apply coefficient_parameter_sparse_valid_over
  intro cs hcs q hq
  exact finite_valid_scalar_singleton_transfer p hp f g hf hg cs
    (constant_label_valid (.finite p hp f hf) C hValid cs hcs) q hq
end APSCounting893.Main
end Component_8

section Component_9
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
end Component_9

section Component_10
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
end Component_10

section Component_11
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
end Component_11

section Component_12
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
end Component_12

section Component_13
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
end Component_13

section Component_14
set_option autoImplicit false
open MvPolynomial
namespace APSCounting893.Main
lemma coefficientMap_totalDegree_le {K L σ : Type} [CommSemiring K] [CommSemiring L]
    (f : K →+* L) (p : MvPolynomial σ K) :
    (MvPolynomial.map f p).totalDegree ≤ p.totalDegree := by
  classical
  exact Finset.sup_mono (MvPolynomial.support_map_subset f p)
end APSCounting893.Main
end Component_14

section Component_15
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
end Component_15

section Component_16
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
end Component_16

section Component_17
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma division_free_exponential_degree (P : CoefficientPresentation) {n : ℕ}
    (C : ArithmeticCircuit n) (hValid : ValidCircuit P C)
    (hNoDiv : ∀ gate∈C.gates,match gate with | .div _ _ => False | _ => True) :
    ∀ k,(circuitPolynomials P C k).totalDegree≤2^C.gates.length := by
  intro k
  exact (divisionFree_circuitPolynomials_totalDegree_le P C hValid (by
    intro gate hgate
    have h := hNoDiv gate hgate
    cases gate <;> first | trivial | exact h) k).trans
      (outputFormalDegree_le_exponential C k)
end APSCounting893.Main
end Component_17

section Component_18
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma polynomialAPS_output_cast_general (P : CoefficientPresentation) {n q m : ℕ}
    (F : Fin q → MvPolynomial (Fin n) P.Field) (h : q=m) :
    PolynomialAPS P (fun i : Fin m => F (Fin.cast h.symm i)) ↔ PolynomialAPS P F := by
  subst m
  rfl
lemma weighted_parameter_circuit_APS_over (P : CoefficientPresentation) {r : ℕ}
    (C : ArithmeticCircuit r) (hValid : ValidCircuit P C)
    (hNoDiv : ∀ gate∈C.gates,match gate with | .div _ _ => False | _ => True)
    (f : Polynomial P.Field) (cs : List ℚ)
    (hLength : cs.length=f.natDegree+1)
    (hCoord : ∀ k : Fin cs.length,P.scalar [cs[k]]=f.coeff k.val)
    (hScalars : ∀ q∈cs,P.ValidScalar [q]) (j : Fin r) (D : ℕ) :
    let W := weightedParameterCircuit C cs j (f.natDegree*D)
    ValidCircuit P W ∧
      (∀ gate∈W.gates,match gate with | .div _ _ => False | _ => True) ∧
      (PolynomialAPS P (circuitPolynomials P W) ↔ PolynomialAPS P
        (weightedParameterSystem (fun k => circuitPolynomials P C k) f j D)) := by
  dsimp only
  obtain ⟨hW,hWNoDiv,hCount,hPolys⟩ :=
    weighted_parameter_circuit_correctness_over P C hValid hNoDiv f cs hLength hCoord hScalars j D
  have hReindex := polynomialAPS_output_cast_general P
    (circuitPolynomials P (weightedParameterCircuit C cs j (f.natDegree*D))) hCount
  have hFamily : (fun k => circuitPolynomials P
      (weightedParameterCircuit C cs j (f.natDegree*D)) (Fin.cast hCount.symm k))=
      weightedParameterSystem (fun k => circuitPolynomials P C k) f j D := by
    funext k
    exact hPolys k
  have hPred := congrArg (PolynomialAPS P) hFamily
  refine ⟨hW,?_,hReindex.symm.trans hPred.to_iff⟩
  intro gate hgate
  have h := hWNoDiv gate hgate
  cases gate <;> first | trivial | exact h
end APSCounting893.Main
end Component_18

section Component_19
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma map_polynomial_parameter {K E : Type} [Field K] [Field E]
    (ρ : K →+* E) {n : ℕ} (g : Polynomial K) (j : Fin n) :
    MvPolynomial.map ρ (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X j) g)=
      Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X j) (g.map ρ) := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval₂_add,Polynomial.map_add,map_add,hp,hq]
  | monomial k a =>
    simp [Polynomial.eval₂_monomial,Polynomial.map_monomial]
lemma weighted_parameter_base_change {K E : Type} [Field K] [Field E]
    (ρ : K →+* E) {n m : ℕ} (F : PolynomialMap K n m)
    (g : Polynomial K) (j : Fin n) (D : ℕ) :
    (fun k => MvPolynomial.map ρ (weightedParameterSystem F g j D k))=
      weightedParameterSystem (fun k => MvPolynomial.map ρ (F k)) (g.map ρ) j D := by
  funext k
  have hDegree : (g.map ρ).natDegree=g.natDegree :=
    Polynomial.natDegree_map_eq_of_injective ρ.injective g
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · simp only [weightedParameterSystem,Fin.addCases_left]
  · refine Fin.addCases (fun k => ?_) (fun i => ?_) k
    · simp only [weightedParameterSystem,Fin.addCases_right,Fin.addCases_left,
        map_polynomial_parameter]
    · simp only [weightedParameterSystem,Fin.addCases_right,map_mul,map_pow,
        MvPolynomial.map_X,map_polynomial_parameter,hDegree]
end APSCounting893.Main
end Component_19

section Component_20
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma polynomial_aps_iff_over_embedding_proof
    (P : CoefficientPresentation) {E : Type} [Field E] [Infinite E]
    (φ : P.Field →+* E) {n m : ℕ} (F : Fin m → MvPolynomial (Fin n) P.Field) :
    PolynomialAPS P F ↔
      (0 : Affine E m) ∈ imageClosure (fun i => MvPolynomial.map φ (F i)) := by
  letI : Algebra P.Field E := φ.toAlgebra
  have hE := origin_relations_descent (E:=E) F
  have hAlg := origin_relations_descent (E:=AlgebraicClosure P.Field) F
  have hModel : PolynomialAPS P F ↔
      (0 : Affine (AlgebraicClosure P.Field) m) ∈ imageClosure
        (fun i => MvPolynomial.map (algebraMap P.Field (AlgebraicClosure P.Field)) (F i)) := by
    change (0 : Affine (AlgebraicClosure P.Field) m) ∈ RSCapacity.zClosure
      (Set.range (fun x i => MvPolynomial.eval₂ (algebraMap P.Field (AlgebraicClosure P.Field)) x (F i))) ↔
      (0 : Affine (AlgebraicClosure P.Field) m) ∈ imageClosure _
    have he : evaluate (fun i => MvPolynomial.map (algebraMap P.Field (AlgebraicClosure P.Field)) (F i))=
        (fun x i => MvPolynomial.eval₂ (algebraMap P.Field (AlgebraicClosure P.Field)) x (F i)) := by
      funext x i
      exact MvPolynomial.eval_map _ _ _
    rw [imageClosure,he]
  exact hModel.trans (hAlg.trans hE.symm)
end APSCounting893.Main
end Component_20

section Component_21
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma finite_lift_totalDegree_map_le {R S : Type} [CommSemiring R] [CommSemiring S]
    (ρ : R →+* S) {n : ℕ} (q : MvPolynomial (Fin n) R) :
    (MvPolynomial.map ρ q).totalDegree≤q.totalDegree := by
  classical
  rw [MvPolynomial.totalDegree]
  apply Finset.sup_le
  intro e he
  exact MvPolynomial.le_totalDegree (MvPolynomial.support_map_subset ρ q he)
lemma finite_weighted_lift_APS_over_target
    (p : ℕ) (hp : p.Prime) (f g : Polynomial (ZMod p)) (hf : Irreducible f) (hg : Irreducible g)
    (σ : ZMod p →+* (CoefficientPresentation.finite p hp g hg).Field)
    {n : ℕ} (C : ArithmeticCircuit n) (hValid : ValidCircuit (.finite p hp f hf) C)
    (hNoDiv : ∀ gate∈C.gates,match gate with | .div _ _ => False | _ => True)
    (D : ℕ)
    (hDegree : ∀ k,(circuitPolynomials (.finite p hp g hg) (coefficientLiftCircuit C) k).totalDegree≤D) :
    PolynomialAPS (.finite p hp g hg) (weightedParameterSystem
      (fun k => circuitPolynomials (.finite p hp g hg) (coefficientLiftCircuit C) k)
      (f.map σ) (Fin.last n) D) ↔
      PolynomialAPS (.finite p hp f hf) (circuitPolynomials (.finite p hp f hf) C) := by
  let Q := CoefficientPresentation.finite p hp g hg
  let L := coefficientLiftCircuit C
  let H := weightedParameterSystem (fun k => circuitPolynomials Q L k) (f.map σ) (Fin.last n) D
  let K := AlgebraicClosure Q.Field
  let γ : Q.Field →+* K := algebraMap Q.Field K
  have hDMap : ∀ k,(MvPolynomial.map γ (circuitPolynomials Q L k)).totalDegree≤D := by
    intro k
    exact (finite_lift_totalDegree_map_le γ _).trans (hDegree k)
  have hBase := polynomial_aps_iff_over_embedding_proof Q γ H
  have hMap := weighted_parameter_base_change γ
    (fun k => circuitPolynomials Q L k) (f.map σ) (Fin.last n) D
  rw [Polynomial.map_map] at hMap
  have hReduction := finite_field_weighted_coefficient_lift_aps p hp f g hf hg
    K (γ.comp σ) γ C hValid (by
      intro gate hgate
      have h := hNoDiv gate hgate
      cases gate <;> first | trivial | exact h) D hDMap
  apply hBase.trans
  rw [show (fun k => MvPolynomial.map γ (H k))=
    weightedParameterSystem (fun k => MvPolynomial.map γ (circuitPolynomials Q L k))
      (f.map (γ.comp σ)) (Fin.last n) D from hMap]
  exact hReduction
end APSCounting893.Main
end Component_21

section Component_22
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma polynomialAPS_output_cast_finite (P : CoefficientPresentation) {n q m : ℕ}
    (F : Fin q → MvPolynomial (Fin n) P.Field) (h : q=m) :
    PolynomialAPS P (fun i : Fin m => F (Fin.cast h.symm i)) ↔ PolynomialAPS P F := by
  subst m
  rfl
lemma polynomial_totalDegree_map_le_finite {R S : Type} [CommSemiring R] [CommSemiring S]
    (ρ : R →+* S) {n : ℕ} (q : MvPolynomial (Fin n) R) :
    (MvPolynomial.map ρ q).totalDegree≤q.totalDegree := by
  classical
  rw [MvPolynomial.totalDegree]
  apply Finset.sup_le
  intro e he
  exact MvPolynomial.le_totalDegree (MvPolynomial.support_map_subset ρ q he)
lemma finite_field_prime_circuit_reduction_proof
    (p : ℕ) (hp : p.Prime) (f : Polynomial (ZMod p)) (hf : Irreducible f)
    {n : ℕ} (C : ArithmeticCircuit n) (hValid : ValidCircuit (.finite p hp f hf) C)
    (hNoDiv : ∀ gate∈C.gates,match gate with | .div _ _ => False | _ => True) :
    let Q := primeCoefficientPresentation p hp
    let W := finiteFieldAPSReductionCircuit f C
    ValidCircuit Q W ∧
      (∀ gate∈W.gates,match gate with | .div _ _ => False | _ => True) ∧
      (PolynomialAPS Q (circuitPolynomials Q W) ↔
        PolynomialAPS (.finite p hp f hf) (circuitPolynomials (.finite p hp f hf) C)) := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  dsimp only
  let Q := primeCoefficientPresentation p hp
  let xPoly : Polynomial (ZMod p) := Polynomial.X
  have hxIrred : Irreducible xPoly := Polynomial.irreducible_X
  obtain ⟨σ,hInjective,hDegreeF,hLength,hCoord,hScalars⟩ :=
    finite_polynomial_coordinate_data p hp f xPoly hxIrred
  let L := coefficientLiftCircuit C
  let D := 2^L.gates.length
  let fQ : Polynomial Q.Field := f.map σ
  let cs := finitePolynomialCoordinateList f
  have hSparse : validSparse Q (coefficientParameterSparse n C.constantLabels) :=
    finite_coefficient_parameter_sparse_valid p hp f xPoly hf hxIrred C hValid
  obtain ⟨hL,hLNoDiv,hLC,hLP⟩ :=
    coefficient_lift_circuit_polynomial_data_over (.finite p hp f hf) Q C hValid hNoDiv hSparse
  have hDegree : ∀ k,(circuitPolynomials Q L k).totalDegree≤D :=
    division_free_exponential_degree Q L hL (by
      intro gate hgate
      have h := hLNoDiv gate hgate
      cases gate <;> first | trivial | exact h)
  obtain ⟨hW,hWNoDiv,hAPS⟩ :=
    weighted_parameter_circuit_APS_over Q L hL (by
      intro gate hgate
      have h := hLNoDiv gate hgate
      cases gate <;> first | trivial | exact h) fQ cs hLength hCoord hScalars (Fin.last n) D
  have hCircuit : weightedParameterCircuit L cs (Fin.last n) (fQ.natDegree*D)=
      finiteFieldAPSReductionCircuit f C := by
    change weightedParameterCircuit L cs (Fin.last n) ((f.map σ).natDegree*D)=_
    rw [hDegreeF]
    rfl
  have hReduction := finite_weighted_lift_APS_over_target p hp f xPoly hf hxIrred σ C hValid (by
    intro gate hgate
    have h := hNoDiv gate hgate
    cases gate <;> first | trivial | exact h) D hDegree
  have hPred : PolynomialAPS Q (circuitPolynomials Q (finiteFieldAPSReductionCircuit f C)) ↔
      PolynomialAPS (.finite p hp f hf) (circuitPolynomials (.finite p hp f hf) C) := by
    rw [←hCircuit]
    exact hAPS.trans hReduction
  refine ⟨?_,?_,hPred⟩
  · rw [←hCircuit]
    exact hW
  · intro gate hgate
    rw [←hCircuit] at hgate
    have h := hWNoDiv gate hgate
    cases gate <;> first | trivial | exact h
end APSCounting893.Main
end Component_22

open APSCounting893.Main
theorem solution
    (p : ℕ) (hp : p.Prime) (f : Polynomial (ZMod p)) (hf : Irreducible f)
    {n : ℕ} (C : ArithmeticCircuit n) (hValid : ValidCircuit (.finite p hp f hf) C)
    (hNoDiv : ∀ gate∈C.gates,match gate with | .div _ _ => False | _ => True) :
    let Q := primeCoefficientPresentation p hp
    let W := finiteFieldAPSReductionCircuit f C
    ValidCircuit Q W ∧
      (∀ gate∈W.gates,match gate with | .div _ _ => False | _ => True) ∧
      (PolynomialAPS Q (circuitPolynomials Q W) ↔
        PolynomialAPS (.finite p hp f hf) (circuitPolynomials (.finite p hp f hf) C)) := by
  exact APSCounting893.Main.finite_field_prime_circuit_reduction_proof p hp f hf C hValid hNoDiv

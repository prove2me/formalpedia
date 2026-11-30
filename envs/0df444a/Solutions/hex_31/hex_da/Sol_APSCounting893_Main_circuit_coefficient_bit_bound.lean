-- Prove2me | solution 1 for APSCounting893.Main.circuit_coefficient_bit_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:44:58.013616+00:00
-- url     : https://prove2.me/submissions/0297a645-f90e-412c-91c1-3c64d27603ba

import Definitions.hex_46.hex_1a.Def_APSCounting893_Main_IntegerCoefficientMass
import Definitions.hex_9d.hex_93.Def_APSCounting893_Main_SampledResultant
import Theorems.hex_ca.hex_4f.Thm_APSCounting893_Main_circuit_coefficient_mass_bound
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0

end Component_0

section Component_1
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
end Component_1

section Component_2
set_option autoImplicit false
namespace APSCounting893.Main

lemma list_flatMap_member_length_le {α β : Type} (f : α → List β) (xs : List α) (a : α) (ha : a∈xs) :
    (f a).length≤(xs.flatMap f).length := by
  induction xs with
  | nil=>simp at ha
  | cons b xs ih=>
    rcases List.mem_cons.mp ha with hab|ha
    · subst b;simp only [List.flatMap_cons,List.length_append];omega
    · exact (ih ha).trans (by simp only [List.flatMap_cons,List.length_append];omega)
lemma encodeRat_num_bits_le (q : ℚ) : q.num.natAbs.bits.length≤(encodeRat q).length := by
  simp only [encodeRat,encodeInt,encodeNat,List.length_cons,List.length_append,List.length_replicate,List.length_singleton]
  omega
lemma encodeRat_den_bits_le (q : ℚ) : q.den.bits.length≤(encodeRat q).length := by
  simp only [encodeRat,encodeInt,encodeNat,List.length_cons,List.length_append,List.length_replicate,List.length_singleton]
  omega
lemma arithmeticConstant_head_bits_le {n : ℕ} (cs : List ℚ) :
    (cs.headD 0).num.natAbs.bits.length≤(ArithmeticGate.constant (n:=n) cs).encode.length ∧
    (cs.headD 0).den.bits.length≤(ArithmeticGate.constant (n:=n) cs).encode.length := by
  cases cs with
  | nil => simp [ArithmeticGate.encode,encodeList,encodeNat,encodeRat,encodeInt]
  | cons q qs=>
    have hh:=list_flatMap_member_length_le encodeRat (q::qs) q (by simp)
    have hn:=encodeRat_num_bits_le q
    have hd:=encodeRat_den_bits_le q
    simp only [List.headD_cons,ArithmeticGate.encode,encodeList,List.length_append]
    omega
lemma circuit_scalar_bits_le_encode {n : ℕ} (C : ArithmeticCircuit n) (cs : List ℚ)
    (hg : ArithmeticGate.constant cs∈C.gates) :
    (cs.headD 0).num.natAbs.bits.length≤C.encode.length ∧
    (cs.headD 0).den.bits.length≤C.encode.length := by
  have hh:=list_flatMap_member_length_le ArithmeticGate.encode C.gates (.constant cs) hg
  have hn:=arithmeticConstant_head_bits_le (n:=n) cs
  simp only [ArithmeticCircuit.encode,encodeList,List.length_append]
  omega
end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
namespace APSCounting893.Main
lemma integerPolynomialMass_eq_sum {σ : Type} (p : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ))
    (hs : p.support⊆s) : integerPolynomialMass p=∑ e ∈ s,(p.coeff e).natAbs := by
  classical
  apply Finset.sum_subset hs
  intro e he hnot
  rw [MvPolynomial.notMem_support_iff.mp hnot]
  rfl
lemma integerPolynomialMass_add {σ : Type} (p q : MvPolynomial σ ℤ) :
    integerPolynomialMass (p+q) ≤ integerPolynomialMass p+integerPolynomialMass q := by
  classical
  let s := p.support∪q.support
  rw [integerPolynomialMass_eq_sum (p+q) s MvPolynomial.support_add,
    integerPolynomialMass_eq_sum p s Finset.subset_union_left,
    integerPolynomialMass_eq_sum q s Finset.subset_union_right,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e he
  rw [MvPolynomial.coeff_add]
  exact Int.natAbs_add_le _ _
lemma integerPolynomialMass_zero {σ : Type} : integerPolynomialMass (0 : MvPolynomial σ ℤ)=0 := by
  simp [integerPolynomialMass]
lemma integerPolynomialMass_neg {σ : Type} (p : MvPolynomial σ ℤ) :
    integerPolynomialMass (-p)=integerPolynomialMass p := by
  classical
  simp [integerPolynomialMass,MvPolynomial.support_neg]
lemma integerPolynomialMass_sub {σ : Type} (p q : MvPolynomial σ ℤ) :
    integerPolynomialMass (p-q) ≤ integerPolynomialMass p+integerPolynomialMass q := by
  simpa only [sub_eq_add_neg,integerPolynomialMass_neg] using integerPolynomialMass_add p (-q)
lemma integerPolynomialMass_sum {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    integerPolynomialMass (∑ i ∈ s,f i) ≤ ∑ i ∈ s,integerPolynomialMass (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integerPolynomialMass_zero]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (integerPolynomialMass_add _ _).trans (Nat.add_le_add_left ih _)
lemma integerPolynomialMass_monomial {σ : Type} (e : σ →₀ ℕ) (a : ℤ) :
    integerPolynomialMass (MvPolynomial.monomial e a)=a.natAbs := by
  classical
  by_cases ha : a=0
  · simp [ha,integerPolynomialMass_zero]
  · simp [integerPolynomialMass,MvPolynomial.support_monomial,ha]
lemma integerPolynomialMass_mul {σ : Type} (p q : MvPolynomial σ ℤ) :
    integerPolynomialMass (p*q) ≤ integerPolynomialMass p*integerPolynomialMass q := by
  classical
  have he : p*q=∑ e ∈ p.support,∑ f ∈ q.support,
      MvPolynomial.monomial (e+f) (p.coeff e*q.coeff f) := by
    conv_lhs => rw [p.as_sum,q.as_sum]
    simp only [Finset.sum_mul,Finset.mul_sum,MvPolynomial.monomial_mul]
    rw [Finset.sum_comm]
  rw [he]
  apply (integerPolynomialMass_sum _ _).trans
  calc
    _  ≤  ∑ e ∈ p.support,∑ f ∈ q.support,(p.coeff e).natAbs*(q.coeff f).natAbs := by
      apply Finset.sum_le_sum
      intro e he
      simpa only [integerPolynomialMass_monomial,Int.natAbs_mul] using
        integerPolynomialMass_sum q.support (fun f=>MvPolynomial.monomial (e+f) (p.coeff e*q.coeff f))
    _ = integerPolynomialMass p*integerPolynomialMass q := by
      simp only [integerPolynomialMass,Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
lemma integerPolynomial_coeff_le_mass {σ : Type} (p : MvPolynomial σ ℤ) (e : σ →₀ ℕ) :
    (p.coeff e).natAbs ≤ integerPolynomialMass p := by
  classical
  by_cases he : e∈p.support
  · unfold integerPolynomialMass
    exact Finset.single_le_sum (f:=fun i=>(p.coeff i).natAbs) (fun i hi=>Nat.zero_le _) he
  · rw [MvPolynomial.notMem_support_iff.mp he]
    exact Nat.zero_le _
end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
namespace APSCounting893.Main

lemma integer_coefficient_bits_of_mass_bound {σ : Type} (p : MvPolynomial σ ℤ) (H L s : ℕ)
    (hH : H≤2^L) (hMass : integerPolynomialMass p≤(2*H)^(2^s)) :
    ∀ e,(p.coeff e).natAbs.bits.length≤(L+1)*2^s+1 := by
  intro e
  have hp : (p.coeff e).natAbs≤2^((L+1)*2^s) := by
    calc
      _ ≤ integerPolynomialMass p := integerPolynomial_coeff_le_mass p e
      _ ≤ (2*H)^(2^s) := hMass
      _ ≤ (2*2^L)^(2^s) := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hH) _
      _ = 2^((L+1)*2^s) := by rw [←pow_succ',←pow_mul]
  have ht : (p.coeff e).natAbs<2^((L+1)*2^s+1) := hp.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  simpa only [Nat.size_eq_bits_len] using Nat.size_le.mpr ht
end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
namespace APSCounting893.Main

lemma circuit_integer_coefficient_bit_bound_proof {n : ℕ} (C : ArithmeticCircuit n)
    (ps : List (IntegerPolynomialPair n)) (hps : integerCircuitValues C=some ps) :
    ∀ p ∈ ps,∀ e : Fin n →₀ ℕ,
      (p.1.coeff e).natAbs.bits.length ≤ (C.encode.length+1)*2^C.gates.length+1 ∧
      (p.2.coeff e).natAbs.bits.length ≤ (C.encode.length+1)*2^C.gates.length+1 := by
  let L := C.encode.length
  have hConst : ∀ g ∈ C.gates,match g with
      | .constant cs => (cs.headD 0).num.natAbs≤2^L ∧ (cs.headD 0).den≤2^L
      | _ => True := by
    intro g hg
    cases g with
    | constant cs =>
      obtain ⟨hn,hd⟩ := circuit_scalar_bits_le_encode C cs hg
      exact ⟨(Nat.size_le.mp (by simpa only [Nat.size_eq_bits_len] using hn)).le,
        (Nat.size_le.mp (by simpa only [Nat.size_eq_bits_len] using hd)).le⟩
    | «variable» i | add a b | sub a b | mul a b | div a b => trivial
  have hMass := circuit_coefficient_mass_bound C (2^L)
    (Nat.one_le_pow _ _ (by decide)) hConst ps hps
  intro p hp e
  have hm : max (integerPolynomialMass p.1) (integerPolynomialMass p.2)≤(2*2^L)^(2^C.gates.length) := hMass p hp
  exact ⟨integer_coefficient_bits_of_mass_bound p.1 (2^L) L C.gates.length le_rfl
      ((le_max_left _ _).trans hm) e,
    integer_coefficient_bits_of_mass_bound p.2 (2^L) L C.gates.length le_rfl
      ((le_max_right _ _).trans hm) e⟩
end APSCounting893.Main
end Component_5

open APSCounting893.Main
theorem solution {n : ℕ} (C : ArithmeticCircuit n)
    (ps : List (IntegerPolynomialPair n)) (hps : integerCircuitValues C=some ps) :
    ∀ p ∈ ps,∀ e : Fin n →₀ ℕ,
      (p.1.coeff e).natAbs.bits.length ≤ (C.encode.length+1)*2^C.gates.length+1 ∧
      (p.2.coeff e).natAbs.bits.length ≤ (C.encode.length+1)*2^C.gates.length+1 := by
  exact circuit_integer_coefficient_bit_bound_proof C ps hps

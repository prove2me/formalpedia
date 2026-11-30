-- Prove2me | solution 1 for APSCounting893.Main.sampled_resultant_total_coefficient_representation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T05:53:40.013476+00:00
-- url     : https://prove2.me/submissions/f6346135-cbc4-4eb8-a946-dd603819a731

import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_11.hex_03.Def_APSCounting893_Main_PackedCoefficientRepresentations
import Definitions.hex_9d.hex_93.Def_APSCounting893_Main_SampledResultant
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_92.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat
import Theorems.hex_5e.hex_1e.Thm_APSCounting893_Main_sampled_resultant_degree_bound
import Theorems.hex_bf.hex_6b.Thm_APSCounting893_Main_sampled_resultant_packed_coefficient_nodes
import Theorems.hex_ed.hex_b4.Thm_APSCounting893_Main_sampled_resultant_rational_model
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_polyBound_unary (a b : ℕ) : ComputableTidilyInPolyTime
    (polyBound a b) encUnary encUnary := by
  have hi := id' (encIn:=encUnary)
  have hplus := unary_add.comp (hi.prod (const 1))
  have hp := (unary_pow b).comp hplus
  have hh := unary_mul.comp ((const a).prod hp)
  exact hh.of_enc_eq (fun n => rfl)

end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace APSCounting893.Main

lemma encodeNat_length_pos (n : ℕ) : 0 < (encodeNat n).length := by
  simp [encodeNat]

lemma arithmeticGate_encode_length_pos {n : ℕ} (g : ArithmeticGate n) : 0 < g.encode.length := by
  cases g <;> simp [ArithmeticGate.encode,encodeNat]

lemma gates_length_le_flatMap_encode {n : ℕ} (gs : List (ArithmeticGate n)) :
    gs.length ≤ (gs.flatMap ArithmeticGate.encode).length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have hg:=arithmeticGate_encode_length_pos g
    simp only [List.length_cons,List.flatMap_cons,List.length_append]
    omega

lemma circuit_gates_length_le_encode {n : ℕ} (C : ArithmeticCircuit n) : C.gates.length ≤ C.encode.length := by
  have hh:=gates_length_le_flatMap_encode C.gates
  simp only [ArithmeticCircuit.encode,encodeList,List.length_append]
  omega

lemma output_count_le_encode {n : ℕ} (C : ArithmeticCircuit n) : C.outputs.length ≤ C.encode.length := by
  have hh : C.outputs.length ≤ (C.outputs.flatMap encodeNat).length := by
    induction C.outputs with
    | nil => rfl
    | cons o os ih =>
      have ho:=encodeNat_length_pos o
      simp only [List.length_cons,List.flatMap_cons,List.length_append]
      omega
  simp only [ArithmeticCircuit.encode,encodeList,List.length_append]
  omega

lemma ReducedCircuit.dimension_le_encode (I : ReducedCircuit) : I.n+1 ≤ I.C.encode.length := by
  rw [←I.outputCount]
  exact output_count_le_encode I.C

end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
namespace APSCounting893.Main
lemma integer_list_count_le_encoding (xs : List ℤ) : xs.length ≤ (encodeList encodeInt xs).length := by
  have hh : xs.length ≤ (xs.flatMap encodeInt).length:=by
    induction xs with
    | nil=>rfl
    | cons z zs ih=>
      have hz : 0 < (encodeInt z).length:=by simp [encodeInt]
      simp only [List.length_cons,List.flatMap_cons,List.length_append]
      omega
  simp only [encodeList,List.length_append]
  omega
lemma sampled_input_dimension_length (I : ReducedCircuit) (theta : SampleTuple I) :
    I.n+(I.n+1)+1 ≤ (encodeSample I theta).length := by
  have hC:=I.dimension_le_encode
  have hTheta:=integer_list_count_le_encoding (List.ofFn theta)
  simp only [List.length_ofFn] at hTheta
  simp only [encodeSample,List.length_append]
  omega
end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_sampled_resultant_coefficient_radix :
    ComputableTidilyInPolyTime sampledResultantCoefficientRadix encBits encNat:=
  binary_add' (binary_two_pow.comp ((native_polyBound_unary 32 2).comp length_bits)) (const 1)
lemma sampled_resultant_coefficient_radix_positive (x : Word) : 0 < sampledResultantCoefficientRadix x:=by
  exact Nat.zero_lt_succ _
lemma sampled_resultant_coefficient_radix_bound (I : ReducedCircuit) (theta : SampleTuple I)
    (e : Fin 4 →₀ ℕ) (he : e∈(rationalSampledResultant I theta).support) (i : Fin 4) :
    e i < sampledResultantCoefficientRadix (encodeSample I theta) := by
  classical
  have hMap:=(sampled_resultant_rational_model I theta).1
  have hCoeff : (sampledResultant I theta).coeff e≠0:=by
    rw [←hMap,MvPolynomial.coeff_map]
    exact (map_ne_zero_iff (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective).2
      (MvPolynomial.mem_support_iff.mp he)
  have hSupport:=MvPolynomial.mem_support_iff.mpr hCoeff
  have hCoordinate : e i ≤ (sampledResultant I theta).totalDegree:=
    (MvPolynomial.le_degreeOf_of_mem_support i hSupport).trans (MvPolynomial.degreeOf_le_totalDegree _ i)
  obtain ⟨hDegree,hBound⟩:=sampled_resultant_degree_bound I theta
  have hLength : I.C.encode.length ≤ (encodeSample I theta).length:=by
    simp only [encodeSample,List.length_append]
    omega
  have hClock : polyBound 32 2 I.C.encode.length ≤ polyBound 32 2 (encodeSample I theta).length:=by
    unfold polyBound
    exact Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left (Nat.add_le_add_right hLength 1) 2)
  exact Nat.lt_succ_of_le ((hCoordinate.trans (hDegree.trans hBound)).trans
    (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hClock))
end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
namespace APSCounting893.Main

lemma bounded_natural_digits_block (B : ℕ) (hB : 0 < B) (a : List ℕ)
    (ha : ∀ x ∈ a,x < B) (q : ℕ) :
    Nat.ofDigits B a/B^q%B=a.getD q 0 := by
  rw [Nat.ofDigits_div_pow_eq_ofDigits_drop q hB a ha,Nat.ofDigits_mod_eq_head!]
  have hHead : (a.drop q).head! = a.getD q 0 := by
    simp only [List.head!_eq_head?_getD,List.head?_drop,List.getD]
    rfl
  rw [hHead]
  apply Nat.mod_eq_of_lt
  by_cases hq : q < a.length
  · rw [List.getD_eq_getElem _ _ hq]
    exact ha _ (List.getElem_mem _)
  · rw [List.getD_eq_default _ _ (by omega)]
    exact hB
end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma packed_node_rational_pair_value (G : Word → ℕ) (u : Word) :
    ((packedNodeRationalPair G u).1 : ℚ)/((packedNodeRationalPair G u).2 : ℚ)=
      rationalNodeValue G u := by
  unfold packedNodeRationalPair rationalNodeValue
  split_ifs <;> simp only [Int.cast_neg,Int.cast_natCast]
lemma packed_exponent_vector_of_digits (B : ℕ) (hB : 0 < B) (e : Fin 4 →₀ ℕ)
    (he : ∀ i,e i < B) :
    Finsupp.equivFunOnFinite.symm (fun i : Fin 4=>
      Nat.ofDigits B (List.ofFn (fun j=>e j))/B^i.val%B)=e := by
  classical
  apply Finsupp.ext
  intro i
  change Nat.ofDigits B (List.ofFn (fun j=>e j))/B^i.val%B=e i
  rw [bounded_natural_digits_block B hB _ (by
    intro k hk
    obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hk
    exact he j)]
  simp only [List.getD,List.getElem?_ofFn,dif_pos i.isLt,Option.getD_some]
lemma packed_coefficient_representation_positive (G : Word → ℕ) (node : Word → Word) (B : Word → ℕ)
    (hPositive : RationalNodeDenominatorsPositive G) (x : Word) (e : Fin 4 →₀ ℕ) :
    0 < (packedCoefficientRepresentation G node B x e).2 := by
  classical
  unfold packedCoefficientRepresentation
  split_ifs
  · exact hPositive _
  · decide
lemma packed_coefficient_representation_actual (G : Word → ℕ) (node : Word → Word)
    (hValue : ∀ (I : ReducedCircuit) (theta : SampleTuple I) (t : ℕ),
      let x:=encodeSample I theta
      let B:=2^polyBound 32 2 x.length+1
      rationalNodeValue G (node (frame x++t.bits))=
        (rationalSampledResultant I theta).coeff
          (Finsupp.equivFunOnFinite.symm (fun i : Fin 4=>t/B^i.val%B)))
    (I : ReducedCircuit) (theta : SampleTuple I) (e : Fin 4 →₀ ℕ) :
    (rationalSampledResultant I theta).coeff e=
      ((packedCoefficientRepresentation G node sampledResultantCoefficientRadix (encodeSample I theta) e).1 : ℚ)/
      ((packedCoefficientRepresentation G node sampledResultantCoefficientRadix (encodeSample I theta) e).2 : ℚ) := by
  classical
  let x:=encodeSample I theta
  by_cases hBox : ∀ i,e i < sampledResultantCoefficientRadix x
  · have hCoef:=hValue I theta (Nat.ofDigits (sampledResultantCoefficientRadix x) (List.ofFn (fun i=>e i)))
    dsimp only at hCoef
    change rationalNodeValue G (node (frame x++(Nat.ofDigits (sampledResultantCoefficientRadix x)
      (List.ofFn (fun i=>e i))).bits))=(rationalSampledResultant I theta).coeff
      (Finsupp.equivFunOnFinite.symm (fun i : Fin 4=>
        Nat.ofDigits (sampledResultantCoefficientRadix x) (List.ofFn (fun j=>e j))/
          (sampledResultantCoefficientRadix x)^i.val%sampledResultantCoefficientRadix x)) at hCoef
    rw [packed_exponent_vector_of_digits _ (sampled_resultant_coefficient_radix_positive x) e hBox] at hCoef
    rw [packedCoefficientRepresentation,if_pos hBox,packed_node_rational_pair_value]
    exact hCoef.symm
  · have hZero : (rationalSampledResultant I theta).coeff e=0:=by
      by_contra hNonzero
      have hSupport:=MvPolynomial.mem_support_iff.mpr hNonzero
      exact hBox (fun i=>sampled_resultant_coefficient_radix_bound I theta e hSupport i)
    rw [packedCoefficientRepresentation,if_neg hBox,hZero]
    simp only [Int.cast_zero,Nat.cast_one,zero_div]
end APSCounting893.Main
end Component_5

section Component_6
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
end Component_6

section Component_7
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma native_precomposition_exponential_height (F : Word → ℕ) (source : Word → Word) (c d : ℕ)
    (hs : ComputableTidilyInPolyTime source encBits encBits)
    (hF : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length) :
    ∃ e f,∀ x,(F (source x)).bits.length ≤ 2^polyBound e f x.length := by
  obtain ⟨u,v,hlen⟩ := hs.polyBounded_length.exists_le
  have hlen' : ∀ x,(source x).length ≤ polyBound u v x.length := by
    simpa only [encBits_apply,polyBound] using hlen
  refine ⟨c*(u+1)^d,v*d,?_⟩
  intro x
  have hslen : (source x).length+1 ≤ (u+1)*(x.length+1)^v := by
    have hh := hlen' x
    have hp : 1 ≤ (x.length+1)^v := Nat.one_le_pow _ _ (by omega)
    simp only [polyBound] at hh
    nlinarith
  have hclock : polyBound c d (source x).length ≤ polyBound (c*(u+1)^d) (v*d) x.length := by
    have hh := Nat.pow_le_pow_left hslen d
    rw [mul_pow,←pow_mul] at hh
    simp only [polyBound]
    nlinarith
  exact (hF _).trans (Nat.pow_le_pow_right (by decide) hclock)
end APSCounting893.Main
end Component_7

section Component_8
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def packedCoefficientBoundWord (x : Word) : Word:=
  frame x++((sampledResultantCoefficientRadix x)^4).bits
lemma native_natural_fourth_power :
    ComputableTidilyInPolyTime (fun m : ℕ=>m^4) encNat encNat := by
  have hi:=id' (encIn:=encNat)
  have hSquare:=binary_mul' hi hi
  have hFourth:=binary_mul' hSquare hSquare
  exact hFourth.of_enc_eq (fun m=>congrArg encNat (show m^4=(m*m)*(m*m) by ring))
lemma native_packed_coefficient_bound_word :
    ComputableTidilyInPolyTime packedCoefficientBoundWord encBits encBits := by
  have hPow:=native_natural_fourth_power.comp native_sampled_resultant_coefficient_radix
  have hOutput:=bitsAppend (bitsFrame encBits) (natBits.comp hPow)
  apply hOutput.of_enc_eq
  intro x
  simp only [packedCoefficientBoundWord,Function.comp_apply,encBits_apply]
lemma packed_coefficient_query_length_bound (x : Word) (e : Fin 4 →₀ ℕ)
    (he : ∀ i,e i < sampledResultantCoefficientRadix x) :
    (frame x++(Nat.ofDigits (sampledResultantCoefficientRadix x) (List.ofFn (fun i=>e i))).bits).length ≤
      (packedCoefficientBoundWord x).length := by
  have hBase : 1 < sampledResultantCoefficientRadix x:=by
    have hp:=Nat.two_pow_pos (polyBound 32 2 x.length)
    unfold sampledResultantCoefficientRadix
    omega
  have hPacked : Nat.ofDigits (sampledResultantCoefficientRadix x) (List.ofFn (fun i=>e i))<
      (sampledResultantCoefficientRadix x)^4:=by
    have hh:=Nat.ofDigits_lt_base_pow_length hBase (show ∀ v∈List.ofFn (fun i=>e i),v < sampledResultantCoefficientRadix x by
      intro v hv
      obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hv
      exact he i)
    simpa only [List.length_ofFn] using hh
  have hBits:=Nat.size_le_size hPacked.le
  simpa only [packedCoefficientBoundWord,List.length_append,←Nat.size_eq_bits_len] using
    Nat.add_le_add_left hBits (frame x).length
lemma native_bounded_query_exponential_height (F : Word → ℕ) (boundWord : Word → Word)
    (c d : ℕ) (hNative : ComputableTidilyInPolyTime boundWord encBits encBits)
    (hHeight : ∀ z,(F z).bits.length ≤ 2^polyBound c d z.length) :
    ∃ C D : ℕ,∀ (x z : Word),z.length ≤ (boundWord x).length →
      (F z).bits.length ≤ 2^polyBound C D x.length := by
  obtain ⟨u,v,hLength⟩:=hNative.polyBounded_length.exists_le
  have hLen : ∀ x,(boundWord x).length ≤ polyBound u v x.length:=by
    simpa only [encBits_apply,polyBound] using hLength
  refine ⟨c*(u+1)^d,v*d,?_⟩
  intro x z hz
  have hZLength : z.length+1 ≤ (u+1)*(x.length+1)^v:=by
    have hh:=hz.trans (hLen x)
    have hp:=Nat.one_le_pow v (x.length+1) (by omega)
    simp only [polyBound] at hh
    nlinarith
  have hClock : polyBound c d z.length ≤ polyBound (c*(u+1)^d) (v*d) x.length:=by
    have hh:=Nat.pow_le_pow_left hZLength d
    rw [mul_pow,←pow_mul] at hh
    simp only [polyBound]
    nlinarith
  exact (hHeight z).trans (Nat.pow_le_pow_right (by decide) hClock)
lemma packed_coefficient_representation_height (G : Word → ℕ) (node : Word → Word) (c d : ℕ)
    (hNode : ComputableTidilyInPolyTime node encBits encBits)
    (hHeight : ∀ z,(G z).bits.length ≤ 2^polyBound c d z.length) :
    ∃ C D : ℕ,∀ (x : Word) (e : Fin 4 →₀ ℕ),
      (packedCoefficientRepresentation G node sampledResultantCoefficientRadix x e).1.natAbs.bits.length ≤
        2^polyBound C D x.length ∧
      (packedCoefficientRepresentation G node sampledResultantCoefficientRadix x e).2.bits.length ≤
        2^polyBound C D x.length := by
  classical
  obtain ⟨cm,dm,hMag⟩:=native_precomposition_exponential_height G (rationalNodeMagnitude ∘ node) c d
    (native_rationalNodeMagnitude.comp hNode) hHeight
  obtain ⟨cd,dd,hDen⟩:=native_precomposition_exponential_height G (rationalNodeDenominator ∘ node) c d
    (native_rationalNodeDenominator.comp hNode) hHeight
  obtain ⟨Cm,Dm,hMagBound⟩:=native_bounded_query_exponential_height
    (G ∘ rationalNodeMagnitude ∘ node) packedCoefficientBoundWord cm dm native_packed_coefficient_bound_word hMag
  obtain ⟨Cd,Dd,hDenBound⟩:=native_bounded_query_exponential_height
    (G ∘ rationalNodeDenominator ∘ node) packedCoefficientBoundWord cd dd native_packed_coefficient_bound_word hDen
  refine ⟨Cm+Cd,max Dm Dd,?_⟩
  intro x e
  have hClock (A E : ℕ) (hA : A ≤ Cm+Cd) (hE : E ≤ max Dm Dd) :
      polyBound A E x.length ≤ polyBound (Cm+Cd) (max Dm Dd) x.length:=by
    unfold polyBound
    exact Nat.mul_le_mul hA (Nat.pow_le_pow_right (by omega) hE)
  by_cases he : ∀ i,e i < sampledResultantCoefficientRadix x
  · have hLen:=packed_coefficient_query_length_bound x e he
    have hM:=(hMagBound x _ hLen).trans (Nat.pow_le_pow_right (by decide) (hClock Cm Dm (by omega) (le_max_left _ _)))
    have hD:=(hDenBound x _ hLen).trans (Nat.pow_le_pow_right (by decide) (hClock Cd Dd (by omega) (le_max_right _ _)))
    unfold packedCoefficientRepresentation
    rw [if_pos he]
    unfold packedNodeRationalPair
    split_ifs <;> simpa only [Int.natAbs_neg,Int.natAbs_natCast,Function.comp_apply] using And.intro hM hD
  · unfold packedCoefficientRepresentation
    rw [if_neg he]
    have hh : 1 ≤ 2^polyBound (Cm+Cd) (max Dm Dd) x.length:=Nat.one_le_pow _ _ (by decide)
    constructor <;> simpa using hh
end APSCounting893.Main
end Component_8

section Component_9
set_option autoImplicit false
set_option maxRecDepth 4096
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma sampled_resultant_total_coefficient_representation_proof :
    ∃ (G : Word → ℕ) (node : Word → Word) (c d C D : ℕ),
      AtCHLevel 497866 (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound c d z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      ComputableTidilyInPolyTime node encBits encBits ∧
      let rho:=packedCoefficientRepresentation G node sampledResultantCoefficientRadix
      (∀ (x : Word) (e : Fin 4 →₀ ℕ),0 < (rho x e).2) ∧
      (∀ (I : ReducedCircuit) (theta : SampleTuple I) (e : Fin 4 →₀ ℕ),
        (sampledResultant I theta).coeff e=
          ((rho (encodeSample I theta) e).1 : ℂ)/((rho (encodeSample I theta) e).2 : ℂ)) ∧
      (∀ (x : Word) (e : Fin 4 →₀ ℕ),
        (rho x e).1.natAbs.bits.length ≤ 2^polyBound C D x.length ∧
        (rho x e).2.bits.length ≤ 2^polyBound C D x.length) := by
  obtain ⟨G,c,d,node,hBits,hHeight,hPositive,hNode,hValue⟩:=sampled_resultant_packed_coefficient_nodes
  obtain ⟨C,D,hRepresentationHeight⟩:=packed_coefficient_representation_height G node c d hNode hHeight
  refine ⟨G,node,c,d,C,D,hBits,hHeight,hPositive,hNode,?_,?_,hRepresentationHeight⟩
  · exact packed_coefficient_representation_positive G node sampledResultantCoefficientRadix hPositive
  · intro I theta e
    have hRational:=packed_coefficient_representation_actual G node hValue I theta e
    have hMap:=(sampled_resultant_rational_model I theta).1
    rw [←hMap,MvPolynomial.coeff_map]
    rw [hRational]
    simp only [eq_ratCast,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast]
end APSCounting893.Main
end Component_9

open APSCounting893.Main
open Turing.MultiTapeTM
theorem solution :
    ∃ (G : Word → ℕ) (node : Word → Word) (c d C D : ℕ),
      AtCHLevel 497866 (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound c d z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      ComputableTidilyInPolyTime node encBits encBits ∧
      let rho:=packedCoefficientRepresentation G node sampledResultantCoefficientRadix
      (∀ (x : Word) (e : Fin 4 →₀ ℕ),0<(rho x e).2) ∧
      (∀ (I : ReducedCircuit) (theta : SampleTuple I) (e : Fin 4 →₀ ℕ),
        (sampledResultant I theta).coeff e=
          ((rho (encodeSample I theta) e).1 : ℂ)/((rho (encodeSample I theta) e).2 : ℂ)) ∧
      (∀ (x : Word) (e : Fin 4 →₀ ℕ),
        (rho x e).1.natAbs.bits.length ≤ 2^polyBound C D x.length ∧
        (rho x e).2.bits.length ≤ 2^polyBound C D x.length) := by
  exact sampled_resultant_total_coefficient_representation_proof

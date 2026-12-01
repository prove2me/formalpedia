-- Prove2me | solution 1 for APSCounting893.Main.prime_polynomial_irreducibility_in_ch
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T20:53:01.480874+00:00
-- url     : https://prove2.me/submissions/40fdb816-8680-415b-97e2-39dfc62908c8

import Definitions.hex_b9.hex_66.Def_APSCounting893_Main_BinaryOracleArithmetic
import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_12.hex_08.Def_APSCounting893_Main_ModularJacobianComputation
import Definitions.hex_90.hex_b4.Def_APSCounting893_Main_OracleProofPrimitives
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_5b.hex_bd.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Iteration
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_a0.hex_0c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_BinaryDiv
import Definitions.hex_3a.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Frame_Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Size
import Mathlib.Data.ZMod.Basic
import Theorems.hex_63.hex_9f.Thm_APSCounting893_Main_bounded_majority_oracle_pp
import Theorems.hex_9e.hex_89.Thm_APSCounting893_Main_bounded_quantification_oracle_pp
import Theorems.hex_6d.hex_51.Thm_APSCounting893_Main_counting_hierarchy_intersection
import Theorems.hex_02.hex_a0.Thm_APSCounting893_Main_native_polynomial_oracle_preimage
import Theorems.hex_3e.hex_ff.Thm_APSCounting893_Main_stack_program_polynomial_simulation
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main
lemma unframe_pairWord (x y : Word) : Turing.MultiTapeTM.unframe (pairWord x y)=x :=
  Turing.MultiTapeTM.unframe_frame_append x y
lemma dropFrame_pairWord (x y : Word) : Turing.MultiTapeTM.dropFrame (pairWord x y)=y :=
  Turing.MultiTapeTM.dropFrame_frame_append x y
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
noncomputable def naturalCoefficientPolynomial (R : Type) [CommSemiring R] (cs:List ℕ) : Polynomial R :=
  ∑ i∈Finset.range cs.length,Polynomial.monomial i (cs.getD i 0:R)
lemma natural_coefficient_polynomial_coeff {R : Type} [CommSemiring R] (cs:List ℕ) (k:ℕ) :
    (naturalCoefficientPolynomial R cs).coeff k=(cs.getD k 0:R) := by
  classical
  unfold naturalCoefficientPolynomial
  simp only [Polynomial.finsetSum_coeff,Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  by_cases hk:k<cs.length
  · simp [hk]
  · have hGet : cs.getD k 0=0 := List.getD_eq_default cs 0 (by omega)
    simp [hk,hGet]
def naturalPolynomialConvolution (q : List ℕ × (List ℕ × ℕ)) : ℕ :=
  ((List.range q.1.length).map (fun i=>
    if i≤q.2.2 then q.1.getD i 0*q.2.1.getD (q.2.2-i) 0 else 0)).sum
lemma natural_polynomial_convolution_spec {R : Type} [CommSemiring R] (g h:List ℕ) (k:ℕ) :
    (naturalCoefficientPolynomial R g*naturalCoefficientPolynomial R h).coeff k=
      (naturalPolynomialConvolution (g,(h,k)):R) := by
  classical
  have hSum (n:ℕ) :
      (((List.range n).map (fun i=>if i≤k then g.getD i 0*h.getD (k-i) 0 else 0)).sum:R)=
        ∑ i∈Finset.range n,((if i≤k then g.getD i 0*h.getD (k-i) 0 else 0):ℕ) := by
    induction n with
    | zero=>simp
    | succ n ih=>
        simp only [List.range_succ,List.map_append,List.map_singleton,List.sum_append,List.sum_cons,
          List.sum_nil,add_zero,Nat.cast_add,Finset.sum_range_succ,ih]
  change _=(((List.range g.length).map (fun i=>if i≤k then g.getD i 0*h.getD (k-i) 0 else 0)).sum:R)
  rw [hSum]
  change ((∑ i∈Finset.range g.length,Polynomial.monomial i (g.getD i 0:R))*
    naturalCoefficientPolynomial R h).coeff k=_
  rw [Finset.sum_mul,Polynomial.finsetSum_coeff,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [←Polynomial.C_mul_X_pow_eq_monomial,mul_assoc,Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow_mul']
  by_cases hik:i≤k <;>
    simp [hik,natural_coefficient_polynomial_coeff,Nat.cast_mul]
end APSCounting893.Main
end Component_1

section Component_2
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
end Component_2

section Component_3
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
end Component_3

section Component_4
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
end Component_4

section Component_5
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
end Component_5

section Component_6
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
abbrev PolynomialConvolutionQuery := List ℕ × (List ℕ × ℕ)
def encPolynomialConvolutionQuery : PolynomialConvolutionQuery ↪ Word :=
  encPair (encList encNat) (encPair (encList encNat) encNat)
lemma natural_polynomial_convolution_native :
    ComputableTidilyInPolyTime naturalPolynomialConvolution encPolynomialConvolutionQuery encNat := by
  have hQ:=id' (encIn:=encPolynomialConvolutionQuery)
  have hRange:=native_bounded_sum_range.comp ((length_list encNat).comp hQ.fst')
  have hOuter:=fst encPolynomialConvolutionQuery encNat
  have hI:=snd encPolynomialConvolutionQuery encNat
  have hLeft:=listGetD_binary (encA:=encNat) 0 hOuter.fst' hI
  have hRight:=listGetD_binary (encA:=encNat) 0 hOuter.snd'.fst'
    (binary_sub' hOuter.snd'.snd' hI)
  have hTerm:=ite_decide (binary_le' hI hOuter.snd'.snd')
    (binary_mul' hLeft hRight) (const 0)
  exact binary_sum.comp (mapWithInput hRange hTerm)
end APSCounting893.Main
end Component_6

section Component_7
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def boundedAll (n : Word → ℕ) (test : Word × ℕ → Bool) (x : Word) : Bool:=
  decide (boundedBinarySum n (fun q=>if test q then 0 else 1) x=0)
lemma native_boundedAll (n : Word → ℕ) (test : Word × ℕ → Bool)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (ht : ComputableTidilyInPolyTime test (encPair encBits encNat) encBool) :
    ComputableTidilyInPolyTime (boundedAll n test) encBits encBool:=
  decide_eq' (native_boundedBinarySum n (fun q=>if test q then 0 else 1)
    hn (ht.cond (const 0) (const 1))) (const 0)
lemma boundedAll_correct (n : Word → ℕ) (test : Word × ℕ → Bool) (x : Word)
    (hn : n x ≤ x.length) : boundedAll n test x=true ↔ ∀ i : Fin (n x),test (x,i.val)=true := by
  unfold boundedAll
  rw [decide_eq_true_eq,boundedBinarySum_of_le _ _ x hn,Finset.sum_eq_zero_iff]
  simp only [Finset.mem_univ,true_implies]
  constructor
  · intro h i
    have hh:=h i
    cases hi : test (x,i.val) <;> simp only [hi,Bool.false_eq_true,ite_false,ite_true] at hh ⊢
    omega
  · intro h i
    simp only [h i,ite_true]
end APSCounting893.Main
end Component_7

section Component_8
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
abbrev PolynomialProductQuery := ℕ × (List ℕ × (List ℕ × List ℕ))
def encPolynomialProductQuery : PolynomialProductQuery ↪ Word :=
  encPair encNat (encPair (encList encNat) (encPair (encList encNat) (encList encNat)))
def naturalPolynomialProductCheck (q:PolynomialProductQuery) : Bool :=
  (List.range (q.2.1.length+q.2.2.1.length+q.2.2.2.length)).all (fun i=>
    decide (q.2.1.getD i 0%q.1=naturalPolynomialConvolution (q.2.2.1,(q.2.2.2,i))%q.1))
lemma natural_polynomial_product_check_native :
    ComputableTidilyInPolyTime naturalPolynomialProductCheck encPolynomialProductQuery encBool := by
  have hQ:=id' (encIn:=encPolynomialProductQuery)
  have hSize:=unary_add.comp
    ((unary_add.comp (((length_list encNat).comp hQ.snd'.fst').prod
      ((length_list encNat).comp hQ.snd'.snd'.fst'))).prod
      ((length_list encNat).comp hQ.snd'.snd'.snd'))
  have hRange:=native_bounded_sum_range.comp hSize
  have hOuter:=fst encPolynomialProductQuery encNat
  have hI:=snd encPolynomialProductQuery encNat
  have hF:=listGetD_binary (encA:=encNat) 0 hOuter.snd'.fst' hI
  have hConvolution:=natural_polynomial_convolution_native.comp
    (hOuter.snd'.snd'.fst'.prod (hOuter.snd'.snd'.snd'.prod hI))
  exact allWithInput hRange
    (decide_eq' (binary_mod' hF hOuter.fst') (binary_mod' hConvolution hOuter.fst'))
end APSCounting893.Main
end Component_8

section Component_9
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
def naturalMonicPositiveCheck (cs:List ℕ) : Bool :=
  decide (2≤cs.length ∧ cs.getD (cs.length-1) 0=1)
lemma natural_coefficient_polynomial_monic {R:Type} [CommRing R] [Nontrivial R]
    (cs:List ℕ) (h:naturalMonicPositiveCheck cs=true) :
    (naturalCoefficientPolynomial R cs).Monic ∧
      (naturalCoefficientPolynomial R cs).natDegree=cs.length-1 ∧
      0 < (naturalCoefficientPolynomial R cs).natDegree := by
  have hs:2≤cs.length ∧ cs.getD (cs.length-1) 0=1 := by
    simpa [naturalMonicPositiveCheck] using h
  have hCoeff:(naturalCoefficientPolynomial R cs).coeff (cs.length-1)=1 := by
    rw [natural_coefficient_polynomial_coeff,hs.2,Nat.cast_one]
  have hDegree:(naturalCoefficientPolynomial R cs).natDegree≤cs.length-1 := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [natural_coefficient_polynomial_coeff]
    have hGet:cs.getD k 0=0 := List.getD_eq_default cs 0 (by omega)
    rw [hGet,Nat.cast_zero]
  have hExact:=Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hDegree (hCoeff ▸ one_ne_zero)
  exact ⟨Polynomial.monic_of_natDegree_le_of_coeff_eq_one _ hDegree hCoeff,hExact,by omega⟩
def primeFieldPolynomialCoefficients (p:ℕ) (f:Polynomial (ZMod p)) : List ℕ :=
  (List.range (f.natDegree+1)).map (fun i=>(f.coeff i).val)
lemma prime_field_polynomial_coefficients_getD (p:ℕ) (hp:p.Prime)
    (f:Polynomial (ZMod p)) (k:ℕ) :
    (primeFieldPolynomialCoefficients p f).getD k 0=(f.coeff k).val := by
  letI : Fact p.Prime:=⟨hp⟩
  by_cases hk:k<f.natDegree+1
  · simp [primeFieldPolynomialCoefficients,List.getD_eq_getElem?_getD,hk]
  · have hf:f.coeff k=0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hGet:(primeFieldPolynomialCoefficients p f).getD k 0=0 :=
      List.getD_eq_default _ 0 (by simp [primeFieldPolynomialCoefficients];omega)
    rw [hGet,hf,ZMod.val_zero]
lemma prime_field_polynomial_coefficients_reconstruct (p:ℕ) (hp:p.Prime)
    (f:Polynomial (ZMod p)) :
    naturalCoefficientPolynomial (ZMod p) (primeFieldPolynomialCoefficients p f)=f := by
  letI : Fact p.Prime:=⟨hp⟩
  apply Polynomial.ext
  intro k
  rw [natural_coefficient_polynomial_coeff,prime_field_polynomial_coefficients_getD p hp]
  exact ZMod.natCast_zmod_val _
lemma prime_field_polynomial_coefficients_monic (p:ℕ) (hp:p.Prime)
    (f:Polynomial (ZMod p)) (hf:f.Monic) (hd:0 < f.natDegree) :
    naturalMonicPositiveCheck (primeFieldPolynomialCoefficients p f)=true := by
  letI : Fact p.Prime:=⟨hp⟩
  have hLen:(primeFieldPolynomialCoefficients p f).length=f.natDegree+1 := by
    simp [primeFieldPolynomialCoefficients]
  have hLast:(primeFieldPolynomialCoefficients p f).getD
      ((primeFieldPolynomialCoefficients p f).length-1) 0=1 := by
    rw [hLen,Nat.add_sub_cancel,prime_field_polynomial_coefficients_getD p hp,
      Polynomial.coeff_natDegree,hf.leadingCoeff,ZMod.val_one]
  simp only [naturalMonicPositiveCheck,decide_eq_true_eq]
  exact ⟨by omega,hLast⟩
lemma prime_field_polynomial_coefficients_bounded (p:ℕ) (hp:p.Prime)
    (f:Polynomial (ZMod p)) :
    ∀ a∈primeFieldPolynomialCoefficients p f,a < p := by
  letI : Fact p.Prime:=⟨hp⟩
  intro a ha
  obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
  exact ZMod.val_lt _
end APSCounting893.Main
end Component_9

section Component_10
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma natural_monic_positive_check_native :
    ComputableTidilyInPolyTime naturalMonicPositiveCheck (encList encNat) encBool := by
  have hCs:=id' (encIn:=encList encNat)
  have hLength:=unary_to_binary.comp (length_list encNat)
  have hLast:=listGetD_binary (encA:=encNat) 0 hCs (binary_sub' hLength (const 1))
  exact decide_and (binary_le' (const 2) hLength) (decide_eq' hLast (const 1))
def naturalMonicFactorCertificate (q:PolynomialProductQuery) : Bool :=
  naturalPolynomialProductCheck q &&
    (naturalMonicPositiveCheck q.2.2.1 && naturalMonicPositiveCheck q.2.2.2)
lemma natural_monic_factor_certificate_native :
    ComputableTidilyInPolyTime naturalMonicFactorCertificate encPolynomialProductQuery encBool := by
  have hQ:=id' (encIn:=encPolynomialProductQuery)
  exact bool_and' natural_polynomial_product_check_native
    (bool_and' (natural_monic_positive_check_native.comp hQ.snd'.snd'.fst')
      (natural_monic_positive_check_native.comp hQ.snd'.snd'.snd'))
end APSCounting893.Main
end Component_10

section Component_11
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

def fastUnaryPrefix (w : Word) : Option (ℕ × Word):=
  let n:=w.idxOf false
  if n<w.length then some (n,w.drop (n+1)) else none

lemma fastUnaryPrefix_eq_readUnary (w : Word) : fastUnaryPrefix w=readUnary w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b with
    | false => simp [fastUnaryPrefix,readUnary]
    | true =>
      unfold fastUnaryPrefix at ih ⊢
      simp only [List.idxOf_cons_ne w (show (true:Bool)≠false by decide),List.length_cons]
      rw [readUnary,←ih]
      by_cases h : w.idxOf false<w.length
      · simp [h,List.drop_succ_cons]
      · simp [h,List.drop_succ_cons]

lemma native_fastUnaryPrefix :
    Turing.MultiTapeTM.ComputableTidilyInPolyTime fastUnaryPrefix Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encOption (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)) := by
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hlist := bitsToList
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hidx : ComputableTidilyInPolyTime (fun w : Word=>w.idxOf false) encBits encUnary :=
    (idxOf encBool).comp (hlist.prod (const false))
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hlen : ComputableTidilyInPolyTime (fun w : Word=>w.length) encBits encUnary:=length_bits
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hnext := unary_add.comp (hidx.prod (const 1))
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hrest := bitsDropWithInput (id' (encIn:=encBits)) hnext
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hguard := binary_lt' (unary_to_binary.comp hidx) (unary_to_binary.comp hlen)
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hsome := (optionSome (encPair encUnary encBits)).comp (hidx.prod hrest)
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  exact hguard.ite_decide hsome (const none)

end APSCounting893.Main
end Component_11

section Component_12
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma apsCanonicalBits_append_singleton (w : Word) (b : Bool) : canonicalBits (w++[b])=b := by
  induction w with
  | nil => rfl
  | cons a w ih => cases w with
    | nil => rfl
    | cons c w => exact ih

lemma apsCanonicalBits_reverse_getD (w : Word) : canonicalBits w=w.reverse.getD 0 true := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w b ih => simp [apsCanonicalBits_append_singleton]

lemma native_apsCanonicalBits : ComputableTidilyInPolyTime canonicalBits encBits encBool := by
  have hh:=bitsGetDWithInput bitsReverse (const 0) true
  apply hh.of_enc_eq
  intro w
  rw [apsCanonicalBits_reverse_getD]


def fastBinaryPayload (p : ℕ × Word) : Option (ℕ × Word):=
  if p.1≤p.2.length then
    if canonicalBits (p.2.take p.1) then some (ofBits (p.2.take p.1),p.2.drop p.1) else none
  else none

lemma native_fastBinaryPayload : ComputableTidilyInPolyTime fastBinaryPayload
    (encPair encUnary encBits) (encOption (encPair encNat encBits)) := by
  have hn:=fst encUnary encBits
  have hw:=snd encUnary encBits
  have hlength:=length_bits.comp hw
  have hguard:=binary_le' (unary_to_binary.comp hn) (unary_to_binary.comp hlength)
  have htake:=bitsTakeWithInput hw hn
  have hdrop:=bitsDropWithInput hw hn
  have hvalue:=bitsToNat.comp htake
  have hcanon:=native_apsCanonicalBits.comp htake
  have hsome:=(optionSome (encPair encNat encBits)).comp (hvalue.prod hdrop)
  have hinner:=hcanon.cond hsome (const none)
  exact hguard.ite_decide hinner (const none)

lemma fastBinaryPayload_eq (p : ℕ × Word) : fastBinaryPayload p=
    if p.1≤p.2.length then
      if canonicalBits (p.2.take p.1) then some (bitsValue (p.2.take p.1),p.2.drop p.1) else none
    else none := rfl

end APSCounting893.Main
end Component_12

section Component_13
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_decodeNat : ComputableTidilyInPolyTime decodeNat encBits
    (encOption (encPair encNat encBits)) := by
  have hbody:=native_fastBinaryPayload.comp (snd encBits (encPair encUnary encBits))
  have hh:=optionElimWithInput (body:=fun (_ : Word) (p : ℕ × Word)=>fastBinaryPayload p)
    native_fastUnaryPrefix (const (none : Option (ℕ × Word))) hbody
  apply hh.of_enc_eq
  intro w
  rw [fastUnaryPrefix_eq_readUnary]
  unfold decodeNat
  cases hp : readUnary w with
  | none => rfl
  | some p =>
    simp only [Option.elim_some,fastBinaryPayload_eq]
    rfl

end APSCounting893.Main
end Component_13

section Component_14
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_decoderBind {α β : Type} (encA : α ↪ Word) (encB : β ↪ Word)
    (da : Word → Option (α × Word)) (db : α → Word → Option (β × Word))
    (ha : ComputableTidilyInPolyTime da encBits (encOption (encPair encA encBits)))
    (hb : ComputableTidilyInPolyTime (fun p : α × Word=>db p.1 p.2)
      (encPair encA encBits) (encOption (encPair encB encBits))) :
    ComputableTidilyInPolyTime (decoderBind da db) encBits (encOption (encPair encB encBits)) := by
  have hbody:=hb.comp (snd encBits (encPair encA encBits))
  exact optionElimWithInput (body:=fun (_ : Word) (p : α × Word)=>db p.1 p.2)
    ha (const (none : Option (β × Word))) hbody


lemma native_decoderPair {α β : Type} (encA : α ↪ Word) (encB : β ↪ Word)
    (da : Word → Option (α × Word)) (db : Word → Option (β × Word))
    (ha : ComputableTidilyInPolyTime da encBits (encOption (encPair encA encBits)))
    (hb : ComputableTidilyInPolyTime db encBits (encOption (encPair encB encBits))) :
    ComputableTidilyInPolyTime (decoderPair da db) encBits (encOption (encPair (encPair encA encB) encBits)) := by
  have hvalue:=hb.comp (snd encA encBits)
  have hsaved:=fst (encPair encA encBits) (encPair encB encBits)
  have hparsed:=snd (encPair encA encBits) (encPair encB encBits)
  have hleft:=(fst encA encBits).comp hsaved
  have hright:=(fst encB encBits).comp hparsed
  have hrest:=(snd encB encBits).comp hparsed
  have hsome:=(optionSome (encPair (encPair encA encB) encBits)).comp ((hleft.prod hright).prod hrest)
  have hinner:=optionElimWithInput
    (body:=fun (saved : α × Word) (p : β × Word)=>some ((saved.1,p.1),p.2))
    hvalue (const (none : Option ((α × β) × Word))) hsome
  exact native_decoderBind encA (encPair encA encB) da _ ha hinner

lemma decoderPair_success {α β : Type} (da : Word → Option (α × Word))
    (db : Word → Option (β × Word)) (w rest rest' : Word) (a : α) (b : β)
    (ha : da w=some (a,rest)) (hb : db rest=some (b,rest')) :
    decoderPair da db w=some ((a,b),rest') := by
  simp [decoderPair,decoderBind,ha,hb]

end APSCounting893.Main
end Component_14

section Component_15
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_decoderManyStep {α : Type} (encA : α ↪ Word)
    (da : Word → Option (α × Word))
    (ha : ComputableTidilyInPolyTime da encBits (encOption (encPair encA encBits))) :
    ComputableTidilyInPolyTime
      (fun p : (ℕ × Word) × ManyState α => decoderManyStep da p.1 p.2)
      (encPair (encPair encNat encBits) (encOption (encPair (encList encA) encBits)))
      (encOption (encPair (encList encA) encBits)) := by
  let encI := encPair encNat encBits
  let encS := encPair (encList encA) encBits
  have hi := (fst (encPair encI (encOption encS)) encS).fst'
  have hs := snd (encPair encI (encOption encS)) encS
  have hacc := hs.fst'
  have hcursor := hs.snd'
  have hcount := hi.fst'
  have hlimit := length_bits.comp hi.snd'
  have hparse := ha.comp (bitsTakeWithInput hcursor hlimit)
  have hsaved := fst (encPair (encPair encI (encOption encS)) encS) (encPair encA encBits)
  have hparsed := snd (encPair (encPair encI (encOption encS)) encS) (encPair encA encBits)
  have hnewacc := cons' hparsed.fst' (hacc.comp hsaved)
  have hnew := (optionSome encS).comp (hnewacc.prod hparsed.snd')
  have hbody := optionElimWithInput
    (body := fun (saved : ((ℕ × Word) × ManyState α) × (List α × Word))
      (p : α × Word) => some (p.1 :: saved.2.1,p.2))
    hparse (const (none : ManyState α)) hnew
  have hguard := decide_eq' (unary_to_binary.comp ((length_list encA).comp hacc)) hcount
  have hkeep := (optionSome encS).comp hs
  have hinner := hguard.ite_decide hkeep hbody
  exact optionElimWithInput
    (body := fun (p : (ℕ × Word) × ManyState α) (s : List α × Word) =>
      if s.1.length = p.1.1 then some s
      else (da (s.2.take p.1.2.length)).elim none fun q => some (q.1 :: s.1,q.2))
    (snd encI (encOption encS)) (const (none : ManyState α)) hinner

end APSCounting893.Main
end Component_15

section Component_16
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma decoderManyStep_growth {α : Type} (encA : α ↪ Word)
    (da : Word → Option (α × Word)) (c d : ℕ)
    (hsize : ∀ w, (encOption (encPair encA encBits) (da w)).length ≤ c*(w.length+1)^d)
    (input : ℕ × Word) (state : ManyState α) :
    (encOption (encPair (encList encA) encBits) (decoderManyStep da input state)).length ≤
      (encOption (encPair (encList encA) encBits) state).length +
        2*c*(input.2.length+1)^d := by
  cases state with
  | none => simp [decoderManyStep]
  | some s =>
    unfold decoderManyStep
    simp only [Option.elim_some]
    split
    · omega
    · have h := hsize (s.2.take input.2.length)
      have hlen : (s.2.take input.2.length).length+1 ≤ input.2.length+1 := by
        simp only [List.length_take]; omega
      have hp : c*((s.2.take input.2.length).length+1)^d ≤ c*(input.2.length+1)^d :=
        Nat.mul_le_mul_left c (Nat.pow_le_pow_left hlen d)
      cases hd : da (s.2.take input.2.length) with
      | none => simp
      | some p =>
        rw [hd] at h
        simp only [Option.elim_some,encOption_some,List.length_cons,length_encPair,
          encList_cons,List.length_append,length_frame,encBits_apply] at h ⊢
        simp only [Nat.mul_assoc] at *
        omega

lemma native_decoderManyLoop {α : Type} (encA : α ↪ Word)
    (da : Word → Option (α × Word))
    (ha : ComputableTidilyInPolyTime da encBits (encOption (encPair encA encBits))) :
    ComputableTidilyInPolyTime (decoderManyLoop da) (encPair encNat encBits)
      (encOption (encPair (encList encA) encBits)) := by
  obtain ⟨c,d,hsize⟩ := ha.polyBounded_length.exists_le
  let encI := encPair encNat encBits
  let encS := encPair (encList encA) encBits
  have hcount := length_bits.comp (snd encNat encBits)
  have hinit := (optionSome encS).comp ((const ([] : List α)).prod (snd encNat encBits))
  apply iterateWithInput_of_bounded_growth hcount hinit (native_decoderManyStep encA da ha)
  refine ⟨PolyBounded.of_forall_le (2*c) d ?_,decoderManyStep_growth encA da c d ?_⟩
  · intro input
    have hlen := length_le_encPair_right encNat encBits input
    simp only [encBits_apply] at hlen
    exact Nat.mul_le_mul_left (2*c) (Nat.pow_le_pow_left (Nat.add_le_add_right hlen 1) d)
  · simpa only [encBits_apply] using hsize

end APSCounting893.Main
end Component_16

section Component_17
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_decoderMany {α : Type} (encA : α ↪ Word)
    (da : Word → Option (α × Word))
    (ha : ComputableTidilyInPolyTime da encBits (encOption (encPair encA encBits))) :
    ComputableTidilyInPolyTime (decoderMany da) (encPair encNat encBits)
      (encOption (encPair (encList encA) encBits)) := by
  let encI := encPair encNat encBits
  let encS := encPair (encList encA) encBits
  have hi := fst encI encS
  have hs := snd encI encS
  have hguard := decide_eq' (unary_to_binary.comp ((length_list encA).comp hs.fst')) hi.fst'
  have hreverse := (listReverse encA).comp hs.fst'
  have hsome := (optionSome encS).comp (hreverse.prod hs.snd')
  have hbody := hguard.ite_decide hsome (const (none : ManyState α))
  exact optionElimWithInput
    (body := fun (p : ℕ × Word) (s : List α × Word) =>
      if s.1.length = p.1 then some (s.1.reverse,s.2) else none)
    (native_decoderManyLoop encA da ha) (const (none : ManyState α)) hbody

lemma native_decoderMap {α β : Type} (encA : α ↪ Word) (encB : β ↪ Word)
    (f : α → β) (da : Word → Option (α × Word))
    (ha : ComputableTidilyInPolyTime da encBits (encOption (encPair encA encBits)))
    (hf : ComputableTidilyInPolyTime f encA encB) :
    ComputableTidilyInPolyTime (decoderMap f da) encBits (encOption (encPair encB encBits)) := by
  have hp := snd encBits (encPair encA encBits)
  have hbody := (optionSome (encPair encB encBits)).comp ((hf.comp hp.fst').prod hp.snd')
  have hh := optionElimWithInput
    (body := fun (_ : Word) (p : α × Word) => some (f p.1,p.2))
    ha (const (none : Option (β × Word))) hbody
  apply hh.of_enc_eq
  intro w
  unfold decoderMap
  cases da w <;> rfl

end APSCounting893.Main
end Component_17

section Component_18
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_decoderWith {α β γ : Type} (encA : α ↪ Word) (encB : β ↪ Word)
    (encC : γ ↪ Word) (da : Word → Option (β × Word)) (f : α → β → γ)
    (ha : ComputableTidilyInPolyTime da encBits (encOption (encPair encB encBits)))
    (hf : ComputableTidilyInPolyTime (fun p : α × β => f p.1 p.2) (encPair encA encB) encC) :
    ComputableTidilyInPolyTime (decoderWith da f) (encPair encA encBits)
      (encOption (encPair encC encBits)) := by
  have hparse := ha.comp (snd encA encBits)
  have hs := fst (encPair encA encBits) (encPair encB encBits)
  have hp := snd (encPair encA encBits) (encPair encB encBits)
  have hv := hf.comp (hs.fst'.prod hp.fst')
  have hsome := (optionSome (encPair encC encBits)).comp (hv.prod hp.snd')
  have hh := optionElimWithInput
    (body := fun (saved : α × Word) (q : β × Word) => some (f saved.1 q.1,q.2))
    hparse (const (none : Option (γ × Word))) hsome
  apply hh.of_enc_eq
  intro p
  unfold decoderWith
  dsimp only [Function.comp_apply]
  cases da p.2 <;> rfl

lemma native_decoderList {α : Type} (encA : α ↪ Word) (da : Word → Option (α × Word))
    (ha : ComputableTidilyInPolyTime da encBits (encOption (encPair encA encBits))) :
    ComputableTidilyInPolyTime (decoderList da) encBits
      (encOption (encPair (encList encA) encBits)) :=
  native_decoderBind encNat (encList encA) decodeNat _ native_decodeNat (native_decoderMany encA da ha)

end APSCounting893.Main
end Component_18

section Component_19
set_option autoImplicit false
set_option maxHeartbeats 4000000

section CodecPart_0

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma unaryPrefix_append_injective (a b : ℕ) (u v : Word)
    (h : List.replicate a true ++ false :: u = List.replicate b true ++ false :: v) :
    a = b ∧ u = v := by
  induction a generalizing b with
  | zero =>
      cases b with
      | zero => simpa using h
      | succ b => simp [List.replicate_succ] at h
  | succ a ih =>
      cases b with
      | zero => simp [List.replicate_succ] at h
      | succ b =>
          simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
          obtain ⟨hab, huv⟩ := ih b h
          exact ⟨congrArg Nat.succ hab, huv⟩

lemma nat_bits_fold (n : ℕ) : n.bits.foldr Nat.bit 0 = n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n hn ih => simp only [Nat.bits_append_bit n b hn, List.foldr_cons, ih]

lemma encodeNat_append_injective (a b : ℕ) (u v : Word)
    (h : encodeNat a ++ u = encodeNat b ++ v) : a = b ∧ u = v := by
  have hh : List.replicate a.bits.length true ++ false :: (a.bits ++ u) =
      List.replicate b.bits.length true ++ false :: (b.bits ++ v) := by
    simpa only [encodeNat, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using h
  obtain ⟨hlen, hsuffix⟩ := unaryPrefix_append_injective _ _ _ _ hh
  have hbits : a.bits = b.bits := by
    have ht := congrArg (List.take a.bits.length) hsuffix
    rw [List.take_left] at ht
    rwa [hlen, List.take_left] at ht
  have hab : a = b := by
    have ht := congrArg (List.foldr Nat.bit 0) hbits
    simpa only [nat_bits_fold] using ht
  subst b
  exact ⟨rfl, List.append_cancel_left hsuffix⟩

lemma encodeNatList_append_injective (l l' : List ℕ) (u v : Word)
    (h : encodeList encodeNat l ++ u = encodeList encodeNat l' ++ v) : l = l' ∧ u = v := by
  have hh : encodeNat l.length ++ (l.flatMap encodeNat ++ u) =
      encodeNat l'.length ++ (l'.flatMap encodeNat ++ v) := by simpa only [encodeList, List.append_assoc] using h
  obtain ⟨hlen, hsuffix⟩ := encodeNat_append_injective _ _ _ _ hh
  clear h hh
  induction l generalizing l' with
  | nil =>
      have hl' : l' = [] := List.length_eq_zero_iff.mp hlen.symm
      subst l'
      exact ⟨rfl, hsuffix⟩
  | cons a l ih =>
      cases l' with
      | nil => simp at hlen
      | cons b l' =>
          have hh : encodeNat a ++ (l.flatMap encodeNat ++ u) =
              encodeNat b ++ (l'.flatMap encodeNat ++ v) := by
            simpa only [List.flatMap_cons, List.append_assoc] using hsuffix
          obtain ⟨hab, hs⟩ := encodeNat_append_injective _ _ _ _ hh
          obtain ⟨hll, huv⟩ := ih l' (Nat.succ.inj hlen) hs
          exact ⟨congrArg₂ List.cons hab hll, huv⟩

lemma coefficientPart_append_injective (p p' : CoefficientPart) (u v : Word)
    (h : p.encode ++ u = p'.encode ++ v) : p = p' ∧ u = v := by
  cases p <;> cases p' <;> simp_all [CoefficientPart.encode]

lemma coefficientQuery_injective {k : ℕ}
    (x x' : Word) (e e' : Fin (k + 1) →₀ ℕ) (part part' : CoefficientPart) (q q' : ℕ)
    (h : coefficientQuery x e part q = coefficientQuery x' e' part' q') :
    x = x' ∧ e = e' ∧ part = part' ∧ q = q' := by
  have hh := encodeNat_append_injective x.length x'.length
    (x ++ encodeList encodeNat (List.ofFn (fun i => e i)) ++ part.encode ++ encodeNat q)
    (x' ++ encodeList encodeNat (List.ofFn (fun i => e' i)) ++ part'.encode ++ encodeNat q')
    (by simpa only [coefficientQuery, List.append_assoc] using h)
  have hx : x = x' := by
    have ht := congrArg (List.take x.length) hh.2
    simp only [List.append_assoc] at ht
    rw [List.take_left] at ht
    rwa [hh.1, List.take_left] at ht
  subst x'
  have hs := List.append_cancel_left (show
    x ++ (encodeList encodeNat (List.ofFn (fun i => e i)) ++ part.encode ++ encodeNat q) =
    x ++ (encodeList encodeNat (List.ofFn (fun i => e' i)) ++ part'.encode ++ encodeNat q') from
      by simpa only [List.append_assoc] using hh.2)
  obtain ⟨helist, hs⟩ := encodeNatList_append_injective _ _
    (part.encode ++ encodeNat q) (part'.encode ++ encodeNat q')
    (by simpa only [List.append_assoc] using hs)
  have he : e = e' := by
    apply Finsupp.ext
    intro i
    exact congrFun (List.ofFn_injective helist) i
  obtain ⟨hpart, hq⟩ := coefficientPart_append_injective _ _ _ _ hs
  have hq' : q = q' := (encodeNat_append_injective q q' [] [] (by simpa using hq)).1
  exact ⟨rfl, he, hpart, hq'⟩

lemma coefficientBitLanguage_query_iff {k : ℕ} (rho : CoefficientRepresentation k)
    (x : Word) (e : Fin (k + 1) →₀ ℕ) (part : CoefficientPart) (q : ℕ) :
    CoefficientBitLanguage rho (coefficientQuery x e part q) ↔ representationBit (rho x e) part q = true := by
  constructor
  · rintro ⟨x', e', part', q', h, hb⟩
    obtain ⟨hx, he, hp, hq⟩ := coefficientQuery_injective _ _ _ _ _ _ _ _ h
    subst x'; subst e'; subst part'; subst q'
    exact hb
  · intro h
    exact ⟨x, e, part, q, rfl, h⟩

end APSCounting893.Main
end CodecPart_0

section CodecPart_1

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace APSCounting893.Main

def incrementBits : Word → Word
  | [] => [true]
  | false :: w => true :: w
  | true :: w => false :: incrementBits w

lemma incrementBits_length_le (w : Word) : (incrementBits w).length ≤ w.length + 1 := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [incrementBits] <;> omega

lemma incrementBits_nat_bits (n : ℕ) : incrementBits n.bits = (n + 1).bits := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n hn ih =>
      cases b with
      | false =>
          rw [Nat.bits_append_bit n false hn]
          have heq : Nat.bit false n + 1 = Nat.bit true n := by simp [Nat.bit_val]
          rw [heq, Nat.bits_append_bit n true (by intro; rfl)]
          rfl
      | true =>
          rw [Nat.bits_append_bit n true hn]
          change false :: incrementBits n.bits = _
          rw [ih]
          have heq : Nat.bit true n + 1 = Nat.bit false (n + 1) := by simp [Nat.bit_val]; omega
          rw [heq, Nat.bits_append_bit (n + 1) false (by intro h; omega)]

lemma incrementBits_ne_nil (w : Word) : incrementBits w ≠ [] := by
  cases w with
  | nil => decide
  | cons b w => cases b <;> simp [incrementBits]

lemma canonicalBits_tail (b : Bool) (w : Word) (h : canonicalBits (b :: w) = true) :
    canonicalBits w = true := by
  cases w <;> simpa [canonicalBits] using h

lemma bitsValue_pos_of_canonical {w : Word} (h : canonicalBits w = true) (hne : w ≠ []) :
    0 < bitsValue w := by
  induction w with
  | nil => exact (hne rfl).elim
  | cons b w ih =>
      cases w with
      | nil =>
          have hb : b = true := h
          subst b
          decide
      | cons c w =>
          have ht : 0 < bitsValue (c :: w) := ih (canonicalBits_tail b _ h) (by simp)
          cases b <;> simp only [bitsValue, List.foldr_cons, Nat.bit_val] at ht ⊢ <;> omega

lemma bitsValue_bits_of_canonical (w : Word) (h : canonicalBits w = true) :
    (bitsValue w).bits = w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
      have hw := canonicalBits_tail b w h
      change (Nat.bit b (bitsValue w)).bits = b :: w
      rw [Nat.bits_append_bit (bitsValue w) b]
      · rw [ih hw]
      · intro hn
        by_cases hz : w = []
        · subst w
          exact h
        · exact ((bitsValue_pos_of_canonical hw hz).ne' hn).elim

lemma canonicalBits_nat_bits (n : ℕ) : canonicalBits n.bits = true := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n hn ih =>
      rw [Nat.bits_append_bit n b hn]
      by_cases hz : n = 0
      · subst n
        exact hn rfl
      · have hnil : n.bits ≠ [] := by
          intro heq
          have hv := nat_bits_fold n
          rw [heq] at hv
          exact hz hv.symm
        cases hw : n.bits with
        | nil => exact (hnil hw).elim
        | cons c w => simpa [canonicalBits, hw] using ih

lemma canonicalBits_append_singleton (w : Word) (b : Bool) : canonicalBits (w ++ [b]) = b := by
  induction w with
  | nil => rfl
  | cons a w ih =>
      cases w with
      | nil => rfl
      | cons c w => exact ih

lemma canonicalBits_eq_reverse_headD (w : Word) : canonicalBits w = w.reverse.headD true := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w b ih => simp [canonicalBits_append_singleton]

lemma nat_bits_reverse_head (n : ℕ) : n.bits.reverse.headD true = true := by
  rw [← canonicalBits_eq_reverse_headD, canonicalBits_nat_bits]

end APSCounting893.Main
end CodecPart_1

section CodecPart_2

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
namespace APSCounting893.Main

lemma readUnary_code (k : ℕ) (rest : Word) :
    readUnary (List.replicate k true ++ false :: rest) = some (k, rest) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [List.replicate_succ, List.cons_append, readUnary, ih, Option.map_some]

lemma readUnary_inverse (w : Word) (k : ℕ) (rest : Word) (h : readUnary w = some (k, rest)) :
    w = List.replicate k true ++ false :: rest := by
  induction w generalizing k rest with
  | nil => simp [readUnary] at h
  | cons b w ih =>
      cases b with
      | false =>
          have heq : (0, w) = (k, rest) := by simpa [readUnary] using h
          cases heq
          rfl
      | true =>
          cases hw : readUnary w with
          | none => simp [readUnary, hw] at h
          | some p =>
              have heq : (p.1 + 1, p.2) = (k, rest) := by simpa [readUnary, hw] using h
              obtain ⟨hk, hr⟩ := Prod.mk.inj heq
              subst k
              rw [← hr, ih p.1 p.2 hw]
              simp [List.replicate_succ]

lemma decodeNat_code (n : ℕ) (rest : Word) : decodeNat (encodeNat n ++ rest) = some (n, rest) := by
  have hw : encodeNat n ++ rest = List.replicate n.bits.length true ++ false :: (n.bits ++ rest) := by
    simp [encodeNat, List.append_assoc]
  rw [hw]
  simp [decodeNat, readUnary_code, List.take_left, canonicalBits_nat_bits, bitsValue, nat_bits_fold]

lemma decodeNat_inverse (w : Word) (n : ℕ) (rest : Word) (h : decodeNat w = some (n, rest)) :
    w = encodeNat n ++ rest := by
  cases hu : readUnary w with
  | none => simp [decodeNat, hu] at h
  | some p =>
      have hw := readUnary_inverse w p.1 p.2 hu
      by_cases hlen : p.1 ≤ p.2.length
      · by_cases hc : canonicalBits (p.2.take p.1) = true
        · have heq : (bitsValue (p.2.take p.1), p.2.drop p.1) = (n, rest) := by
            simpa [decodeNat, hu, hlen, hc] using h
          obtain ⟨hn, hr⟩ := Prod.mk.inj heq
          have hb : n.bits = p.2.take p.1 := by rw [← hn]; exact bitsValue_bits_of_canonical _ hc
          have hk : n.bits.length = p.1 := by rw [hb, List.length_take, Nat.min_eq_left hlen]
          rw [hw]
          simp only [encodeNat, hk]
          rw [hb, ← hr]
          simp [List.append_assoc]
        · simp [decodeNat, hu, hlen, hc] at h
      · simp [decodeNat, hu, hlen] at h

lemma readUnary_none_iff (w : Word) : readUnary w = none ↔ w = List.replicate w.length true := by
  induction w with
  | nil => simp [readUnary]
  | cons b w ih =>
      cases b with
      | false => simp [readUnary, List.replicate_succ]
      | true => simpa [readUnary, List.replicate_succ] using ih

lemma readUnary_length (w : Word) (k : ℕ) (rest : Word) (h : readUnary w = some (k, rest)) :
    w.length = k + 1 + rest.length := by
  rw [readUnary_inverse w k rest h]
  simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

end APSCounting893.Main
end CodecPart_2
end Component_19

section Component_20
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace APSCounting893.Main

lemma decoderManyStep_idle {α : Type} (da : Word → Option (α × Word)) (input : ℕ × Word)
    (acc : List α) (rest : Word) (h : acc.length = input.1) :
    decoderManyStep da input (some (acc,rest)) = some (acc,rest) := by
  simp [decoderManyStep,h]

lemma decoderManyStep_steps {α : Type} (da : Word → Option (α × Word))
    (encode : α → Word)
    (hparse : ∀ a rest, da (encode a ++ rest) = some (a,rest))
    (hpos : ∀ a, 0 < (encode a).length)
    (xs acc : List α) (rest : Word) (limit : Word)
    (hlen : (xs.flatMap encode ++ rest).length ≤ limit.length) :
    (decoderManyStep da (acc.length+xs.length,limit))^[xs.length]
      (some (acc,xs.flatMap encode ++ rest)) = some (xs.reverse ++ acc,rest) := by
  induction xs generalizing acc with
  | nil => simp
  | cons a xs ih =>
    rw [List.length_cons,Function.iterate_succ_apply]
    have hne : acc.length ≠ acc.length+(a::xs).length := by simp
    have htake : ((a::xs).flatMap encode ++ rest).take limit.length =
        (a::xs).flatMap encode ++ rest := List.take_of_length_le hlen
    have hstep : decoderManyStep da (acc.length+(a::xs).length,limit)
        (some (acc,(a::xs).flatMap encode ++ rest)) =
        some (a::acc,xs.flatMap encode ++ rest) := by
      simp only [decoderManyStep,Option.elim_some,if_neg hne]
      rw [htake]
      simp [List.flatMap_cons,List.append_assoc,hparse]
    have hstep' := hstep
    simp only [List.length_cons] at hstep'
    rw [hstep']
    have hlen' : (xs.flatMap encode ++ rest).length ≤ limit.length := by
      simp only [List.flatMap_cons,List.length_append] at hlen ⊢
      omega
    have heq : acc.length+(xs.length+1)=(a::acc).length+xs.length := by simp; omega
    simp only [heq]
    rw [ih (a::acc) hlen']
    simp [List.reverse_cons,List.append_assoc]

lemma decoderMany_code {α : Type} (da : Word → Option (α × Word)) (encode : α → Word)
    (hparse : ∀ a rest, da (encode a ++ rest) = some (a,rest))
    (hpos : ∀ a, 0 < (encode a).length) (xs : List α) (rest : Word) :
    decoderMany da (xs.length,xs.flatMap encode ++ rest) = some (xs,rest) := by
  let w := xs.flatMap encode ++ rest
  have hxlen : xs.length ≤ w.length := by
    have hh : ∀ ys : List α, ys.length ≤ (ys.flatMap encode).length := by
      intro ys
      induction ys with
      | nil => simp
      | cons a ys ih =>
        have := hpos a
        simp only [List.length_cons,List.flatMap_cons,List.length_append]
        omega
    have := hh xs
    simp only [w,List.length_append]
    omega
  have hsteps := decoderManyStep_steps da encode hparse hpos xs [] rest w le_rfl
  simp only [List.length_nil,Nat.zero_add,List.append_nil] at hsteps
  have hidle := decoderManyStep_idle da (xs.length,w) xs.reverse rest (by simp)
  have hloop : decoderManyLoop da (xs.length,w)=some (xs.reverse,rest) := by
    unfold decoderManyLoop
    rw [show w.length=(w.length-xs.length)+xs.length by omega,Function.iterate_add_apply,hsteps]
    exact Function.iterate_fixed hidle _
  simp [decoderMany,w,hloop]

end APSCounting893.Main
end Component_20

section Component_21
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace APSCounting893.Main

lemma decoderManyStep_mapped_steps {α β : Type} (da : Word → Option (α × Word))
    (encode : β → Word) (value : β → α)
    (xs : List β)
    (hparse : ∀ a ∈ xs, ∀ rest, da (encode a ++ rest) = some (value a,rest))
    (hpos : ∀ a ∈ xs, 0 < (encode a).length) (acc : List α) (rest : Word) (limit : Word)
    (hlen : (xs.flatMap encode ++ rest).length ≤ limit.length) :
    (decoderManyStep da (acc.length+xs.length,limit))^[xs.length]
      (some (acc,xs.flatMap encode ++ rest)) = some (xs.reverse.map value ++ acc,rest) := by
  induction xs generalizing acc with
  | nil => simp
  | cons a xs ih =>
    rw [List.length_cons,Function.iterate_succ_apply]
    have hne : acc.length ≠ acc.length+(a::xs).length := by simp
    have htake : ((a::xs).flatMap encode ++ rest).take limit.length =
        (a::xs).flatMap encode ++ rest := List.take_of_length_le hlen
    have hstep : decoderManyStep da (acc.length+(a::xs).length,limit)
        (some (acc,(a::xs).flatMap encode ++ rest)) =
        some (value a::acc,xs.flatMap encode ++ rest) := by
      simp only [decoderManyStep,Option.elim_some,if_neg hne]
      rw [htake]
      simp [List.flatMap_cons,List.append_assoc,hparse a (by simp)]
    have hstep' := hstep
    simp only [List.length_cons] at hstep'
    rw [hstep']
    have hlen' : (xs.flatMap encode ++ rest).length ≤ limit.length := by
      simp only [List.flatMap_cons,List.length_append] at hlen ⊢
      omega
    have heq : acc.length+(xs.length+1)=(value a::acc).length+xs.length := by simp; omega
    simp only [heq]
    rw [ih (fun b hb => hparse b (by simp [hb])) (fun b hb => hpos b (by simp [hb])) (value a::acc) hlen']
    simp [List.reverse_cons,List.append_assoc]


lemma decoderMany_mapped_code {α β : Type} (da : Word → Option (α × Word))
    (encode : β → Word) (value : β → α) (xs : List β)
    (hparse : ∀ a ∈ xs, ∀ rest, da (encode a ++ rest) = some (value a,rest))
    (hpos : ∀ a ∈ xs, 0 < (encode a).length) (rest : Word) :
    decoderMany da (xs.length,xs.flatMap encode ++ rest) = some (xs.map value,rest) := by
  let w := xs.flatMap encode ++ rest
  have hh : ∀ (ys : List β), (∀ a ∈ ys, 0 < (encode a).length) →
      ys.length ≤ (ys.flatMap encode).length := by
    intro ys hy
    induction ys with
    | nil => simp
    | cons a ys ih =>
      have ha := hy a (by simp)
      have hi := ih (fun b hb => hy b (by simp [hb]))
      simp only [List.length_cons,List.flatMap_cons,List.length_append]
      omega
  have hxlen : xs.length ≤ w.length := by
    have := hh xs hpos
    simp only [w,List.length_append]
    omega
  have hsteps := decoderManyStep_mapped_steps da encode value xs hparse hpos [] rest w le_rfl
  simp only [List.length_nil,Nat.zero_add,List.append_nil] at hsteps
  have hidle := decoderManyStep_idle da (xs.length,w) (xs.reverse.map value) rest (by simp)
  have hloop : decoderManyLoop da (xs.length,w)=some (xs.reverse.map value,rest) := by
    unfold decoderManyLoop
    rw [show w.length=(w.length-xs.length)+xs.length by omega,Function.iterate_add_apply,hsteps]
    exact Function.iterate_fixed hidle _
  simp [decoderMany,w,hloop,List.map_reverse]

lemma decoderList_mapped_code {α β : Type} (da : Word → Option (α × Word))
    (encode : β → Word) (value : β → α) (xs : List β)
    (hparse : ∀ a ∈ xs, ∀ rest, da (encode a ++ rest) = some (value a,rest))
    (hpos : ∀ a ∈ xs, 0 < (encode a).length) (rest : Word) :
    decoderList da (encodeList encode xs ++ rest) = some (xs.map value,rest) := by
  simp only [decoderList,decoderBind,encodeList,List.append_assoc,decodeNat_code,Option.elim_some]
  exact decoderMany_mapped_code da encode value xs hparse hpos rest

end APSCounting893.Main
end Component_21

section Component_22
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def decodePrimePolynomialData := decoderPair decodeNat (decoderList decodeNat)
def decodePolynomialFactorData := decoderPair (decoderList decodeNat) (decoderList decodeNat)
def primePolynomialWordData (x:Word) : ℕ × List ℕ :=
  ((decodePrimePolynomialData x).getD ((0,[]),[])).1
def polynomialFactorWordData (w:Word) : List ℕ × List ℕ :=
  ((decodePolynomialFactorData w).getD (([],[]),[])).1
def finiteFieldFactorWordCheck (z:Word) : Bool :=
  let a:=primePolynomialWordData (unframe z)
  let b:=polynomialFactorWordData (dropFrame z)
  naturalMonicFactorCertificate (a.1,(a.2,b))
lemma native_finite_field_factor_word_check :
    ComputableTidilyInPolyTime finiteFieldFactorWordCheck encBits encBool := by
  have hList:=native_decoderList encNat decodeNat native_decodeNat
  have hF:=(native_decoderPair encNat (encList encNat) decodeNat
    (decoderList decodeNat) native_decodeNat hList).comp ComputableTidilyInPolyTime.unframe
  have hG:=(native_decoderPair (encList encNat) (encList encNat)
    (decoderList decodeNat) (decoderList decodeNat) hList hList).comp
      ComputableTidilyInPolyTime.dropFrame
  have hA:=(optionGetDWithInput hF (const ((0,[]),[]))).fst'
  have hB:=(optionGetDWithInput hG (const (([],[]),[]))).fst'
  exact natural_monic_factor_certificate_native.comp (hA.fst'.prod (hA.snd'.prod hB))
lemma prime_polynomial_word_data_code (p:ℕ) (cs:List ℕ) (rest:Word) :
    primePolynomialWordData (encodeNat p++encodeList encodeNat cs++rest)=(p,cs) := by
  have hCs:decoderList decodeNat (encodeList encodeNat cs++rest)=some (cs,rest) := by
    simpa using decoderList_mapped_code decodeNat encodeNat id cs
      (fun a _ rest=>decodeNat_code a rest)
      (fun a _=>by simp [encodeNat]) rest
  have hDec:decodePrimePolynomialData (encodeNat p++encodeList encodeNat cs++rest)=
      some ((p,cs),rest) := by
    apply decoderPair_success
    · simpa only [List.append_assoc] using decodeNat_code p (encodeList encodeNat cs++rest)
    · exact hCs
  simp only [primePolynomialWordData,hDec,Option.getD_some]
lemma polynomial_factor_word_data_code (g h:List ℕ) (rest:Word) :
    polynomialFactorWordData (encodeList encodeNat g++encodeList encodeNat h++rest)=(g,h) := by
  have hG:decoderList decodeNat (encodeList encodeNat g++(encodeList encodeNat h++rest))=
      some (g,encodeList encodeNat h++rest) := by
    simpa using decoderList_mapped_code decodeNat encodeNat id g
      (fun a _ rest=>decodeNat_code a rest)
      (fun a _=>by simp [encodeNat]) (encodeList encodeNat h++rest)
  have hH:decoderList decodeNat (encodeList encodeNat h++rest)=some (h,rest) := by
    simpa using decoderList_mapped_code decodeNat encodeNat id h
      (fun a _ rest=>decodeNat_code a rest)
      (fun a _=>by simp [encodeNat]) rest
  have hDec:decodePolynomialFactorData (encodeList encodeNat g++encodeList encodeNat h++rest)=
      some ((g,h),rest) := by
    apply decoderPair_success
    · simpa only [List.append_assoc] using hG
    · exact hH
  simp only [polynomialFactorWordData,hDec,Option.getD_some]
end APSCounting893.Main
end Component_22

section Component_23
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
lemma natural_polynomial_convolution_zero_of_large (g h:List ℕ) (k:ℕ)
    (hk:g.length+h.length≤k) : naturalPolynomialConvolution (g,(h,k))=0 := by
  unfold naturalPolynomialConvolution
  apply List.sum_eq_zero
  intro a ha
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  have hi':i<g.length := List.mem_range.mp hi
  have hGet:h.getD (k-i) 0=0 := List.getD_eq_default h 0 (by omega)
  by_cases hik : i ≤ k
  · simp only [hik,ite_true]
    change g.getD i 0 * h.getD (k-i) 0 = 0
    rw [hGet,mul_zero]
  · simp only [hik,ite_false]
lemma natural_polynomial_product_check_correct (p:ℕ) (f g h:List ℕ) :
    naturalPolynomialProductCheck (p,(f,(g,h)))=true ↔
      naturalCoefficientPolynomial (ZMod p) f=
        naturalCoefficientPolynomial (ZMod p) g*naturalCoefficientPolynomial (ZMod p) h := by
  simp only [naturalPolynomialProductCheck,List.all_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · intro hCheck
    apply Polynomial.ext
    intro k
    rw [natural_coefficient_polynomial_coeff,natural_polynomial_convolution_spec]
    by_cases hk:k<f.length+g.length+h.length
    · exact (ZMod.natCast_eq_natCast_iff' _ _ p).mpr (hCheck k hk)
    · have hF:f.getD k 0=0 := List.getD_eq_default f 0 (by omega)
      rw [hF,natural_polynomial_convolution_zero_of_large g h k (by omega)]
  · intro hPoly k hk
    have hCoeff:=congrArg (fun q:Polynomial (ZMod p)=>q.coeff k) hPoly
    rw [natural_coefficient_polynomial_coeff,natural_polynomial_convolution_spec] at hCoeff
    exact (ZMod.natCast_eq_natCast_iff' _ _ p).mp hCoeff
end APSCounting893.Main
end Component_23

section Component_24
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
lemma finite_field_coordinate_list_flat_length (cs : List ℕ) (L:ℕ)
    (hBits:∀a∈cs,a.bits.length≤L) :
    (cs.flatMap encodeNat).length≤cs.length*(2*L+1) := by
  induction cs with
  | nil=>simp
  | cons a cs ih=>
      have hA:=hBits a (by simp)
      have hTail:=ih (fun a ha=>hBits a (by simp [ha]))
      simp only [List.flatMap_cons,List.length_append,encodeNat,List.length_replicate,
        List.length_cons,List.length_nil] at *
      nlinarith
lemma finite_field_presentation_encoding_length (p:ℕ) (hp:p.Prime)
    (f:Polynomial (ZMod p)) (hf:Irreducible f) :
    ((CoefficientPresentation.finite p hp f hf).encode).length≤
      (f.natDegree+2)*(2*p.bits.length+3) := by
  letI : Fact p.Prime:=⟨hp⟩
  let cs : List ℕ := (List.range (f.natDegree+1)).map (fun i=>(f.coeff i).val)
  have hLength:cs.length=f.natDegree+1 := by simp [cs]
  have hBits : ∀a∈cs,a.bits.length≤p.bits.length := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    simpa only [←Nat.size_eq_bits_len] using
      Nat.size_le_size (Nat.le_of_lt (ZMod.val_lt (f.coeff i)))
  have hFlat := finite_field_coordinate_list_flat_length cs p.bits.length hBits
  have hSize : (f.natDegree+1).bits.length≤f.natDegree+1 := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr Nat.lt_two_pow_self
  change ([true]++encodeNat p++encodeList encodeNat cs).length≤_
  simp only [List.length_append,List.length_cons,List.length_nil,encodeList,encodeNat,
    List.length_replicate] at *
  rw [hLength] at *
  nlinarith
end APSCounting893.Main
end Component_24

section Component_25
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
lemma natural_monic_factor_certificate_sound (p:ℕ) (hp:p.Prime)
    (f:Polynomial (ZMod p)) (g h:List ℕ)
    (hCert:naturalMonicFactorCertificate
      (p,(primeFieldPolynomialCoefficients p f,(g,h)))=true) :
    ¬Irreducible f := by
  letI : Fact p.Prime:=⟨hp⟩
  have hParts : naturalPolynomialProductCheck
        (p,(primeFieldPolynomialCoefficients p f,(g,h)))=true ∧
      naturalMonicPositiveCheck g=true ∧ naturalMonicPositiveCheck h=true := by
    simpa only [naturalMonicFactorCertificate,Bool.and_eq_true] using hCert
  have hProduct := (natural_polynomial_product_check_correct p _ g h).mp hParts.1
  rw [prime_field_polynomial_coefficients_reconstruct p hp f] at hProduct
  obtain ⟨hG,hGD,hGP⟩:=natural_coefficient_polynomial_monic (R:=ZMod p) g hParts.2.1
  obtain ⟨hH,hHD,hHP⟩:=natural_coefficient_polynomial_monic (R:=ZMod p) h hParts.2.2
  intro hIrred
  have hMono:f.Monic := by rw [hProduct];exact hG.mul hH
  have hContra:=((hMono.irreducible_iff_natDegree).mp hIrred).2 _ _ hG hH hProduct.symm
  omega
lemma monic_polynomial_reducible_factors (p:ℕ) (hp:p.Prime)
    (f:Polynomial (ZMod p)) (hf:f.Monic) (hd:0 < f.natDegree) (hRed:¬Irreducible f) :
    ∃ g h:Polynomial (ZMod p), g.Monic ∧ h.Monic ∧
      0 < g.natDegree ∧ 0 < h.natDegree ∧ g*h=f ∧
      g.natDegree < f.natDegree ∧ h.natDegree < f.natDegree := by
  letI : Fact p.Prime:=⟨hp⟩
  have hfOne:f≠1 := by intro he;rw [he,Polynomial.natDegree_one] at hd;omega
  have hFail:¬∀ g h:Polynomial (ZMod p),g.Monic → h.Monic → g*h=f → 
      g.natDegree=0∨h.natDegree=0 := by
    intro h
    exact hRed ((hf.irreducible_iff_natDegree).mpr ⟨hfOne,h⟩)
  push_neg at hFail
  obtain ⟨g,h,hg,hh,hProd,hgD,hhD⟩:=hFail
  have hDegree:g.natDegree+h.natDegree=f.natDegree := by
    rw [←hProd,hg.natDegree_mul hh]
  exact ⟨g,h,hg,hh,by omega,by omega,hProd,by omega,by omega⟩
lemma prime_field_factor_list_encoded_length (p:ℕ) (hp:p.Prime)
    (f:Polynomial (ZMod p)) :
    (encodeList encodeNat (primeFieldPolynomialCoefficients p f)).length≤
      (f.natDegree+1)*(2*p.bits.length+3)+1 := by
  have hLength:(primeFieldPolynomialCoefficients p f).length=f.natDegree+1 := by
    simp [primeFieldPolynomialCoefficients]
  have hBits:∀a∈primeFieldPolynomialCoefficients p f,a.bits.length≤p.bits.length := by
    intro a ha
    have hBound:=prime_field_polynomial_coefficients_bounded p hp f a ha
    simpa only [←Nat.size_eq_bits_len] using Nat.size_le_size (Nat.le_of_lt hBound)
  have hFlat:=finite_field_coordinate_list_flat_length _ _ hBits
  have hSize:(f.natDegree+1).bits.length≤f.natDegree+1 := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr Nat.lt_two_pow_self
  simp only [encodeList,List.length_append,encodeNat,List.length_replicate,
    List.length_cons,List.length_nil] at *
  rw [hLength] at *
  nlinarith
lemma natural_monic_factor_certificate_complete (p:ℕ) (hp:p.Prime)
    (f:Polynomial (ZMod p)) (hf:f.Monic) (hd:0 < f.natDegree) (hRed:¬Irreducible f) :
    ∃ g h:List ℕ,
      g.length≤f.natDegree ∧ h.length≤f.natDegree ∧
      (∀a∈g,a < p) ∧ (∀a∈h,a < p) ∧
      (encodeList encodeNat g++encodeList encodeNat h).length≤
        2*(f.natDegree+1)*(2*p.bits.length+3)+2 ∧
      naturalMonicFactorCertificate (p,(primeFieldPolynomialCoefficients p f,(g,h)))=true := by
  obtain ⟨G,H,hG,hH,hGP,hHP,hProd,hGD,hHD⟩:=
    monic_polynomial_reducible_factors p hp f hf hd hRed
  let g:=primeFieldPolynomialCoefficients p G
  let h:=primeFieldPolynomialCoefficients p H
  have hg:g.length=G.natDegree+1 := by simp [g,primeFieldPolynomialCoefficients]
  have hh:h.length=H.natDegree+1 := by simp [h,primeFieldPolynomialCoefficients]
  have hGLen:=prime_field_factor_list_encoded_length p hp G
  have hHLen:=prime_field_factor_list_encoded_length p hp H
  have hLen:(encodeList encodeNat g++encodeList encodeNat h).length≤
      2*(f.natDegree+1)*(2*p.bits.length+3)+2 := by
    change (encodeList encodeNat (primeFieldPolynomialCoefficients p G)++
      encodeList encodeNat (primeFieldPolynomialCoefficients p H)).length≤_
    rw [List.length_append]
    have hA: (G.natDegree+1)*(2*p.bits.length+3)≤(f.natDegree+1)*(2*p.bits.length+3) :=
      Nat.mul_le_mul_right _ (by omega)
    have hB: (H.natDegree+1)*(2*p.bits.length+3)≤(f.natDegree+1)*(2*p.bits.length+3) :=
      Nat.mul_le_mul_right _ (by omega)
    calc
      _ ≤ ((f.natDegree+1)*(2*p.bits.length+3)+1)+
          ((f.natDegree+1)*(2*p.bits.length+3)+1) :=
        Nat.add_le_add (hGLen.trans (Nat.add_le_add_right hA 1))
          (hHLen.trans (Nat.add_le_add_right hB 1))
      _ = _ := by ring
  refine ⟨g,h,by omega,by omega,
    prime_field_polynomial_coefficients_bounded p hp G,
    prime_field_polynomial_coefficients_bounded p hp H,hLen,?_⟩
  have hCheck:naturalPolynomialProductCheck (p,(primeFieldPolynomialCoefficients p f,(g,h)))=true := by
    apply (natural_polynomial_product_check_correct _ _ _ _).mpr
    rw [prime_field_polynomial_coefficients_reconstruct p hp f]
    change f=naturalCoefficientPolynomial (ZMod p) (primeFieldPolynomialCoefficients p G)*
      naturalCoefficientPolynomial (ZMod p) (primeFieldPolynomialCoefficients p H)
    rw [prime_field_polynomial_coefficients_reconstruct p hp G,
      prime_field_polynomial_coefficients_reconstruct p hp H,hProd]
  simp only [naturalMonicFactorCertificate,hCheck,Bool.true_and,Bool.and_eq_true]
  exact ⟨prime_field_polynomial_coefficients_monic p hp G hG hGP,
    prime_field_polynomial_coefficients_monic p hp H hH hHP⟩
end APSCounting893.Main
end Component_25

section Component_26
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma encode_nat_list_length_ge (cs:List ℕ) :
    cs.length≤(encodeList encodeNat cs).length := by
  have hFlat:∀cs:List ℕ,cs.length≤(cs.flatMap encodeNat).length := by
    intro cs
    induction cs with
    | nil=>simp
    | cons a cs ih=>
      simp only [List.length_cons,List.flatMap_cons,List.length_append,encodeNat,
        List.length_replicate,List.length_nil] at *
      omega
  have hh:=hFlat cs
  simp only [encodeList,List.length_append]
  omega
lemma finite_field_factor_certificate_width_bound (m b l:ℕ) (hm:m≤l) (hb:b≤l) :
    2*m*(2*b+3)+2≤12*(l+1)^2 := by
  have hA:2*m≤2*(l+1) := by omega
  have hB:2*b+3≤3*(l+1) := by omega
  have hProd:=Nat.mul_le_mul hA hB
  nlinarith
lemma finite_field_factor_word_iff (p:ℕ) (hp:p.Prime)
    (f:Polynomial (ZMod p)) (hf:f.Monic) (hd:0 < f.natDegree) :
    ¬Irreducible f ↔ ∃w:Word,
      w.length=polyBound 12 2 (encodeNat p++
        encodeList encodeNat (primeFieldPolynomialCoefficients p f)).length ∧
      finiteFieldFactorWordCheck (pairWord
        (encodeNat p++encodeList encodeNat (primeFieldPolynomialCoefficients p f)) w)=true := by
  let x:=encodeNat p++encodeList encodeNat (primeFieldPolynomialCoefficients p f)
  have hData:primePolynomialWordData x=(p,primeFieldPolynomialCoefficients p f) := by
    simpa only [List.append_nil] using
      prime_polynomial_word_data_code p (primeFieldPolynomialCoefficients p f) []
  constructor
  · intro hRed
    obtain ⟨g,h,hg,hh,hgb,hhb,hLen,hCert⟩:=
      natural_monic_factor_certificate_complete p hp f hf hd hRed
    have hM:f.natDegree+1≤x.length := by
      have hCs:=encode_nat_list_length_ge (primeFieldPolynomialCoefficients p f)
      have hCsLen:(primeFieldPolynomialCoefficients p f).length=f.natDegree+1 := by
        simp [primeFieldPolynomialCoefficients]
      rw [hCsLen] at hCs
      dsimp only [x]
      rw [List.length_append]
      omega
    have hB:p.bits.length≤x.length := by
      dsimp only [x]
      simp only [List.length_append,encodeNat,List.length_replicate,List.length_cons,List.length_nil]
      omega
    have hWidth:(encodeList encodeNat g++encodeList encodeNat h).length≤polyBound 12 2 x.length :=
      hLen.trans (finite_field_factor_certificate_width_bound _ _ _ hM hB)
    let payload:=encodeList encodeNat g++encodeList encodeNat h
    let rest:=List.replicate (polyBound 12 2 x.length-payload.length) false
    let w:=payload++rest
    have hW:w.length=polyBound 12 2 x.length := by
      simp only [w,rest,List.length_append,List.length_replicate]
      change payload.length+(polyBound 12 2 x.length-payload.length)=_
      exact Nat.add_sub_of_le hWidth
    refine ⟨w,hW,?_⟩
    change finiteFieldFactorWordCheck (pairWord x w)=true
    simp only [finiteFieldFactorWordCheck,unframe_pairWord,dropFrame_pairWord,hData]
    have hFactor:polynomialFactorWordData w=(g,h) := by
      exact polynomial_factor_word_data_code g h rest
    rw [hFactor]
    exact hCert
  · rintro ⟨w,hw,hCheck⟩
    change finiteFieldFactorWordCheck (pairWord x w)=true at hCheck
    simp only [finiteFieldFactorWordCheck,unframe_pairWord,dropFrame_pairWord,hData] at hCheck
    exact natural_monic_factor_certificate_sound p hp f _ _ hCheck
end APSCounting893.Main
end Component_26

section Component_27

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
namespace APSCounting893.Main

noncomputable def haltMachine (b : Bool) : OracleMachine where
  states := 1
  alphabet := 0
  tapes := 4
  inputTape := 0
  randomTape := 1
  queryTape := 2
  outputTape := 3
  distinctTapes := by decide
  initial := 0
  transition := fun _ _ => .halt b

lemma haltMachine_answer_one (b : Bool) (A : Language) (x w : Word) :
    (machineRun (haltMachine b) A x w 1).answer = some b := rfl

lemma constant_inOracleP (A : Language) (b : Bool) : InOracleP A (fun _ => b = true) := by
  refine ⟨haltMachine b, 1, 0, ?_⟩
  intro x
  exact ⟨b, haltMachine_answer_one b A x [], Iff.rfl⟩

lemma constant_inOraclePP (A : Language) (b : Bool) : InOraclePP A (fun _ => b = true) := by
  refine ⟨haltMachine b, 1, 0, 0, 0, ?_, ?_⟩
  · intro x w hw
    rw [show polyBound 1 0 x.length = 1 by simp [polyBound], haltMachine_answer_one]
    rfl
  · intro x
    simp only [polyBound, pow_zero, mul_one, zero_mul, pow_zero, haltMachine_answer_one]
    cases b <;> simp

lemma constant_inCountingHierarchy (b : Bool) : InCountingHierarchy (fun _ => b = true) := by
  exact ⟨0, constant_inOracleP (fun _ => False) b⟩

lemma constant_atCHLevel (j : ℕ) (b : Bool) : AtCHLevel j (fun _ => b = true) := by
  induction j with
  | zero => exact constant_inOracleP _ b
  | succ j ih => exact ⟨fun _ => b = true, ih, constant_inOraclePP _ b⟩

lemma machineStep_halted (M : OracleMachine) (A : Language) (cfg : MachineConfig M)
    (h : cfg.answer.isSome) : machineStep M A cfg = cfg := by
  simp only [machineStep, if_pos h]

lemma machineRun_succ (M : OracleMachine) (A : Language) (x w : Word) (t : ℕ) :
    machineRun M A x w (t + 1) = machineStep M A (machineRun M A x w t) := by
  exact Function.iterate_succ_apply' _ _ _

lemma machineRun_halted_persistent (M : OracleMachine) (A : Language) (x w : Word)
    (t s : ℕ) (h : (machineRun M A x w t).answer.isSome) :
    machineRun M A x w (t + s) = machineRun M A x w t := by
  induction s with
  | zero => simp
  | succ s ih =>
      rw [Nat.add_succ]
      rw [machineRun_succ]
      rw [ih, machineStep_halted M A _ h]

end APSCounting893.Main
end Component_27

section Component_28

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

noncomputable def negateMachine (M : OracleMachine) : OracleMachine :=
  { M with transition := fun q symbols => match M.transition q symbols with
    | .step q write move => .step q write move
    | .query yes no => .query yes no
    | .halt b => .halt (!b) }

def negateConfig (M : OracleMachine) (cfg : MachineConfig M) : MachineConfig (negateMachine M) where
  state := cfg.state
  tapes := cfg.tapes
  answer := cfg.answer.map Bool.not

lemma negateMachine_step (M : OracleMachine) (A : Language) (cfg : MachineConfig M) :
    machineStep (negateMachine M) A (negateConfig M cfg) = negateConfig M (machineStep M A cfg) := by
  classical
  rcases cfg with ⟨q, tapes, answer⟩
  cases answer with
  | some b => rfl
  | none =>
      cases h : M.transition q (fun j => (tapes j).read (tapes j).head) with
      | step q' write move => simp [machineStep, negateMachine, negateConfig, h]
      | query yes no => simp [machineStep, negateMachine, negateConfig, h]
      | halt b => simp [machineStep, negateMachine, negateConfig, h]

lemma negateMachine_initial (M : OracleMachine) (x w : Word) :
    initialConfig (negateMachine M) x w = negateConfig M (initialConfig M x w) := rfl

lemma negateMachine_run (M : OracleMachine) (A : Language) (x w : Word) (t : ℕ) :
    machineRun (negateMachine M) A x w t = negateConfig M (machineRun M A x w t) := by
  induction t with
  | zero => exact negateMachine_initial M x w
  | succ t ih =>
      rw [machineRun_succ, machineRun_succ, ih, negateMachine_step]

lemma InOracleP.compl {A L : Language} (hL : InOracleP A L) : InOracleP A (fun x => ¬ L x) := by
  obtain ⟨M, c, d, hM⟩ := hL
  refine ⟨negateMachine M, c, d, ?_⟩
  intro x
  obtain ⟨b, hb, hbx⟩ := hM x
  refine ⟨!b, ?_, ?_⟩
  · rw [negateMachine_run]
    change (machineRun M A x [] (polyBound c d x.length)).answer.map Bool.not = some (!b)
    rw [hb]
    rfl
  · cases b <;> simp_all

lemma InOracleP.inOraclePP {A L : Language} (hL : InOracleP A L) : InOraclePP A L := by
  obtain ⟨M, c, d, hM⟩ := hL
  refine ⟨M, c, d, 0, 0, ?_, ?_⟩
  · intro x w hw
    have hw0 : w = [] := List.length_eq_zero_iff.mp (by simpa [polyBound] using hw)
    subst w
    obtain ⟨b, hb, _⟩ := hM x
    rw [hb]
    rfl
  · intro x
    obtain ⟨b, hb, hbx⟩ := hM x
    have hset : {w : Word | w.length = polyBound 0 0 x.length ∧
        (machineRun M A x w (polyBound c d x.length)).answer = some true} =
        if b then {[]} else ∅ := by
      ext w
      simp only [polyBound, zero_mul, List.length_eq_zero_iff, Set.mem_setOf_eq]
      by_cases hw : w = []
      · subst w
        dsimp [polyBound] at hb
        cases b <;> simp [hb]
      · simp [hw]
    rw [hset]
    cases b <;> simp_all [polyBound]

end APSCounting893.Main
end Component_28

section Component_29
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

def taggedOracle (A : Language) : Language
  | false::false::rest => A rest
  | false::true::rest => ¬ A rest
  | true::b::_ => b=true
  | _ => False

def taggedOracleProgram : StackProgram (Fin 7) 0 where
  initial:=0
  transition:=fun q =>
    if q=0 then .pop 0 1 2 6
    else if q=1 then .pop 0 3 4 6
    else if q=2 then .pop 0 6 5 6
    else if q=3 then .query 0 5 6
    else if q=4 then .query 0 6 5
    else .halt (decide (q=5))

lemma taggedOracleProgram_answer (A : Language) (x : Word) :
    (taggedOracleProgram.run A x [] 4).answer=
      some (@decide (taggedOracle A x) (Classical.propDecidable _)) := by
  classical
  cases x with
  | nil => simp [taggedOracle,taggedOracleProgram,StackProgram.run,StackProgram.step,
      StackProgram.initialConfig,Function.iterate_succ_apply']
  | cons b rest =>
    cases b with
    | false =>
      cases rest with
      | nil => simp [taggedOracle,taggedOracleProgram,StackProgram.run,StackProgram.step,
          StackProgram.initialConfig,Function.iterate_succ_apply']
      | cons mode rest =>
        cases mode <;> by_cases ha : A rest <;>
          simp [taggedOracle,taggedOracleProgram,StackProgram.run,StackProgram.step,
            StackProgram.initialConfig,Function.iterate_succ_apply',ha]
    | true =>
      cases rest with
      | nil => simp [taggedOracle,taggedOracleProgram,StackProgram.run,StackProgram.step,
          StackProgram.initialConfig,Function.iterate_succ_apply']
      | cons b rest => cases b <;>
          simp [taggedOracle,taggedOracleProgram,StackProgram.run,StackProgram.step,
            StackProgram.initialConfig,Function.iterate_succ_apply']

lemma taggedOracle_inOracleP (A : Language) : InOracleP A (taggedOracle A) := by
  apply stack_program_polynomial_simulation taggedOracleProgram A (taggedOracle A) 4 0
  intro x
  refine ⟨@decide (taggedOracle A x) (Classical.propDecidable _),?_,by simp⟩
  simpa only [polyBound,pow_zero,mul_one] using taggedOracleProgram_answer A x

lemma AtCHLevel.tagged {j : ℕ} {A : Language} (hA : AtCHLevel j A) :
    AtCHLevel (j+1) (taggedOracle A) := ⟨A,hA,(taggedOracle_inOracleP A).inOraclePP⟩

end APSCounting893.Main
end Component_29

section Component_30
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace APSCounting893.Main

lemma AtCHLevel.native_tagged_preimage {j : ℕ} {A : Language} (hA : AtCHLevel j A)
    (f : Word → Word)
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) :
    AtCHLevel (j+2) (fun x => taggedOracle A (f x)) := by
  exact ⟨taggedOracle A,hA.tagged,(native_polynomial_oracle_preimage f hf (taggedOracle A)).inOraclePP⟩

lemma AtCHLevel.native_tagged_majority {j : ℕ} {A : Language} (hA : AtCHLevel j A)
    (f : Word → Word)
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
    (a b : ℕ) :
    AtCHLevel (j+3) (fun x => 2^polyBound a b x.length <
      2*Set.ncard {w : Word | w.length=polyBound a b x.length ∧ taggedOracle A (f (pairWord x w))}) := by
  exact ⟨fun z => taggedOracle A (f z),hA.native_tagged_preimage f hf,
    bounded_majority_oracle_pp _ a b⟩

end APSCounting893.Main
end Component_30

section Component_31
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma InCountingHierarchy.native_preimage_general {A : Language} (hA : InCountingHierarchy A)
    (f : Word → Word) (hf : ComputableTidilyInPolyTime f encBits encBits) :
    InCountingHierarchy (fun x => A (f x)) := by
  obtain ⟨j,hj⟩ := hA
  have h := hj.native_tagged_preimage (fun x => [false,false]++f x)
    (bitsAppend (const [false,false]) hf).computableInPolyTime
  have he : (fun x => taggedOracle A ([false,false]++f x)) = (fun x => A (f x)) := by
    funext x
    rfl
  rw [he] at h
  exact ⟨_,h⟩

lemma InCountingHierarchy.complement_general {A : Language} (hA : InCountingHierarchy A) :
    InCountingHierarchy (fun x => ¬ A x) := by
  obtain ⟨j,hj⟩ := hA
  have h := hj.native_tagged_preimage (fun x : Word => [false,true]++x)
    (bitsAppend (const [false,true]) (id' (encIn:=encBits))).computableInPolyTime
  have he : (fun x => taggedOracle A ([false,true]++x)) = (fun x => ¬ A x) := by
    funext x
    rfl
  rw [he] at h
  exact ⟨_,h⟩

lemma InCountingHierarchy.union_general {A B : Language}
    (hA : InCountingHierarchy A) (hB : InCountingHierarchy B) :
    InCountingHierarchy (fun x => A x ∨ B x) := by
  have h := (counting_hierarchy_intersection _ _
    hA.complement_general hB.complement_general).complement_general
  have he : (fun x => ¬ (¬ A x ∧ ¬ B x)) = (fun x => A x ∨ B x) := by
    funext x
    apply propext
    tauto
  rw [he] at h
  exact h

lemma native_bool_language_in_ch (f : Word → Bool)
    (hf : ComputableTidilyInPolyTime f encBits encBool) :
    InCountingHierarchy (fun x => f x = true) := by
  have hFalse : AtCHLevel 0 (fun _ : Word => False) := by
    simpa only [Bool.false_eq_true] using constant_atCHLevel 0 false
  have h := hFalse.native_tagged_preimage (fun x => [true,f x])
    (bitsCons (const true) (bitsCons hf (const []))).computableInPolyTime
  have he : (fun x => taggedOracle (fun _ => False) [true,f x]) =
      (fun x => f x = true) := by
    funext x
    rfl
  rw [he] at h
  exact ⟨_,h⟩

end APSCounting893.Main
end Component_31

section Component_32
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace APSCounting893.Main

lemma AtCHLevel.native_tagged_exists {j : ℕ} {A : Language} (hA : AtCHLevel j A)
    (f : Word → Word)
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
    (a b : ℕ) (ha : 0 < a) :
    AtCHLevel (j+3) (fun x => ∃ w : Word,w.length=polyBound a b x.length ∧
      taggedOracle A (f (pairWord x w))) := by
  have hp := hA.native_tagged_preimage f hf
  exact ⟨_,hp,(bounded_quantification_oracle_pp _ a b ha).1⟩

lemma AtCHLevel.native_tagged_forall {j : ℕ} {A : Language} (hA : AtCHLevel j A)
    (f : Word → Word)
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
    (a b : ℕ) (ha : 0 < a) :
    AtCHLevel (j+3) (fun x => ∀ w : Word,w.length=polyBound a b x.length →
      taggedOracle A (f (pairWord x w))) := by
  have hp := hA.native_tagged_preimage f hf
  exact ⟨_,hp,(bounded_quantification_oracle_pp _ a b ha).2⟩

end APSCounting893.Main
end Component_32

section Component_33
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma prime_polynomial_irreducibility_in_ch_proof :
    ∃L:Language,InCountingHierarchy L ∧
      ∀ (p:ℕ) (hp:p.Prime) (f:Polynomial (ZMod p)),
        f.Monic → 0 < f.natDegree →
        (L (encodeNat p++encodeList encodeNat
          ((List.range (f.natDegree+1)).map (fun i=>(f.coeff i).val))) ↔ Irreducible f) := by
  obtain ⟨j,hj⟩:=native_bool_language_in_ch finiteFieldFactorWordCheck
    native_finite_field_factor_word_check
  have hExists:=hj.native_tagged_exists (fun z:Word=>[false,false]++z)
    (bitsAppend (const [false,false]) (id' (encIn:=encBits))).computableInPolyTime
    12 2 (by decide)
  let A:Language:=fun x=>∃w:Word,w.length=polyBound 12 2 x.length ∧
    finiteFieldFactorWordCheck (pairWord x w)=true
  have hA:InCountingHierarchy A := by
    exact ⟨_,hExists⟩
  refine ⟨fun x=>¬A x,hA.complement_general,?_⟩
  intro p hp f hf hd
  have hEq:=finite_field_factor_word_iff p hp f hf hd
  exact (not_congr hEq.symm).trans Classical.not_not
end APSCounting893.Main
end Component_33

open APSCounting893.Main
open Turing.MultiTapeTM
set_option maxHeartbeats 100000
theorem solution :
    ∃L:Language,InCountingHierarchy L ∧
      ∀ (p:ℕ) (hp:p.Prime) (f:Polynomial (ZMod p)),
        f.Monic → 0 < f.natDegree →
        (L (encodeNat p++encodeList encodeNat
          ((List.range (f.natDegree+1)).map (fun i=>(f.coeff i).val))) ↔ Irreducible f) := by
  exact prime_polynomial_irreducibility_in_ch_proof


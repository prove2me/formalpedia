-- Prove2me | solution 1 for APSCounting893.Main.indexed_shifted_kronecker_polynomial_evaluation_with_retained_oracle
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T01:04:58.928767+00:00
-- url     : https://prove2.me/submissions/fd86da9f-648d-4154-92eb-ec773debc037

import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Theorems.hex_fc.hex_18.Thm_APSCounting893_Main_indexed_shifted_kronecker_point_powers_with_retained_oracle
import Theorems.hex_c4.hex_56.Thm_APSCounting893_Main_uniform_finite_box_polynomial_evaluation
import Theorems.hex_08.hex_29.Thm_APSCounting893_Main_uniform_rational_formula_with_retained_oracle
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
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
end Component_0

section Component_1
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def formulaNodeCode (x : Word) (path : List ℕ) : Word := encPair encBits (encList encNat) (x,path)
lemma native_formulaNodeCode : ComputableTidilyInPolyTime (fun p : Word × List ℕ=>formulaNodeCode p.1 p.2) (encPair encBits (encList encNat)) encBits := encode (encPair encBits (encList encNat))
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
set_option maxRecDepth 4096
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma polynomial_evaluation_dictionary
    (F : Word → ℕ) (n B : Word → ℕ)
    (mag sign den : Word × Word → Word) (j c d : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ z,(F z).bits.length ≤ 2^polyBound c d z.length)
    (hDen : ∀ x i,0 < F (den (x,i)))
    (hMag : ComputableTidilyInPolyTime mag (encPair encBits encBits) encBits)
    (hSign : ComputableTidilyInPolyTime sign (encPair encBits encBits) encBits)
    (hDenQuery : ComputableTidilyInPolyTime den (encPair encBits encBits) encBits)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hB : ComputableTidilyInPolyTime B encBits encNat) :
    ∃ (G : Word → ℕ) (C E : ℕ),
      AtCHLevel (j+13321) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C E z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 5 true++x)=F x) ∧
      ∀ (x : Word) (p : MvPolynomial (Fin (n x)) ℚ) (z : Fin (n x) → ℚ),
        n x ≤ x.length →
        (∀ e ∈ p.support,∀ i,e i < B x) →
        (∀ t : Fin (B x^n x),
          (if (F (sign (x,false::t.val.bits))).testBit 0 then
            -(F (mag (x,false::t.val.bits)) : ℚ) else (F (mag (x,false::t.val.bits)) : ℚ))/
            (F (den (x,false::t.val.bits)) : ℚ)=
              p.coeff (Finsupp.equivFunOnFinite.symm (fun i=>t.val/B x^i.val%B x))) →
        (∀ i : Fin (n x),
          (if (F (sign (x,true::i.val.bits))).testBit 0 then
            -(F (mag (x,true::i.val.bits)) : ℚ) else (F (mag (x,true::i.val.bits)) : ℚ))/
            (F (den (x,true::i.val.bits)) : ℚ)=z i) →
        rationalNodeValue G (formulaNodeCode x [])=MvPolynomial.eval z p := by
  obtain ⟨f,hUniform,hDepth,hEval⟩:=uniform_finite_box_polynomial_evaluation n B hn hB
  obtain ⟨G,C,E,hG,hGHeight,hGPositive,hCarry,hValue⟩:=
    uniform_rational_formula_with_retained_oracle F f mag sign den 3 j c d hBits hHeight hDen
      hMag hSign hDenQuery hUniform hDepth
  refine ⟨G,C,E,?_,hGHeight,hGPositive,?_,?_⟩
  · have hLevel : j+4+4439*3=j+13321 := by omega
    rw [hLevel] at hG
    exact hG
  · intro x
    exact hCarry x
  · intro x p z hN hSupport hCoeff hPoint
    have hv:=hValue x
    change rationalNodeValue G (formulaNodeCode x [])=_ at hv
    rw [hv]
    exact hEval x p z _ hN hSupport hCoeff hPoint
end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
set_option maxRecDepth 4096
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def indexedShiftedEvaluationField (field : Word → Word) (coeff : Word × ℕ → Word)
    (p : Word × Word) : Word :=
  if p.2.headD false then
    field (formulaNodeCode (frame p.1++(ofBits p.2.tail).bits) [])
  else List.replicate 7 true++coeff (p.1,ofBits p.2.tail)
lemma native_indexedShiftedEvaluationField (field : Word → Word) (coeff : Word × ℕ → Word)
    (hField : ComputableTidilyInPolyTime field encBits encBits)
    (hCoeff : ComputableTidilyInPolyTime coeff (encPair encBits encNat) encBits) :
    ComputableTidilyInPolyTime (indexedShiftedEvaluationField field coeff) (encPair encBits encBits) encBits := by
  have hx:=fst encBits encBits
  have hi:=snd encBits encBits
  have ht:=bitsToNat.comp (bitsTail.comp hi)
  have hWord:=bitsAppend ((bitsFrame encBits).comp hx) (natBits.comp ht)
  have hNode:=native_formulaNodeCode.comp (hWord.prod (const (encMid:=encList encNat) []))
  exact ((headD (encA:=encBool) (encL:=encBits) false).comp hi).cond
    (hField.comp hNode) (bitsAppend (const [true,true,true,true,true,true,true])
      (hCoeff.comp (hx.prod ht)))
lemma indexed_shifted_kronecker_polynomial_evaluation_with_retained_oracle_proof
    (F : Word → ℕ) (n B a : Word → ℕ) (index : Word × ℕ → ℕ)
    (coeffMag coeffSign coeffDen rootMag rootSign rootDen : Word × ℕ → Word)
    (j c d : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ z,(F z).bits.length ≤ 2^polyBound c d z.length)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (ha : ComputableTidilyInPolyTime a encBits encNat)
    (hIndex : ComputableTidilyInPolyTime index (encPair encBits encNat) encNat)
    (hCoeffMag : ComputableTidilyInPolyTime coeffMag (encPair encBits encNat) encBits)
    (hCoeffSign : ComputableTidilyInPolyTime coeffSign (encPair encBits encNat) encBits)
    (hCoeffDen : ComputableTidilyInPolyTime coeffDen (encPair encBits encNat) encBits)
    (hRootMag : ComputableTidilyInPolyTime rootMag (encPair encBits encNat) encBits)
    (hRootSign : ComputableTidilyInPolyTime rootSign (encPair encBits encNat) encBits)
    (hRootDen : ComputableTidilyInPolyTime rootDen (encPair encBits encNat) encBits)
    (hCoeffPositive : ∀ x i,0 < F (coeffDen (x,i)))
    (hRootPositive : ∀ x i,0 < F (rootDen (x,i))) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+22209) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 12 true++x)=F x) ∧
      ∀ (x : Word) (p : MvPolynomial (Fin (n x)) ℚ),
        n x ≤ x.length →
        (∀ e∈p.support,∀ i,e i < B x) →
        (∀ t : Fin ((B x)^(n x)),
          (if (F (coeffSign (x,t.val))).testBit 0 then -(F (coeffMag (x,t.val)) : ℚ)
            else (F (coeffMag (x,t.val)) : ℚ))/(F (coeffDen (x,t.val)) : ℚ)=
          p.coeff (Finsupp.equivFunOnFinite.symm (fun i=>t.val/(B x)^i.val%B x))) →
        (∀ i : Fin (n x),index (x,i.val) ≤ x.length) →
        rationalNodeValue G (formulaNodeCode x [])=
          MvPolynomial.eval (fun i : Fin (n x)=>
            (a x : ℚ)^((B x)^index (x,i.val))+
            (if (F (rootSign (x,i.val))).testBit 0 then -(F (rootMag (x,i.val)) : ℚ)
              else (F (rootMag (x,i.val)) : ℚ))/(F (rootDen (x,i.val)) : ℚ)) p := by
  obtain ⟨J,cj,dj,hJ,hJHeight,hJPos,hCarry,hPoints⟩:=
    indexed_shifted_kronecker_point_powers_with_retained_oracle F B a index rootMag rootSign rootDen
      j c d hBits hHeight hB ha hIndex hRootMag hRootSign hRootDen hRootPositive
  let mag:=indexedShiftedEvaluationField rationalNodeMagnitude coeffMag
  let sign:=indexedShiftedEvaluationField rationalNodeSign coeffSign
  let den:=indexedShiftedEvaluationField rationalNodeDenominator coeffDen
  have hm:=native_indexedShiftedEvaluationField rationalNodeMagnitude coeffMag native_rationalNodeMagnitude hCoeffMag
  have hs:=native_indexedShiftedEvaluationField rationalNodeSign coeffSign native_rationalNodeSign hCoeffSign
  have hd:=native_indexedShiftedEvaluationField rationalNodeDenominator coeffDen native_rationalNodeDenominator hCoeffDen
  have hDen : ∀ x i,0 < J (den (x,i)) := by
    intro x i
    dsimp only [den,indexedShiftedEvaluationField]
    split_ifs
    · exact hJPos _
    · rw [hCarry]
      exact hCoeffPositive _ _
  obtain ⟨G,C,D,hG,hGHeight,hGPos,hGCarry,hValue⟩:=
    polynomial_evaluation_dictionary J n B mag sign den (j+8888) cj dj
      hJ hJHeight hDen hm hs hd hn hB
  refine ⟨G,C,D,?_,hGHeight,hGPos,?_,?_⟩
  · have hLevel : j+8888+13321=j+22209:=by omega
    rw [hLevel] at hG
    exact hG
  · intro x
    exact (hGCarry (List.replicate 7 true++x)).trans (hCarry x)
  · intro x p hLen hSupport hCoeffs hCoordinates
    apply hValue x p _ hLen hSupport
    · intro t
      simpa only [mag,sign,den,indexedShiftedEvaluationField,List.headD_cons,List.tail_cons,
        Bool.false_eq_true,ite_false,ofBits,Nat.foldr_bit_bits,hCarry] using hCoeffs t
    · intro i
      let w:=frame x++i.val.bits
      have hBound : index (unframe w,ofBits (dropFrame w)) ≤ (unframe w).length := by
        simp only [w,unframe_frame_append,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]
        exact hCoordinates i
      have h:=hPoints w hBound
      simp only [w,unframe_frame_append,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits] at h
      simpa only [mag,sign,den,indexedShiftedEvaluationField,List.headD_cons,List.tail_cons,
        ite_true,ofBits,Nat.foldr_bit_bits,rationalNodeValue,formulaNodeCode] using h
end APSCounting893.Main
end Component_3

open APSCounting893.Main
open Turing.MultiTapeTM
theorem solution
    (F : Word → ℕ) (n B a : Word → ℕ) (index : Word × ℕ → ℕ)
    (coeffMag coeffSign coeffDen rootMag rootSign rootDen : Word × ℕ → Word)
    (j c d : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ z,(F z).bits.length ≤ 2^polyBound c d z.length)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (ha : ComputableTidilyInPolyTime a encBits encNat)
    (hIndex : ComputableTidilyInPolyTime index (encPair encBits encNat) encNat)
    (hCoeffMag : ComputableTidilyInPolyTime coeffMag (encPair encBits encNat) encBits)
    (hCoeffSign : ComputableTidilyInPolyTime coeffSign (encPair encBits encNat) encBits)
    (hCoeffDen : ComputableTidilyInPolyTime coeffDen (encPair encBits encNat) encBits)
    (hRootMag : ComputableTidilyInPolyTime rootMag (encPair encBits encNat) encBits)
    (hRootSign : ComputableTidilyInPolyTime rootSign (encPair encBits encNat) encBits)
    (hRootDen : ComputableTidilyInPolyTime rootDen (encPair encBits encNat) encBits)
    (hCoeffPositive : ∀ x i,0 < F (coeffDen (x,i)))
    (hRootPositive : ∀ x i,0 < F (rootDen (x,i))) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+22209) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 12 true++x)=F x) ∧
      ∀ (x : Word) (p : MvPolynomial (Fin (n x)) ℚ),
        n x ≤ x.length →
        (∀ e∈p.support,∀ i,e i < B x) →
        (∀ t : Fin ((B x)^(n x)),
          (if (F (coeffSign (x,t.val))).testBit 0 then -(F (coeffMag (x,t.val)) : ℚ)
            else (F (coeffMag (x,t.val)) : ℚ))/(F (coeffDen (x,t.val)) : ℚ)=
          p.coeff (Finsupp.equivFunOnFinite.symm (fun i=>t.val/(B x)^i.val%B x))) →
        (∀ i : Fin (n x),index (x,i.val) ≤ x.length) →
        rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=
          MvPolynomial.eval (fun i : Fin (n x)=>
            (a x : ℚ)^((B x)^index (x,i.val))+
            (if (F (rootSign (x,i.val))).testBit 0 then -(F (rootMag (x,i.val)) : ℚ)
              else (F (rootMag (x,i.val)) : ℚ))/(F (rootDen (x,i.val)) : ℚ)) p := by
  exact indexed_shifted_kronecker_polynomial_evaluation_with_retained_oracle_proof F n B a index coeffMag coeffSign coeffDen rootMag rootSign rootDen j c d hBits hHeight hn hB ha hIndex hCoeffMag hCoeffSign hCoeffDen hRootMag hRootSign hRootDen hCoeffPositive hRootPositive

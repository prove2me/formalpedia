-- Prove2me | solution 1 for APSCounting893.Main.generator_sampled_input_grid_values
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T09:01:08.488375+00:00
-- url     : https://prove2.me/submissions/a6849a33-f3d0-4891-a529-b9600ab8719b

import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_a0.hex_0c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_BinaryDiv
import Mathlib.Algebra.BigOperators.Fin
import Theorems.hex_3d.hex_ba.Thm_APSCounting893_Main_generator_sampled_circuit_coefficient_nodes
import Theorems.hex_f8.hex_7d.Thm_APSCounting893_Main_kronecker_polynomial_evaluation_with_retained_oracle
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
    by_cases hq : q.2.2≤q.1.length
    · simp only [Function.comp_apply,hq,ite_true,min_eq_left hq]
    · simp only [Function.comp_apply,hq,ite_false,min_eq_right (by omega : q.1.length≤q.2.2)]
  have he := binary_to_unary_bounded hclamp' hlen (fun q=>Nat.min_le_right _ _)
  exact (binary_pow' hi.snd'.fst' he).of_enc_eq (fun _=>rfl)
lemma boundedKroneckerPower_of_le (x : Word) (B i : ℕ) (hi : i≤x.length) :
    boundedKroneckerPower (x,(B,i))=B^i := by simp only [boundedKroneckerPower,min_eq_left hi]
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def boundedBoxDigitList (n B t : Word → ℕ) (x : Word) : List ℕ:=
  (List.range (min (n x) x.length)).map
    (fun i=>t x/boundedKroneckerPower (x,(B x,i))%B x)
lemma native_boundedBoxDigitList (n B t : Word → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (ht : ComputableTidilyInPolyTime t encBits encNat) :
    ComputableTidilyInPolyTime (boundedBoxDigitList n B t) encBits (encList encNat) := by
  have hLength:=unary_to_binary.comp length_bits
  have hClamp : ComputableTidilyInPolyTime (fun x=>min (n x) x.length) encBits encNat:=by
    apply (ite_decide (binary_le' hn hLength) hn hLength).of_enc_eq
    intro x
    by_cases hx : n x ≤ x.length
    · simp only [Function.comp_apply,if_pos hx,min_eq_left hx]
    · simp only [Function.comp_apply,if_neg hx,min_eq_right (by omega : x.length ≤ n x)]
  have hUnary:=binary_to_unary_bounded hClamp length_bits (fun x=>Nat.min_le_right _ _)
  have hx:=fst encBits encNat
  have hi:=snd encBits encNat
  have hDigit:=binary_mod' (binary_div' (ht.comp hx)
    (native_boundedKroneckerPower.comp (hx.prod ((hB.comp hx).prod hi)))) (hB.comp hx)
  exact mapWithInput (native_bounded_sum_range.comp hUnary) hDigit
lemma boundedBoxDigitList_correct (n B t : Word → ℕ) (x : Word) (hn : n x ≤ x.length) :
    boundedBoxDigitList n B t x=List.ofFn (fun i : Fin (n x)=>t x/(B x)^i.val%B x) := by
  unfold boundedBoxDigitList
  rw [min_eq_left hn]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.length_map,List.length_range] at hi
    simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
    rw [boundedKroneckerPower_of_le x (B x) i (by omega)]
end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_encodeNat : ComputableTidilyInPolyTime encodeNat encNat encBits := by
  have hbits := natBits
  have hprefix := (bitsReplicate true).comp (length_bits.comp hbits)
  have hh := bitsAppend hprefix (bitsAppend (const [false]) hbits)
  apply hh.of_enc_eq
  intro n
  simp [encodeNat,Function.comp_def,List.append_assoc]

lemma native_encodeList {α : Type} (encA : α ↪ Word) (f : α → Word)
    (hf : ComputableTidilyInPolyTime f encA encBits) :
    ComputableTidilyInPolyTime (encodeList f) (encList encA) encBits := by
  have hcount := native_encodeNat.comp (unary_to_binary.comp (length_list encA))
  have hwords := map hf
  have hflat := bitsFlatten hwords
  have hh := bitsAppend hcount hflat
  apply hh.of_enc_eq
  intro xs
  simp only [encodeList,Function.comp_def,List.flatMap_def]

end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
abbrev CircuitCoefficientSourceQuery:=Word × (ℕ × ℕ)
def coefficientSourceWorkWord (q : CircuitCoefficientSourceQuery) : Word:=
  frame (frame q.1++q.2.1.bits)++q.2.2.bits
def coefficientSourceRoot (w : Word) : Word:=unframe (unframe w)
def coefficientSourceRow (w : Word) : ℕ:=ofBits (dropFrame (unframe w))
def coefficientSourceIndex (w : Word) : ℕ:=ofBits (dropFrame w)
lemma native_coefficientSourceWorkWord : ComputableTidilyInPolyTime coefficientSourceWorkWord
    (encPair encBits (encPair encNat encNat)) encBits := by
  have hq:=id' (encIn:=encPair encBits (encPair encNat encNat))
  have hFirst:=bitsAppend ((bitsFrame encBits).comp hq.fst') (natBits.comp hq.snd'.fst')
  exact bitsAppend ((bitsFrame encBits).comp hFirst) (natBits.comp hq.snd'.snd')
lemma native_coefficientSourceRoot : ComputableTidilyInPolyTime coefficientSourceRoot encBits encBits:=
  ComputableTidilyInPolyTime.unframe.comp ComputableTidilyInPolyTime.unframe
lemma native_coefficientSourceRow : ComputableTidilyInPolyTime coefficientSourceRow encBits encNat:=
  bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp ComputableTidilyInPolyTime.unframe)
lemma native_coefficientSourceIndex : ComputableTidilyInPolyTime coefficientSourceIndex encBits encNat:=
  bitsToNat.comp ComputableTidilyInPolyTime.dropFrame

lemma native_circuit_coefficient_source (n B : Word → ℕ) (code : Word → Word)
    (wire : Word × ℕ → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (hCode : ComputableTidilyInPolyTime code encBits encBits)
    (hWire : ComputableTidilyInPolyTime wire (encPair encBits encNat) encNat) :
    ∃ source : CircuitCoefficientSourceQuery → Word,
      ComputableTidilyInPolyTime source (encPair encBits (encPair encNat encNat)) encBits ∧
      ∀ (x : Word) (k t : ℕ),n x ≤ x.length →
        source (x,(k,t))=frame (code x++(wire (x,k)).bits)++
          encodeList encodeNat (List.ofFn (fun i : Fin (n x)=>t/(B x)^i.val%B x)) := by
  let nw : Word → ℕ:=fun w=>n (coefficientSourceRoot w)
  let Bw : Word → ℕ:=fun w=>B (coefficientSourceRoot w)
  let values : Word → List ℕ:=boundedBoxDigitList nw Bw coefficientSourceIndex
  let output : Word → Word:=fun w=>
    frame (code (coefficientSourceRoot w)++(wire (coefficientSourceRoot w,coefficientSourceRow w)).bits)++
      encodeList encodeNat (values w)
  have hValues : ComputableTidilyInPolyTime values encBits (encList encNat):=
    native_boundedBoxDigitList nw Bw coefficientSourceIndex
      (hn.comp native_coefficientSourceRoot) (hB.comp native_coefficientSourceRoot) native_coefficientSourceIndex
  have hOutput : ComputableTidilyInPolyTime output encBits encBits:=
    bitsAppend ((bitsFrame encBits).comp (bitsAppend (hCode.comp native_coefficientSourceRoot)
      (natBits.comp (hWire.comp (native_coefficientSourceRoot.prod native_coefficientSourceRow)))))
      ((native_encodeList encNat encodeNat native_encodeNat).comp hValues)
  refine ⟨fun q=>output (coefficientSourceWorkWord q),hOutput.comp native_coefficientSourceWorkWord,?_⟩
  intro x k t hLength
  let w:=coefficientSourceWorkWord (x,(k,t))
  have hRoot : coefficientSourceRoot w=x:=by
    simp only [w,coefficientSourceWorkWord,coefficientSourceRoot,unframe_frame_append]
  have hRow : coefficientSourceRow w=k:=by
    simp only [w,coefficientSourceWorkWord,coefficientSourceRow,unframe_frame_append,
      dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]
  have hIndex : coefficientSourceIndex w=t:=by
    simp only [w,coefficientSourceWorkWord,coefficientSourceIndex,dropFrame_frame_append,
      ofBits,Nat.foldr_bit_bits]
  have hWorkLength : x.length ≤ w.length:=by
    simp only [w,coefficientSourceWorkWord,List.length_append,length_frame]
    omega
  have hDigits:=boundedBoxDigitList_correct nw Bw coefficientSourceIndex w (by
    change n (coefficientSourceRoot w) ≤ w.length
    rw [hRoot]
    exact hLength.trans hWorkLength)
  have hValuesCorrect : values w=List.ofFn (fun i : Fin (n x)=>t/(B x)^i.val%B x) := by
    dsimp only [nw,Bw] at hDigits
    rw [hRoot,hIndex] at hDigits
    exact hDigits
  change output w=_
  dsimp only [output]
  rw [hRoot,hRow,hValuesCorrect]
end APSCounting893.Main
end Component_4

section Component_5
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def formulaNodeCode (x : Word) (path : List ℕ) : Word := encPair encBits (encList encNat) (x,path)
lemma native_formulaNodeCode :
    ComputableTidilyInPolyTime (fun p : Word × List ℕ => formulaNodeCode p.1 p.2)
      (encPair encBits (encList encNat)) encBits := encode (encPair encBits (encList encNat))
end APSCounting893.Main
end Component_5

section Component_6
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def generatorGridRoot (w : Word) : Word := unframe (coefficientSourceRoot w)
def generatorGridPoint (w : Word) : ℕ := ofBits (dropFrame (coefficientSourceRoot w))+1
def generatorGridCoefficientQuery (source : Word × (ℕ × (ℕ × ℕ)) → Word)
    (q : Word × ℕ) : Word :=
  source (generatorGridRoot q.1,(coefficientSourceRow q.1,(coefficientSourceIndex q.1,q.2)))
def generatorGridSource (q : Word × (ℕ × ℕ)) : Word :=
  formulaNodeCode (coefficientSourceWorkWord q) []
lemma native_generator_grid_root : ComputableTidilyInPolyTime generatorGridRoot encBits encBits :=
  ComputableTidilyInPolyTime.unframe.comp native_coefficientSourceRoot
lemma native_generator_grid_point : ComputableTidilyInPolyTime generatorGridPoint encBits encNat :=
  binary_add' (bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp native_coefficientSourceRoot)) (const 1)
lemma native_generator_grid_coefficient_query (source : Word × (ℕ × (ℕ × ℕ)) → Word)
    (hSource : ComputableTidilyInPolyTime source
      (encPair encBits (encPair encNat (encPair encNat encNat))) encBits) :
    ComputableTidilyInPolyTime (generatorGridCoefficientQuery source) (encPair encBits encNat) encBits := by
  have hx := fst encBits encNat
  exact hSource.comp ((native_generator_grid_root.comp hx).prod
    ((native_coefficientSourceRow.comp hx).prod ((native_coefficientSourceIndex.comp hx).prod (snd encBits encNat))))
lemma native_generator_grid_source : ComputableTidilyInPolyTime generatorGridSource
    (encPair encBits (encPair encNat encNat)) encBits := by
  have hNode : ComputableTidilyInPolyTime (fun w : Word => formulaNodeCode w []) encBits encBits :=
    native_formulaNodeCode.comp ((id' (encIn:=encBits)).prod (const (encMid:=encList encNat) []))
  exact hNode.comp native_coefficientSourceWorkWord
lemma generator_grid_fields (x : Word) (a row t : ℕ) :
    let w := coefficientSourceWorkWord (frame x++a.bits,(row,t))
    generatorGridRoot w = x ∧ generatorGridPoint w = a+1 ∧
    coefficientSourceRow w = row ∧ coefficientSourceIndex w = t ∧ 5 ≤ w.length := by
  simp only [generatorGridRoot,generatorGridPoint,coefficientSourceWorkWord,coefficientSourceRoot,
    coefficientSourceRow,coefficientSourceIndex,unframe_frame_append,dropFrame_frame_append,
    ofBits,Nat.foldr_bit_bits,List.length_append,length_frame,true_and]
  omega
lemma generator_grid_coefficient_query_value (source : Word × (ℕ × (ℕ × ℕ)) → Word)
    (x : Word) (a row t v : ℕ) :
    generatorGridCoefficientQuery source
      (coefficientSourceWorkWord (frame x++a.bits,(row,t)),v) = source (x,(row,(t,v))) := by
  simp only [generatorGridCoefficientQuery,generatorGridRoot,coefficientSourceWorkWord,coefficientSourceRoot,
    coefficientSourceRow,coefficientSourceIndex,unframe_frame_append,dropFrame_frame_append,
    ofBits,Nat.foldr_bit_bits]
end APSCounting893.Main
end Component_6

section Component_7
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma generator_input_polynomial_grid_values
    (F : Word → ℕ) (source : Word × (ℕ × (ℕ × ℕ)) → Word) (B : Word → ℕ) (j c d : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ z,(F z).bits.length ≤ 2^polyBound c d z.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hSource : ComputableTidilyInPolyTime source
      (encPair encBits (encPair encNat (encPair encNat encNat))) encBits)
    (hB : ComputableTidilyInPolyTime B encBits encNat) :
    ∃ (G : Word → ℕ) (C D : ℕ) (query : Word × (ℕ × ℕ) → Word),
      AtCHLevel (j+17766) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      ComputableTidilyInPolyTime query (encPair encBits (encPair encNat encNat)) encBits ∧
      ∀ (x : Word) (row t : ℕ) (p : MvPolynomial (Fin 5) ℚ),
        (∀ e ∈ p.support,∀ i,e i < B x) →
        (∀ v : Fin ((B x)^5),rationalNodeValue F (source (x,(row,(t,v.val)))) =
          p.coeff (Finsupp.equivFunOnFinite.symm (fun i : Fin 5 => v.val/(B x)^i.val%B x))) →
        ∀ a : ℕ,rationalNodeValue G (query (frame x++a.bits,(row,t))) =
          MvPolynomial.eval (fun i : Fin 5 => ((a+1 : ℕ) : ℚ)^((B x)^i.val)) p := by
  let BB := B ∘ generatorGridRoot
  obtain ⟨G,C,D,hG,hGH,hGP,hCarry,hValue⟩ :=
    kronecker_polynomial_evaluation_with_retained_oracle F (generatorGridCoefficientQuery source)
      (fun _ => 5) BB generatorGridPoint j c d hBits hHeight hPositive
      (native_generator_grid_coefficient_query source hSource) (const 5)
      (hB.comp native_generator_grid_root) native_generator_grid_point
  refine ⟨G,C,D,generatorGridSource,hG,hGH,hGP,native_generator_grid_source,?_⟩
  intro x row t p hSupport hCoefficients a
  let w := coefficientSourceWorkWord (frame x++a.bits,(row,t))
  obtain ⟨hRoot,hPoint,hRow,hIndex,hLength⟩ := generator_grid_fields x a row t
  change generatorGridRoot w = x at hRoot
  change generatorGridPoint w = a+1 at hPoint
  change 5 ≤ w.length at hLength
  have hBB : BB w = B x := congrArg B hRoot
  have hSupportW : ∀ e ∈ p.support,∀ i,e i < BB w := by
    simpa only [hBB] using hSupport
  have hCoefficientsW (v : Fin ((BB w)^5)) :
      rationalNodeValue F (generatorGridCoefficientQuery source (w,v.val)) =
        p.coeff (Finsupp.equivFunOnFinite.symm (fun i : Fin 5 => v.val/(BB w)^i.val%BB w)) := by
    have hV : v.val < (B x)^5 := by simpa only [hBB] using v.isLt
    have h := hCoefficients ⟨v.val,hV⟩
    rw [generator_grid_coefficient_query_value]
    simpa only [hBB] using h
  have h := hValue w p hLength hSupportW hCoefficientsW
  change rationalNodeValue G (encPair encBits (encList encNat) (w,[])) = _
  simpa only [hBB,hPoint] using h
end APSCounting893.Main
end Component_7

section Component_8
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma generator_sampled_input_grid_values_proof (boxBase : Word → ℕ)
    (hBox : ComputableTidilyInPolyTime boxBase encBits encNat) :
    ∃ (G : Word → ℕ) (c d : ℕ) (source : Word × (ℕ × ℕ) → Word),
      AtCHLevel 63169 (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound c d z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      ComputableTidilyInPolyTime source (encPair encBits (encPair encNat encNat)) encBits ∧
      ∀ (n : ℕ) (C : ArithmeticCircuit n) (xs : List ℤ) (b : ℕ)
        (hOutput : C.outputs.length = n+1),
        ValidCircuit .rational C →
        (∀ g ∈ C.gates,match g with | .div _ _ => False | _ => True) →
        ∀ (k : Fin (n+(n+1)+1)) (t : ℕ),
          let x := frame (C.encode++encodeList encodeInt xs)++b.bits
          let D := 2^(C.gates.length+1)
          let parameters : ℕ → Polynomial ℚ := fun j => @Polynomial.ofFn ℚ _ (fun a b => Classical.propDecidable (a=b)) b
            (fun r : Fin b => (((xs[j*b+r.val]?).getD 0) : ℚ))
          let forms : Fin (n+(n+1)+1) →
              MvPolynomial (Fin (n+(n+1)+1)) (MvPolynomial (Fin 4) (Polynomial ℚ)) :=
            Fin.lastCases (auxiliaryHForm (fun j : Fin (n+1) => parameters (n+n+j.val)))
              (auxiliaryPerturbedEquation
                (fun j => MvPolynomial.map Polynomial.C
                  (circuitPolynomials .rational C (Fin.cast hOutput.symm j)))
                (fun j => parameters j.val) (fun j => parameters (n+j.val)) (fun _ => D))
          let p := (MvPolynomial.eval₂Hom
            (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X (0 : Fin 5)))
            (fun j : Fin 4 => MvPolynomial.X j.succ))
              ((forms k).coeff (Finsupp.equivFunOnFinite.symm
                (fun i : Fin (n+(n+1)+1) => t/(D+2)^i.val%(D+2))))
          (∀ e ∈ p.support,∀ i,e i < boxBase x) →
          ∀ a : ℕ,rationalNodeValue G (source (frame x++a.bits,(k.val,t))) =
            MvPolynomial.eval (fun i : Fin 5 => ((a+1 : ℕ) : ℚ)^((boxBase x)^i.val)) p := by
  obtain ⟨F,c,d,input,hBits,hHeight,hPositive,hInput,hInputValue⟩ :=
    generator_sampled_circuit_coefficient_nodes boxBase hBox
  obtain ⟨G,C,D,source,hG,hGH,hGP,hSource,hValue⟩ :=
    generator_input_polynomial_grid_values F input boxBase 45403 c d hBits hHeight hPositive hInput hBox
  refine ⟨G,C,D,source,hG,hGH,hGP,hSource,?_⟩
  intro n circuit xs b hOutput hValid hNoDiv k t
  dsimp only
  intro hSupport a
  apply hValue (frame (circuit.encode++encodeList encodeInt xs)++b.bits) k.val t _ hSupport
  intro v
  exact hInputValue n circuit xs b hOutput hValid hNoDiv k t v.val
end APSCounting893.Main
end Component_8

open APSCounting893.Main
open Turing.MultiTapeTM
theorem solution (boxBase : Word → ℕ)
    (hBox : ComputableTidilyInPolyTime boxBase encBits encNat) :
    ∃ (G : Word → ℕ) (c d : ℕ) (source : Word × (ℕ × ℕ) → Word),
      AtCHLevel 63169 (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound c d z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      ComputableTidilyInPolyTime source (encPair encBits (encPair encNat encNat)) encBits ∧
      ∀ (n : ℕ) (C : ArithmeticCircuit n) (xs : List ℤ) (b : ℕ)
        (hOutput : C.outputs.length = n+1),
        ValidCircuit .rational C →
        (∀ g ∈ C.gates,match g with | .div _ _ => False | _ => True) →
        ∀ (k : Fin (n+(n+1)+1)) (t : ℕ),
          let x := frame (C.encode++encodeList encodeInt xs)++b.bits
          let D := 2^(C.gates.length+1)
          let parameters : ℕ → Polynomial ℚ := fun j => @Polynomial.ofFn ℚ _ (fun a b => Classical.propDecidable (a=b)) b
            (fun r : Fin b => (((xs[j*b+r.val]?).getD 0) : ℚ))
          let forms : Fin (n+(n+1)+1) →
              MvPolynomial (Fin (n+(n+1)+1)) (MvPolynomial (Fin 4) (Polynomial ℚ)) :=
            Fin.lastCases (auxiliaryHForm (fun j : Fin (n+1) => parameters (n+n+j.val)))
              (auxiliaryPerturbedEquation
                (fun j => MvPolynomial.map Polynomial.C
                  (circuitPolynomials .rational C (Fin.cast hOutput.symm j)))
                (fun j => parameters j.val) (fun j => parameters (n+j.val)) (fun _ => D))
          let p := (MvPolynomial.eval₂Hom
            (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X (0 : Fin 5)))
            (fun j : Fin 4 => MvPolynomial.X j.succ))
              ((forms k).coeff (Finsupp.equivFunOnFinite.symm
                (fun i : Fin (n+(n+1)+1) => t/(D+2)^i.val%(D+2))))
          (∀ e ∈ p.support,∀ i,e i < boxBase x) →
          ∀ a : ℕ,rationalNodeValue G (source (frame x++a.bits,(k.val,t))) =
            MvPolynomial.eval (fun i : Fin 5 => ((a+1 : ℕ) : ℚ)^((boxBase x)^i.val)) p := by
  exact generator_sampled_input_grid_values_proof boxBase hBox


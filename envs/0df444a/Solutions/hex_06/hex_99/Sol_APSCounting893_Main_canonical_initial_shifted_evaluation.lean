-- Prove2me | solution 1 for APSCounting893.Main.canonical_initial_shifted_evaluation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T02:26:27.552799+00:00
-- url     : https://prove2.me/submissions/00bbdc13-62b0-4465-ab9d-348642b500ec

import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Theorems.hex_cc.hex_63.Thm_APSCounting893_Main_degree_initial_sets_properties
import Theorems.hex_fc.hex_18.Thm_APSCounting893_Main_indexed_shifted_kronecker_point_powers_with_retained_oracle
import Theorems.hex_cb.hex_23.Thm_APSCounting893_Main_initial_affine_equation_evaluation_with_retained_oracle
import Theorems.hex_6f.hex_d3.Thm_APSCounting893_Main_uniform_initial_system_data
import Theorems.hex_23.hex_62.Thm_APSCounting893_Main_uniform_resultant_degree_metadata
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def formulaNodeCode (x : Word) (path : List ℕ) : Word := encPair encBits (encList encNat) (x,path)
lemma native_formulaNodeCode : ComputableTidilyInPolyTime (fun p : Word × List ℕ=>formulaNodeCode p.1 p.2) (encPair encBits (encList encNat)) encBits := encode (encPair encBits (encList encNat))
end APSCounting893.Main
end Component_0

section Component_1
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
end Component_1

section Component_2
set_option autoImplicit false
set_option maxRecDepth 4096
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def canonicalRootNode (q : Word × ℕ) : Word:=true::(frame q.1++q.2.bits)
lemma native_canonicalRootNode :
    ComputableTidilyInPolyTime canonicalRootNode (encPair encBits encNat) encBits :=
  bitsAppend (const [true])
    (bitsAppend ((bitsFrame encBits).comp (fst encBits encNat)) (natBits.comp (snd encBits encNat)))
def canonicalGridNode (q : Word × ℕ) : Word:=formulaNodeCode (frame q.1++q.2.bits) []
lemma native_canonicalGridNode :
    ComputableTidilyInPolyTime canonicalGridNode (encPair encBits encNat) encBits :=
  native_formulaNodeCode.comp
    ((bitsAppend ((bitsFrame encBits).comp (fst encBits encNat))
      (natBits.comp (snd encBits encNat))).prod (const (encMid:=encList encNat) []))
lemma canonical_initial_shifted_evaluation_proof
    (F m T row B a : Word → ℕ) (degree : Word × ℕ → ℕ) (j c h : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c h x.length)
    (hm : ComputableTidilyInPolyTime m encBits encNat)
    (hT : ComputableTidilyInPolyTime T encBits encNat)
    (hRow : ComputableTidilyInPolyTime row encBits encNat)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (ha : ComputableTidilyInPolyTime a encBits encNat)
    (hDegree : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+59865) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 27 true++x)=F x) ∧
      ∀ (x : Word) (hLength : m x+1 ≤ x.length)
        (hPositiveDegrees : ∀ i : Fin (m x+1),0 < degree (x,i.val))
        (hTuple : T x < ∏ i : Fin (m x+1),degree (x,i.val))
        (k : Fin (m x+1)),row x=k.val →
        let u:=(finPiFinEquiv (n:=fun i : Fin (m x+1)=>degree (x,i.val))).symm ⟨T x,hTuple⟩
        let d : ℕ → ℕ:=fun i=>degree (x,i)
        let r:=initialRootCoordinates (fun i : Fin (m x+1)=>
          ((degreeOffset d i.val+(u i).val+1 : ℕ) : ℚ))
        rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=
          MvPolynomial.eval (fun i : Fin (m x+1)=>(a x : ℚ)^((B x)^(i.val+1))+r i)
            (initialAffineSystemEquation (degreeInitialSet d k.val)) := by
  have hn:=binary_add' hm (const 1)
  obtain ⟨J,count,cj,dj,hJ,hJHeight,hJPos,hJCarry,hCount,hCountValue,hJValue⟩:=
    uniform_initial_system_data F m T row (fun _=>0) degree j c h
      hBits hHeight hm hT hRow (const 0) hDegree
  let rootMag:=fun q : Word × ℕ=>rationalNodeMagnitude (canonicalRootNode q)
  let rootSign:=fun q : Word × ℕ=>rationalNodeSign (canonicalRootNode q)
  let rootDen:=fun q : Word × ℕ=>rationalNodeDenominator (canonicalRootNode q)
  let index:=fun q : Word × ℕ=>q.2+1
  have hIndex : ComputableTidilyInPolyTime index (encPair encBits encNat) encNat:=
    binary_add' (snd encBits encNat) (const 1)
  obtain ⟨L,cl,dl,hL,hLHeight,hLPos,hLCarry,hPointValue⟩:=
    indexed_shifted_kronecker_point_powers_with_retained_oracle J B a index
      rootMag rootSign rootDen (j+28778) cj dj hJ hJHeight hB ha hIndex
      (native_rationalNodeMagnitude.comp native_canonicalRootNode)
      (native_rationalNodeSign.comp native_canonicalRootNode)
      (native_rationalNodeDenominator.comp native_canonicalRootNode)
      (fun x i=>hJPos (canonicalRootNode (x,i)))
  obtain ⟨P,S,M,hP,hS,hM,hPrefixes,hMetadata⟩:=
    uniform_resultant_degree_metadata (fun x=>m x+1) degree hn hDegree
  let delta : Word → ℕ:=fun x=>degree (x,row x)-1
  let shift : Word → ℕ:=fun x=>S (x,row x)
  have hDelta : ComputableTidilyInPolyTime delta encBits encNat:=
    binary_sub' (hDegree.comp ((id' (encIn:=encBits)).prod hRow)) (const 1)
  have hShift : ComputableTidilyInPolyTime shift encBits encNat:=
    hS.comp ((id' (encIn:=encBits)).prod hRow)
  obtain ⟨G,C,D,hG,hGHeight,hGPos,hGCarry,hValue⟩:=
    initial_affine_equation_evaluation_with_retained_oracle L (fun x=>m x+1)
      delta shift canonicalGridNode (j+28778+8888) cl dl
      hL hLHeight hLPos hn hDelta hShift native_canonicalGridNode
  refine ⟨G,C,D,?_,hGHeight,hGPos,?_,?_⟩
  · have hLevel : j+28778+8888+22199=j+59865:=by omega
    rw [hLevel] at hG
    exact hG
  · intro x
    exact (hGCarry (List.replicate 20 true++x)).trans
      ((hLCarry (List.replicate 13 true++x)).trans (hJCarry x))
  · intro x hLength hPositiveDegrees hTuple k hRowValue
    dsimp only
    let u:=(finPiFinEquiv (n:=fun i : Fin (m x+1)=>degree (x,i.val))).symm ⟨T x,hTuple⟩
    let d : ℕ → ℕ:=fun i=>degree (x,i)
    let r:=initialRootCoordinates (fun i : Fin (m x+1)=>
      ((degreeOffset d i.val+(u i).val+1 : ℕ) : ℚ))
    let z : Fin (m x+1) → ℚ:=fun i=>(a x : ℚ)^((B x)^(i.val+1))+r i
    have hRoots:=((hJValue x hLength hPositiveDegrees hTuple).1)
    have hPoint : ∀ i : Fin (m x+1),rationalNodeValue L (canonicalGridNode (x,i.val))=z i := by
      intro i
      let w:=frame x++i.val.bits
      have hBound : index (unframe w,ofBits (dropFrame w)) ≤ (unframe w).length := by
        simp only [w,index,unframe_frame_append,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]
        have hi:=i.isLt
        omega
      have hh:=hPointValue w hBound
      simp only [w,index,unframe_frame_append,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits] at hh
      change rationalNodeValue L (canonicalGridNode (x,i.val))=
        (a x : ℚ)^((B x)^(i.val+1))+rationalNodeValue J (canonicalRootNode (x,i.val)) at hh
      simp only [canonicalRootNode] at hh
      rw [hRoots i] at hh
      exact hh
    have hShiftValue : shift x=degreeOffset d k.val := by
      change S (x,row x)=_
      rw [hRowValue]
      calc
        S (x,k.val)=∑ i : Fin k.val,degree (x,i.val):=
          (hPrefixes x k.val (by have hk:=k.isLt;omega)).2
        _ =degreeOffset d k.val:=Fin.sum_univ_eq_sum_range (fun i=>degree (x,i)) k.val
    have hDeltaValue : delta x=degree (x,k.val)-1 := by
      change degree (x,row x)-1=_
      rw [hRowValue]
    let interval (s z : ℕ) : Finset ℚ:=
      Finset.univ.image (fun i : Fin (z+1)=>((s+i.val+1 : ℕ) : ℚ))
    have hInterval : degreeInitialSet d k.val=interval (shift x) (delta x) := by
      rw [hShiftValue,hDeltaValue]
      exact (degree_initial_sets_properties d).2.2.2.2 k.val (hPositiveDegrees k)
    have hh:=hValue x z hPoint
    change rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=
      MvPolynomial.eval z (initialAffineSystemEquation (interval (shift x) (delta x))) at hh
    rw [←hInterval] at hh
    exact hh
end APSCounting893.Main
end Component_2

open APSCounting893.Main
open Turing.MultiTapeTM
theorem solution
    (F m T row B a : Word → ℕ) (degree : Word × ℕ → ℕ) (j c h : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c h x.length)
    (hm : ComputableTidilyInPolyTime m encBits encNat)
    (hT : ComputableTidilyInPolyTime T encBits encNat)
    (hRow : ComputableTidilyInPolyTime row encBits encNat)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (ha : ComputableTidilyInPolyTime a encBits encNat)
    (hDegree : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+59865) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 27 true++x)=F x) ∧
      ∀ (x : Word) (hLength : m x+1 ≤ x.length)
        (hPositiveDegrees : ∀ i : Fin (m x+1),0 < degree (x,i.val))
        (hTuple : T x < ∏ i : Fin (m x+1),degree (x,i.val))
        (k : Fin (m x+1)),row x=k.val →
        let u:=(finPiFinEquiv (n:=fun i : Fin (m x+1)=>degree (x,i.val))).symm ⟨T x,hTuple⟩
        let d : ℕ → ℕ:=fun i=>degree (x,i)
        let r:=initialRootCoordinates (fun i : Fin (m x+1)=>
          ((degreeOffset d i.val+(u i).val+1 : ℕ) : ℚ))
        rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=
          MvPolynomial.eval (fun i : Fin (m x+1)=>(a x : ℚ)^((B x)^(i.val+1))+r i)
            (initialAffineSystemEquation (degreeInitialSet d k.val)) := by
  exact canonical_initial_shifted_evaluation_proof F m T row B a degree j c h hBits hHeight hm hT hRow hB ha hDegree

-- Prove2me | solution 1 for APSCounting893.Main.finite_homotopy_truncation_value
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T03:27:06.855425+00:00
-- url     : https://prove2.me/submissions/0b841d68-306b-496a-9683-b518a80a0348

import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Mathlib.RingTheory.PowerSeries.Trunc
import Theorems.hex_ab.hex_25.Thm_APSCounting893_Main_finite_homotopy_product_coefficient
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
end Component_3

section Component_4
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime ConstantFreeRationalFormula
noncomputable def truncationCoefficientSumFormula (M : Word → ℕ) (source : Word × ℕ → Word)
    (x : Word) : ConstantFreeRationalFormula Word :=
  .sum (M x+1) (fun k=>.input (source (x,k.val)))
lemma uniform_truncation_coefficient_sum (M : Word → ℕ) (source : Word × ℕ → Word)
    (hM : ComputableTidilyInPolyTime M encBits encNat)
    (hSource : ComputableTidilyInPolyTime source (encPair encBits encNat) encBits) :
    UniformRationalFormulaFamily (truncationCoefficientSumFormula M source) :=
  uniform_rational_formula_sum (fun x=>M x+1) source (fun w=>.input w)
    (binary_add' hM (const 1)) hSource (uniform_native_input_formula (fun w=>w) (id' (encIn:=encBits)))
lemma truncation_coefficient_sum_depth (M : Word → ℕ) (source : Word × ℕ → Word) (x : Word) :
    (truncationCoefficientSumFormula M source x).depth ≤ 1 := by
  change Finset.univ.sup (fun k : Fin (M x+1)=>
    (.input (source (x,k.val)) : ConstantFreeRationalFormula Word).depth)+1 ≤ 1
  exact Nat.add_le_add_right (Finset.sup_le (fun _ _=>le_refl 0)) 1
lemma truncation_coefficient_sum_value (M : Word → ℕ) (source : Word × ℕ → Word)
    (x : Word) (v : Word → ℚ) (rho : PowerSeries ℚ)
    (hCoeffs : ∀ k : Fin (M x+1),v (source (x,k.val))=PowerSeries.coeff k.val rho) :
    (truncationCoefficientSumFormula M source x).eval v=
      Polynomial.eval 1 (PowerSeries.trunc (M x+1) rho) := by
  change (∑ k : Fin (M x+1),v (source (x,k.val)))=Polynomial.eval₂ (RingHom.id ℚ) 1 _
  rw [PowerSeries.eval₂_trunc_eq_sum_range]
  simp only [RingHom.id_apply,one_pow,mul_one]
  rw [←Fin.sum_univ_eq_sum_range (fun k=>PowerSeries.coeff k rho) (M x+1)]
  exact Finset.sum_congr rfl (fun k hk=>hCoeffs k)
end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def formulaNodeCode (x : Word) (path : List ℕ) : Word := encPair encBits (encList encNat) (x,path)
lemma native_formulaNodeCode : ComputableTidilyInPolyTime (fun p : Word × List ℕ=>formulaNodeCode p.1 p.2) (encPair encBits (encList encNat)) encBits := encode (encPair encBits (encList encNat))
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
set_option maxRecDepth 4096
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def collapsedInterpolationQuery (w : Word) : Word:=frame (unframe (unframe w))++dropFrame w
lemma native_collapsedInterpolationQuery :
    ComputableTidilyInPolyTime collapsedInterpolationQuery encBits encBits :=
  bitsAppend ((bitsFrame encBits).comp
    (ComputableTidilyInPolyTime.unframe.comp ComputableTidilyInPolyTime.unframe))
    ComputableTidilyInPolyTime.dropFrame
lemma finite_homotopy_truncation_value_proof
    (F N K M : Word → ℕ) (degree : Word × ℕ → ℕ)
    (base : Word → Word) (factor : Word × (ℕ × ℕ) → Word) (j c h : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c h x.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hK : ComputableTidilyInPolyTime K encBits encNat)
    (hM : ComputableTidilyInPolyTime M encBits encNat)
    (hDegree : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat)
    (hBase : ComputableTidilyInPolyTime base encBits encBits)
    (hFactor : ComputableTidilyInPolyTime factor (encPair encBits (encPair encNat encNat)) encBits) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+32154) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 15 true++x)=F x) ∧
      ∀ (x : Word) (b : Polynomial ℚ) (f : ℕ → ℕ → Polynomial ℚ),
        N x+1 ≤ x.length →
        (∀ k,k ≤ N x → 0 < degree (x,k)) →
        b.natDegree ≤ 1 →
        (∀ k,k < N x → ∀ t,t < (∏ i : Fin (k+1),degree (x,i.val)) → (f k t).natDegree ≤ K x) →
        (∀ v : ℕ,
          let y:=frame x++v.bits
          rationalNodeValue F (base y)=b.eval ((v : ℚ)+1) ∧
          ∀ k,k < N x → ∀ t,t < (∏ i : Fin (k+1),degree (x,i.val)) →
            rationalNodeValue F (factor (y,(k,t)))=(f k t).eval ((v : ℚ)+1)) →
        let P : Polynomial ℚ:=b^(∏ k∈Finset.range (N x),degree (x,k+1))*
          ∏ k∈Finset.range (N x),
            (∏ t : Fin (∏ i : Fin (k+1),degree (x,i.val)),f k t.val)^
              (∏ l∈Finset.Ico (k+2) (N x+1),degree (x,l))
        rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=
          Polynomial.eval 1 (PowerSeries.trunc (M x+1) (P : PowerSeries ℚ)) := by
  let base' : Word → Word:=fun y=>base (collapsedInterpolationQuery y)
  let factor' : Word × (ℕ × ℕ) → Word:=fun p=>factor (collapsedInterpolationQuery p.1,p.2)
  have hBase' : ComputableTidilyInPolyTime base' encBits encBits:=hBase.comp native_collapsedInterpolationQuery
  have hFactor' : ComputableTidilyInPolyTime factor' (encPair encBits (encPair encNat encNat)) encBits :=
    hFactor.comp ((native_collapsedInterpolationQuery.comp (fst encBits (encPair encNat encNat))).prod
      (snd encBits (encPair encNat encNat)))
  obtain ⟨J,cj,dj,hJ,hJHeight,hJPos,hJCarry,hCoefficient⟩:=
    finite_homotopy_product_coefficient F
      (fun y=>N (unframe y)) (fun y=>K (unframe y)) (fun y=>ofBits (dropFrame y))
      (fun p : Word × ℕ=>degree (unframe p.1,p.2)) base' factor' j c h
      hBits hHeight hPositive (hN.comp ComputableTidilyInPolyTime.unframe)
      (hK.comp ComputableTidilyInPolyTime.unframe) (bitsToNat.comp ComputableTidilyInPolyTime.dropFrame)
      (hDegree.comp ((ComputableTidilyInPolyTime.unframe.comp (fst encBits encNat)).prod (snd encBits encNat)))
      hBase' hFactor'
  let source : Word × ℕ → Word:=fun p=>formulaNodeCode (frame p.1++p.2.bits) []
  have hWord : ComputableTidilyInPolyTime (fun p : Word × ℕ=>frame p.1++p.2.bits)
      (encPair encBits encNat) encBits :=
    bitsAppend ((bitsFrame encBits).comp (fst encBits encNat)) (natBits.comp (snd encBits encNat))
  have hNode : ComputableTidilyInPolyTime (fun w : Word=>formulaNodeCode w []) encBits encBits :=
    native_formulaNodeCode.comp ((id' (encIn:=encBits)).prod (const (encMid:=encList encNat) []))
  have hSource : ComputableTidilyInPolyTime source (encPair encBits encNat) encBits:=hNode.comp hWord
  obtain ⟨G,C,D,hG,hGHeight,hGPos,hGCarry,hValue⟩:=
    uniform_rational_formula_with_retained_oracle J (truncationCoefficientSumFormula M source)
      (fun p : Word × Word=>rationalNodeMagnitude p.2)
      (fun p : Word × Word=>rationalNodeSign p.2)
      (fun p : Word × Word=>rationalNodeDenominator p.2)
      1 (j+27711) cj dj hJ hJHeight (fun _ u=>hJPos u)
      (native_rationalNodeMagnitude.comp (snd encBits encBits))
      (native_rationalNodeSign.comp (snd encBits encBits))
      (native_rationalNodeDenominator.comp (snd encBits encBits))
      (uniform_truncation_coefficient_sum M source hM hSource)
      (truncation_coefficient_sum_depth M source)
  refine ⟨G,C,D,?_,hGHeight,hGPos,?_,?_⟩
  · have hLevel : j+27711+4+4439*1=j+32154:=by omega
    rw [hLevel] at hG
    exact hG
  · intro x
    exact (hGCarry (List.replicate 12 true++x)).trans (hJCarry x)
  · intro x b f hLength hDegrees hBaseDegree hFactorDegree hPackets
    dsimp only
    let P : Polynomial ℚ:=b^(∏ k∈Finset.range (N x),degree (x,k+1))*
      ∏ k∈Finset.range (N x),
        (∏ t : Fin (∏ i : Fin (k+1),degree (x,i.val)),f k t.val)^
          (∏ l∈Finset.Ico (k+2) (N x+1),degree (x,l))
    have hh:=hValue x
    change rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=
      (truncationCoefficientSumFormula M source x).eval (rationalNodeValue J) at hh
    rw [hh]
    apply truncation_coefficient_sum_value M source x (rationalNodeValue J) (P : PowerSeries ℚ)
    intro k
    let y:=frame x++k.val.bits
    have hRoot : unframe y=x:=unframe_frame_append _ _
    let Spec (root : Word) : Prop :=
      ∀ (b : Polynomial ℚ) (f : ℕ → ℕ → Polynomial ℚ),
        N root+1 ≤ y.length →
        (∀ a,a ≤ N root → 0 < degree (root,a)) →
        b.natDegree ≤ 1 →
        (∀ a,a < N root → ∀ t,t < (∏ i : Fin (a+1),degree (root,i.val)) → (f a t).natDegree ≤ K root) →
        (∀ v : ℕ,
          let z:=frame y++v.bits
          rationalNodeValue F (base' z)=b.eval ((v : ℚ)+1) ∧
          ∀ a,a < N root → ∀ t,t < (∏ i : Fin (a+1),degree (root,i.val)) →
            rationalNodeValue F (factor' (z,(a,t)))=(f a t).eval ((v : ℚ)+1)) →
        let P : Polynomial ℚ:=b^(∏ a∈Finset.range (N root),degree (root,a+1))*
          ∏ a∈Finset.range (N root),
            (∏ t : Fin (∏ i : Fin (a+1),degree (root,i.val)),f a t.val)^
              (∏ l∈Finset.Ico (a+2) (N root+1),degree (root,l))
        rationalNodeValue J (encPair encBits (encList encNat) (y,[]))=
          P.coeff (ofBits (dropFrame y))
    have hSpec : Spec (unframe y):=hCoefficient y
    have hDecoded : Spec x:=Eq.mp (congrArg Spec hRoot) hSpec
    have hyLength : N x+1 ≤ y.length := by
      simp only [y,List.length_append,length_frame]
      omega
    have hPackets' : ∀ v : ℕ,
        let z:=frame y++v.bits
        rationalNodeValue F (base' z)=b.eval ((v : ℚ)+1) ∧
        ∀ a,a < N x → ∀ t,t < (∏ i : Fin (a+1),degree (x,i.val)) →
          rationalNodeValue F (factor' (z,(a,t)))=(f a t).eval ((v : ℚ)+1) := by
      intro v
      simpa only [base',factor',collapsedInterpolationQuery,y,unframe_frame_append,
        dropFrame_frame_append] using hPackets v
    have hActual:=hDecoded b f hyLength hDegrees hBaseDegree hFactorDegree hPackets'
    simpa only [source,y,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits,Polynomial.coeff_coe,formulaNodeCode,P] using hActual
end APSCounting893.Main
end Component_7

open APSCounting893.Main
open Turing.MultiTapeTM
theorem solution
    (F N K M : Word → ℕ) (degree : Word × ℕ → ℕ)
    (base : Word → Word) (factor : Word × (ℕ × ℕ) → Word) (j c h : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c h x.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hK : ComputableTidilyInPolyTime K encBits encNat)
    (hM : ComputableTidilyInPolyTime M encBits encNat)
    (hDegree : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat)
    (hBase : ComputableTidilyInPolyTime base encBits encBits)
    (hFactor : ComputableTidilyInPolyTime factor (encPair encBits (encPair encNat encNat)) encBits) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+32154) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 15 true++x)=F x) ∧
      ∀ (x : Word) (b : Polynomial ℚ) (f : ℕ → ℕ → Polynomial ℚ),
        N x+1 ≤ x.length →
        (∀ k,k ≤ N x → 0 < degree (x,k)) →
        b.natDegree ≤ 1 →
        (∀ k,k < N x → ∀ t,t < (∏ i : Fin (k+1),degree (x,i.val)) → (f k t).natDegree ≤ K x) →
        (∀ v : ℕ,
          let y:=frame x++v.bits
          rationalNodeValue F (base y)=b.eval ((v : ℚ)+1) ∧
          ∀ k,k < N x → ∀ t,t < (∏ i : Fin (k+1),degree (x,i.val)) →
            rationalNodeValue F (factor (y,(k,t)))=(f k t).eval ((v : ℚ)+1)) →
        let P : Polynomial ℚ:=b^(∏ k∈Finset.range (N x),degree (x,k+1))*
          ∏ k∈Finset.range (N x),
            (∏ t : Fin (∏ i : Fin (k+1),degree (x,i.val)),f k t.val)^
              (∏ l∈Finset.Ico (k+2) (N x+1),degree (x,l))
        rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=
          Polynomial.eval 1 (PowerSeries.trunc (M x+1) (P : PowerSeries ℚ)) := by
  exact finite_homotopy_truncation_value_proof F N K M degree base factor j c h hBits hHeight hPositive hN hK hM hDegree hBase hFactor

-- Prove2me | solution 1 for APSCounting893.Main.sampled_resultant_nonzero
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T08:26:53.232065+00:00
-- url     : https://prove2.me/submissions/5ce5b4fb-0cb8-4ece-9d0f-fb201f36837e

import Definitions.hex_44.hex_ad.Def_APSCounting893_Main_AuxiliaryResultantData
import Definitions.hex_19.hex_c9.Def_APSCounting893_Main_Resultant
import Definitions.hex_9d.hex_93.Def_APSCounting893_Main_SampledResultant
import Mathlib
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Theorems.hex_39.hex_8d.Thm_APSCounting893_Main_normalized_resultant_foundation
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0

set_option autoImplicit false
namespace APSCounting893.Main

lemma partial_resultant_zero_iff {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {n : ℕ} (d : Fin (n+1) → ℕ) (hd : ∀ i, 0 < d i)
    (G : Fin (n+1) → MvPolynomial (Fin (n+1)) K)
    (hG : ∀ i, (G i).IsHomogeneous (d i)) :
    homogeneousResultant d G = 0 ↔
      ∃ x : Fin (n+1) → K, x ≠ 0 ∧ ∀ i, MvPolynomial.eval x (G i) = 0 := by
  exact (normalized_resultant_foundation d hd).2 (universalResultant d)
    (Classical.epsilon_spec (normalized_resultant_foundation d hd).1) K G hG

lemma partial_resultant_map {K L : Type} [CommRing K] [CommRing L]
    (f : K →+* L) {n : ℕ} (d : Fin n → ℕ)
    (G : Fin n → MvPolynomial (Fin n) K) :
    f (homogeneousResultant d G) =
      homogeneousResultant d (fun i => MvPolynomial.map f (G i)) := by
  unfold homogeneousResultant
  rw [MvPolynomial.eval₂_comp_left]
  have hcast : f.comp (Int.castRingHom K) = Int.castRingHom L := by ext z; simp
  rw [hcast]
  apply MvPolynomial.eval₂Hom_congr rfl _ rfl
  funext v
  rw [MvPolynomial.coeff_map]
  rfl

lemma partial_map_constant_specialization {K : Type} [CommRing K] {σ : Type}
    (s : K) (p : MvPolynomial σ K) :
    MvPolynomial.map (Polynomial.evalRingHom s) (MvPolynomial.map Polynomial.C p) = p := by
  apply MvPolynomial.ext
  intro e
  rw [MvPolynomial.coeff_map,MvPolynomial.coeff_map]
  exact Polynomial.eval_C

end APSCounting893.Main
end Component_0

section Component_1

set_option autoImplicit false
namespace APSCounting893.Main

lemma polynomial_zero_of_eval_zero_off_zero {K : Type*} [Field K] [Infinite K]
    (p : Polynomial K) (hp : ∀ s : K, s ≠ 0 → p.eval s = 0) : p = 0 := by
  have hh : Polynomial.X * p = 0 := Polynomial.zero_of_eval_zero _ (by
    intro s
    by_cases hs : s = 0
    · simp [hs]
    · simp [hp s hs])
  exact (mul_eq_zero.mp hh).resolve_left Polynomial.X_ne_zero

end APSCounting893.Main
end Component_1

section Component_2

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

lemma resultant_partial_perturbation_ne_zero {K : Type} [Field K] [IsAlgClosed K]
    [CharZero K] {n : ℕ} (d : Fin (n+1) → ℕ) (hd : ∀ i, 0 < d i)
    (G M : Fin (n+1) → MvPolynomial (Fin (n+1)) K)
    (hG : ∀ i, (G i).IsHomogeneous (d i))
    (hM : ∀ i, (M i).IsHomogeneous (d i))
    (active : Fin (n+1) → Bool)
    (hbase : homogeneousResultant d (fun i => if active i then M i else G i) ≠ 0) :
    homogeneousResultant d (fun i =>
      if active i then MvPolynomial.map Polynomial.C (G i) +
        MvPolynomial.C Polynomial.X * MvPolynomial.map Polynomial.C (M i)
      else MvPolynomial.map Polynomial.C (G i)) ≠ (0 : Polynomial K) := by
  classical
  let A : Fin (n+1) → MvPolynomial (Fin (n+1)) (Polynomial K) := fun i =>
    if active i then MvPolynomial.C Polynomial.X * MvPolynomial.map Polynomial.C (G i) +
      MvPolynomial.map Polynomial.C (M i)
    else MvPolynomial.map Polynomial.C (G i)
  let P : Polynomial K := homogeneousResultant d A
  have hP0 : P.eval 0 ≠ 0 := by
    change (Polynomial.evalRingHom 0) (homogeneousResultant d A) ≠ 0
    rw [partial_resultant_map]
    have hA : (fun i => MvPolynomial.map (Polynomial.evalRingHom (0 : K)) (A i)) =
        (fun i => if active i then M i else G i) := by
      funext i
      cases h : active i <;> simp [A,h,partial_map_constant_specialization]
    rw [hA]
    exact hbase
  obtain ⟨s,hs,hPs⟩ : ∃ s : K, s ≠ 0 ∧ P.eval s ≠ 0 := by
    by_contra h
    push Not at h
    have hz := polynomial_zero_of_eval_zero_off_zero P h
    exact hP0 (by rw [hz,Polynomial.eval_zero])
  have hPspec : P.eval s = homogeneousResultant d (fun i =>
      if active i then MvPolynomial.C s * G i + M i else G i) := by
    change (Polynomial.evalRingHom s) (homogeneousResultant d A) = _
    rw [partial_resultant_map]
    apply congrArg (homogeneousResultant d)
    funext i
    cases h : active i <;> simp [A,h,partial_map_constant_specialization]
  intro hzero
  have hres : homogeneousResultant d (fun i =>
      if active i then G i + MvPolynomial.C s⁻¹ * M i else G i) = 0 := by
    have he := congrArg (Polynomial.evalRingHom s⁻¹) hzero
    rw [map_zero,partial_resultant_map] at he
    have hB : (fun i => MvPolynomial.map (Polynomial.evalRingHom s⁻¹)
        (if active i then MvPolynomial.map Polynomial.C (G i) +
          MvPolynomial.C Polynomial.X * MvPolynomial.map Polynomial.C (M i)
         else MvPolynomial.map Polynomial.C (G i))) =
        (fun i => if active i then G i + MvPolynomial.C s⁻¹ * M i else G i) := by
      funext i
      cases h : active i <;> simp [h,partial_map_constant_specialization]
    rw [hB] at he
    exact he
  have hhom (i : Fin (n+1)) :
      (if active i then G i + MvPolynomial.C s⁻¹ * M i else G i).IsHomogeneous (d i) := by
    cases h : active i
    · simpa only [h,Bool.false_eq_true,if_false] using hG i
    · simp only [h,if_true]
      apply (hG i).add
      simpa only [zero_add] using
        (MvPolynomial.isHomogeneous_C (Fin (n+1)) s⁻¹).mul (hM i)
  obtain ⟨x,hx,hroots⟩ := (partial_resultant_zero_iff d hd _ hhom).mp hres
  have hsroots (i : Fin (n+1)) : MvPolynomial.eval x
      (if active i then MvPolynomial.C s * G i + M i else G i) = 0 := by
    have hh := hroots i
    cases h : active i
    · simpa only [h,Bool.false_eq_true,if_false] using hh
    · simp only [h,if_true] at hh ⊢
      have hmul := congrArg (fun z : K => s*z) hh
      simp only [map_add,map_mul,MvPolynomial.eval_C,mul_zero,mul_add] at hmul ⊢
      simpa only [← mul_assoc,mul_inv_cancel₀ hs,one_mul] using hmul
  have hhom' (i : Fin (n+1)) :
      (if active i then MvPolynomial.C s * G i + M i else G i).IsHomogeneous (d i) := by
    cases h : active i
    · simpa only [h,Bool.false_eq_true,if_false] using hG i
    · simp only [h,if_true]
      apply MvPolynomial.IsHomogeneous.add _ (hM i)
      simpa only [zero_add] using
        (MvPolynomial.isHomogeneous_C (Fin (n+1)) s).mul (hG i)
  apply hPs
  rw [hPspec]
  exact (partial_resultant_zero_iff d hd _ hhom').mpr ⟨x,hx,hsroots⟩

end APSCounting893.Main
end Component_2

section Component_3

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

lemma coordinate_partial_perturbation_ne_zero {K : Type} [Field K] [IsAlgClosed K]
    [CharZero K] {n : ℕ} (d : Fin n → ℕ) (hd : ∀ i, 0 < d i)
    (D : ℕ) (hD : 0 < D)
    (G : Fin n → MvPolynomial (Fin (n+1)) K)
    (hG : ∀ i, (G i).IsHomogeneous (d i))
    (H : MvPolynomial (Fin (n+1)) K) (hH : H.IsHomogeneous D)
    (haxis : ∀ x : Fin (n+1) → K, (∀ j : Fin n, x j.succ = 0) →
      MvPolynomial.eval x H = x 0 ^ D) :
    homogeneousResultant (Fin.lastCases D d)
      (Fin.lastCases (MvPolynomial.map Polynomial.C H)
        (fun i => MvPolynomial.map Polynomial.C (G i) +
          MvPolynomial.C Polynomial.X * MvPolynomial.X i.succ ^ d i)) ≠
        (0 : Polynomial K) := by
  classical
  let degrees : Fin (n+1) → ℕ := Fin.lastCases D d
  let forms : Fin (n+1) → MvPolynomial (Fin (n+1)) K := Fin.lastCases H G
  let monomials : Fin (n+1) → MvPolynomial (Fin (n+1)) K :=
    Fin.lastCases 0 (fun j => MvPolynomial.X j.succ ^ d j)
  let active : Fin (n+1) → Bool := Fin.lastCases false (fun _ => true)
  have hdeg (i : Fin (n+1)) : 0 < degrees i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [degrees,Fin.lastCases_last] using hD
    · simpa only [degrees,Fin.lastCases_castSucc] using hd j
  have hforms (i : Fin (n+1)) : (forms i).IsHomogeneous (degrees i) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [forms,degrees,Fin.lastCases_last] using hH
    · simpa only [forms,degrees,Fin.lastCases_castSucc] using hG j
  have hmono (i : Fin (n+1)) : (monomials i).IsHomogeneous (degrees i) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [monomials,degrees,Fin.lastCases_last]
      exact MvPolynomial.isHomogeneous_zero (Fin (n+1)) K D
    · simpa only [monomials,degrees,Fin.lastCases_castSucc] using
        MvPolynomial.isHomogeneous_X_pow j.succ (d j)
  have hbase : homogeneousResultant degrees
      (fun i => if active i then monomials i else forms i) ≠ 0 := by
    intro hz
    have hhom (i : Fin (n+1)) :
        (if active i then monomials i else forms i).IsHomogeneous (degrees i) := by
      cases h : active i <;> simp only [h,Bool.false_eq_true,if_false,if_true]
      · exact hforms i
      · exact hmono i
    obtain ⟨x,hx,hroots⟩ := (partial_resultant_zero_iff degrees hdeg _ hhom).mp hz
    have hxs (j : Fin n) : x j.succ = 0 := by
      have hp := hroots j.castSucc
      simp only [active,monomials,Fin.lastCases_castSucc,if_true,
        map_pow,MvPolynomial.eval_X] at hp
      exact (pow_eq_zero_iff (Nat.ne_of_gt (hd j))).mp hp
    have hx0 : x 0 = 0 := by
      have hp := hroots (Fin.last n)
      simp only [active,forms,Fin.lastCases_last,Bool.false_eq_true,if_false] at hp
      rw [haxis x hxs] at hp
      exact (pow_eq_zero_iff (Nat.ne_of_gt hD)).mp hp
    apply hx
    funext j
    exact Fin.cases hx0 hxs j
  have h := resultant_partial_perturbation_ne_zero degrees hdeg forms monomials
    hforms hmono active hbase
  have hsame : (fun i =>
      if active i then MvPolynomial.map Polynomial.C (forms i) +
        MvPolynomial.C Polynomial.X * MvPolynomial.map Polynomial.C (monomials i)
      else MvPolynomial.map Polynomial.C (forms i)) =
      Fin.lastCases (MvPolynomial.map Polynomial.C H)
        (fun i => MvPolynomial.map Polynomial.C (G i) +
          MvPolynomial.C Polynomial.X * MvPolynomial.X i.succ ^ d i) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [active,forms]
    · simp [active,forms,monomials]
  rw [hsame] at h
  exact h

end APSCounting893.Main
end Component_3

section Component_4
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
end Component_4

section Component_5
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
end Component_5

section Component_6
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
end Component_6

section Component_7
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
end Component_7

section Component_8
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
end Component_8

section Component_9
set_option autoImplicit false
open MvPolynomial
namespace APSCounting893.Main
lemma coefficientMap_totalDegree_le {K L σ : Type} [CommSemiring K] [CommSemiring L]
    (f : K →+* L) (p : MvPolynomial σ K) :
    (MvPolynomial.map f p).totalDegree ≤ p.totalDegree := by
  classical
  exact Finset.sup_mono (MvPolynomial.support_map_subset f p)
end APSCounting893.Main
end Component_9

section Component_10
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
end Component_10

section Component_11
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
end Component_14

section Component_15
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma auxiliary_homogenize_homogeneous {R : Type} [CommRing R] {n : ℕ}
    (p : MvPolynomial (Fin n) R) (d : ℕ) (hd : p.totalDegree ≤ d) :
    (homogenizeAll d p).IsHomogeneous d := by
  classical
  apply MvPolynomial.IsHomogeneous.sum
  intro e he
  apply MvPolynomial.isHomogeneous_monomial
  rw [map_add,Finsupp.degree_single,Finsupp.degree_mapDomain,Finsupp.degree_eq_sum]
  have hsum : (∑ i : Fin n,e i)=e.sum (fun _ k=>k):=
    (e.sum_fintype (fun _ k=>k) (fun _=>rfl)).symm
  rw [hsum]
  exact Nat.sub_add_cancel ((MvPolynomial.le_totalDegree he).trans hd)

lemma auxiliary_output_affine_degree {K : Type} [CommRing K] [Nontrivial K] {n : ℕ}
    (F : Fin (n+1) → MvPolynomial (Fin n) K) (c alpha : Fin n → K) (j : Fin (n+1)) :
    (auxiliaryEquation F c alpha (Fin.cast (Nat.add_comm _ _) (j.castAdd n))).totalDegree ≤
      max 1 (F j).totalDegree := by
  simp only [auxiliaryEquation,Fin.cast_cast,Fin.cast_eq_self,Fin.addCases_left]
  apply (MvPolynomial.totalDegree_sub _ _).trans
  apply max_le_max
  · exact (MvPolynomial.totalDegree_X _).le
  · exact (MvPolynomial.totalDegree_rename_le _ _).trans (coefficientMap_totalDegree_le _ _)
lemma auxiliary_line_affine_degree {K : Type} [CommRing K] [Nontrivial K] {n : ℕ}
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

lemma auxiliary_separating_homogeneous {K : Type} [CommRing K] {n : ℕ}
    (lambda : Fin (n+1) → K) : (auxiliaryHForm lambda).IsHomogeneous 2 := by
  classical
  unfold auxiliaryHForm
  apply MvPolynomial.IsHomogeneous.add
  · apply MvPolynomial.IsHomogeneous.sub
    · simpa only [zero_add] using
        (MvPolynomial.isHomogeneous_C (Fin (n+(n+1)+1)) (MvPolynomial.X (3 : Fin 4) : MvPolynomial (Fin 4) K)).mul
          (MvPolynomial.isHomogeneous_X_pow (0 : Fin (n+(n+1)+1)) 2)
    · have hlin : (∑ j : Fin (n+1),MvPolynomial.C (MvPolynomial.C (lambda j) : MvPolynomial (Fin 4) K)*
          MvPolynomial.X (j.natAdd n).succ).IsHomogeneous 1 := by
        apply MvPolynomial.IsHomogeneous.sum
        intro j hj
        simpa only [zero_add] using
          (MvPolynomial.isHomogeneous_C (Fin (n+(n+1)+1)) (MvPolynomial.C (lambda j) : MvPolynomial (Fin 4) K)).mul
            (MvPolynomial.isHomogeneous_X (MvPolynomial (Fin 4) K) (j.natAdd n).succ)
      exact (MvPolynomial.isHomogeneous_X (MvPolynomial (Fin 4) K) (0 : Fin (n+(n+1)+1))).mul hlin
  · apply MvPolynomial.IsHomogeneous.sum
    intro j hj
    simpa only [zero_add] using
      (MvPolynomial.isHomogeneous_C (Fin (n+(n+1)+1)) (MvPolynomial.X (1 : Fin 4)^(j.val+1) : MvPolynomial (Fin 4) K)).mul
        (MvPolynomial.isHomogeneous_X_pow j.succ 2)

lemma sampled_rational_affine_degree (I : ReducedCircuit) (c alpha : Fin I.n → ℚ)
    (i : Fin (I.n+(I.n+1))) :
    (auxiliaryEquation (fun j=>circuitPolynomials .rational I.C (Fin.cast I.outputCount.symm j))
      c alpha i).totalDegree ≤ I.homogenizingDegrees i := by
  have hi : Fin.cast (Nat.add_comm (I.n+1) I.n) (Fin.cast (Nat.add_comm I.n (I.n+1)) i)=i:=rfl
  rw [←hi]
  generalize Fin.cast (Nat.add_comm I.n (I.n+1)) i=j
  refine Fin.addCases (fun j=>?_) (fun j=>?_) j
  · apply (auxiliary_output_affine_degree _ c alpha j).trans
    simp only [ReducedCircuit.homogenizingDegrees,Fin.cast_cast,Fin.cast_eq_self,Fin.addCases_left]
    apply max_le_max le_rfl
    exact divisionFree_circuitPolynomials_totalDegree_le .rational I.C I.valid I.divisionFree _
  · simpa only [ReducedCircuit.homogenizingDegrees,Fin.cast_cast,Fin.cast_eq_self,Fin.addCases_right] using
      auxiliary_line_affine_degree
        (fun j=>circuitPolynomials .rational I.C (Fin.cast I.outputCount.symm j)) c alpha j

lemma sampled_rational_perturbed_homogeneous (I : ReducedCircuit) (c alpha : Fin I.n → ℚ)
    (i : Fin (I.n+(I.n+1))) :
    (auxiliaryPerturbedEquation (fun j=>circuitPolynomials .rational I.C (Fin.cast I.outputCount.symm j))
      c alpha I.homogenizingDegrees i).IsHomogeneous (I.homogenizingDegrees i) := by
  unfold auxiliaryPerturbedEquation
  apply MvPolynomial.IsHomogeneous.add
  · exact auxiliary_homogenize_homogeneous _ _ (sampled_rational_affine_degree I c alpha i)
  · simpa only [zero_add] using
      (MvPolynomial.isHomogeneous_C (Fin (I.n+(I.n+1)+1))
        (MvPolynomial.X (0 : Fin 4) : MvPolynomial (Fin 4) CoefficientPresentation.rational.Field)).mul
        (MvPolynomial.isHomogeneous_X_pow i.succ (I.homogenizingDegrees i))

lemma sampled_degree_gate_bound (I : ReducedCircuit) (i : Fin (I.n+(I.n+1))) :
    0 < I.homogenizingDegrees i ∧ I.homogenizingDegrees i ≤ 2^(I.C.gates.length+1) := by
  unfold ReducedCircuit.homogenizingDegrees
  generalize Fin.cast (Nat.add_comm _ _) i=j
  refine Fin.addCases (fun j=>?_) (fun j=>?_) j
  · simp only [Fin.addCases_left]
    constructor
    · omega
    · apply max_le
      · exact Nat.one_le_pow _ _ (by omega)
      · exact (outputFormalDegree_le_exponential I.C _).trans
          (Nat.pow_le_pow_right (by decide) (by omega))
  · simp only [Fin.addCases_right]
    exact ⟨by omega,Nat.one_le_pow _ _ (by omega)⟩
end APSCounting893.Main
end Component_15

section Component_16

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

noncomputable def auxiliaryNonzeroEvaluation {K : Type} [CommRing K] :
    MvPolynomial (Fin 4) K →+* K :=
  MvPolynomial.eval (fun v => if v = 3 then 1 else 0)

noncomputable def auxiliaryPerturbationEvaluation {K : Type} [CommRing K] :
    MvPolynomial (Fin 4) K →+* Polynomial K :=
  MvPolynomial.eval₂Hom Polynomial.C (fun v => if v = 0 then Polynomial.X
    else if v = 3 then 1 else 0)

lemma auxiliary_separating_axis {K : Type} [CommRing K] {n : ℕ}
    (lambda : Fin (n+1) → K) (x : Fin (n+(n+1)+1) → K)
    (hx : ∀ j : Fin (n+(n+1)), x j.succ = 0) :
    MvPolynomial.eval x
      (MvPolynomial.map auxiliaryNonzeroEvaluation (auxiliaryHForm lambda)) = x 0 ^ 2 := by
  classical
  simp [auxiliaryHForm,auxiliaryNonzeroEvaluation,MvPolynomial.eval_map,
    hx,map_sum]

lemma auxiliary_constant_evaluations {K : Type} [CommRing K] {n : ℕ}
    (F : Fin (n+1) → MvPolynomial (Fin n) K) (c alpha : Fin n → K)
    (i : Fin (n+(n+1))) :
    auxiliaryPerturbationEvaluation.comp
      (MvPolynomial.C : K →+* MvPolynomial (Fin 4) K) = Polynomial.C ∧
    MvPolynomial.map auxiliaryPerturbationEvaluation (auxiliaryEquation F c alpha i) =
      MvPolynomial.map Polynomial.C
        (MvPolynomial.map auxiliaryNonzeroEvaluation (auxiliaryEquation F c alpha i)) := by
  classical
  have hC : auxiliaryPerturbationEvaluation.comp
      (MvPolynomial.C : K →+* MvPolynomial (Fin 4) K) = Polynomial.C := by
    ext z
    simp [auxiliaryPerturbationEvaluation]
  refine ⟨hC,?_⟩
  unfold auxiliaryEquation
  generalize Fin.cast (Nat.add_comm _ _) i = j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp only [Fin.addCases_left,map_sub,MvPolynomial.map_X,
      MvPolynomial.map_rename,MvPolynomial.map_map]
    congr 2
    apply congrArg (fun f => MvPolynomial.map f (F j))
    ext z
    simp [auxiliaryPerturbationEvaluation,auxiliaryNonzeroEvaluation]
  · simp [Fin.addCases_right,auxiliaryPerturbationEvaluation,
      auxiliaryNonzeroEvaluation]

lemma auxiliary_H_evaluations {K : Type} [CommRing K] {n : ℕ}
    (lambda : Fin (n+1) → K) :
    MvPolynomial.map auxiliaryPerturbationEvaluation (auxiliaryHForm lambda) =
      MvPolynomial.map Polynomial.C
        (MvPolynomial.map auxiliaryNonzeroEvaluation (auxiliaryHForm lambda)) := by
  classical
  simp [auxiliaryHForm,auxiliaryPerturbationEvaluation,
    auxiliaryNonzeroEvaluation,map_sum]

lemma auxiliary_resultant_ne_zero {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {n : ℕ} (F : Fin (n+1) → MvPolynomial (Fin n) K) (c alpha : Fin n → K)
    (lambda : Fin (n+1) → K) (degrees : Fin (n+(n+1)) → ℕ)
    (hdegrees : ∀ i, 0 < degrees i ∧
      (auxiliaryEquation F c alpha i).totalDegree ≤ degrees i) :
    auxiliaryResultant F c alpha lambda degrees ≠ 0 := by
  classical
  let G : Fin (n+(n+1)) → MvPolynomial (Fin (n+(n+1)+1)) K := fun i =>
    MvPolynomial.map auxiliaryNonzeroEvaluation
      (homogenizeAll (degrees i) (auxiliaryEquation F c alpha i))
  let H : MvPolynomial (Fin (n+(n+1)+1)) K :=
    MvPolynomial.map auxiliaryNonzeroEvaluation (auxiliaryHForm lambda)
  have hG (i : Fin (n+(n+1))) : (G i).IsHomogeneous (degrees i) :=
    (auxiliary_homogenize_homogeneous _ _ (hdegrees i).2).map _
  have hH : H.IsHomogeneous 2 := (auxiliary_separating_homogeneous lambda).map _
  have hnonzero := coordinate_partial_perturbation_ne_zero degrees
    (fun i => (hdegrees i).1) 2 (by omega) G hG H hH
    (auxiliary_separating_axis lambda)
  intro hz
  apply hnonzero
  have he := congrArg auxiliaryPerturbationEvaluation hz
  rw [map_zero] at he
  unfold auxiliaryResultant at he
  rw [partial_resultant_map] at he
  convert he using 1
  apply congrArg (homogeneousResultant (Fin.lastCases 2 degrees))
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.lastCases_last,H,auxiliary_H_evaluations]
  · simp only [Fin.lastCases_castSucc,auxiliaryPerturbedEquation,map_add,
      map_mul,MvPolynomial.map_C,map_pow,MvPolynomial.map_X]
    have hhom :
        MvPolynomial.map auxiliaryPerturbationEvaluation
          (homogenizeAll (degrees j) (auxiliaryEquation F c alpha j)) =
        MvPolynomial.map Polynomial.C (G j) := by
      simp only [G,homogenizeAll_coefficient_map]
      rw [(auxiliary_constant_evaluations F c alpha j).2]
    rw [hhom]
    simp [auxiliaryPerturbationEvaluation]

end APSCounting893.Main
end Component_16

section Component_17
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma sampled_resultant_nonzero_proof (I : ReducedCircuit) (theta : SampleTuple I) :
    rationalSampledResultant I theta ≠ 0 := by
  let s := rationalSampleCoordinates I theta
  let F : Fin (I.n+1) → MvPolynomial (Fin I.n) ℚ :=
    fun j => circuitPolynomials .rational I.C (Fin.cast I.outputCount.symm j)
  let f : ℚ →+* ℂ := algebraMap ℚ ℂ
  have hdegrees (i : Fin (I.n+(I.n+1))) :
      0 < I.homogenizingDegrees i ∧
      (auxiliaryEquation (fun j => MvPolynomial.map f (F j))
        (fun j => f (s.1 j)) (fun j => f (s.2.1 j)) i).totalDegree ≤
          I.homogenizingDegrees i := by
    refine ⟨(sampled_degree_gate_bound I i).1,?_⟩
    rw [← auxiliaryEquation_map f F s.1 s.2.1 i]
    exact (coefficientMap_totalDegree_le _ _).trans (sampled_rational_affine_degree I s.1 s.2.1 i)
  have hn := auxiliary_resultant_ne_zero
    (fun j => MvPolynomial.map f (F j))
    (fun j => f (s.1 j)) (fun j => f (s.2.1 j)) (fun j => f (s.2.2 j))
    I.homogenizingDegrees hdegrees
  intro hz
  apply hn
  rw [← auxiliaryResultant_map f F s.1 s.2.1 s.2.2 I.homogenizingDegrees]
  change MvPolynomial.map f (rationalSampledResultant I theta) = 0
  rw [hz,map_zero]

end APSCounting893.Main
end Component_17

open APSCounting893.Main
theorem solution (I : APSCounting893.Main.ReducedCircuit) (theta : APSCounting893.Main.SampleTuple I) : APSCounting893.Main.rationalSampledResultant I theta ≠ 0 := by
  exact sampled_resultant_nonzero_proof I theta

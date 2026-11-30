-- Prove2me | solution 1 for APSCounting893.Main.canonical_root_truncation_evaluation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T02:49:05.983288+00:00
-- url     : https://prove2.me/submissions/88e9e393-41e6-4ac6-a540-95eb11fe7f07

import Definitions.hex_0d.hex_4e.Def_APSCounting893_Main_PolynomialSystemNormalizationData
import Definitions.hex_cb.hex_96.Def_APSCounting893_Main_ResultantHomotopyInitialData
import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Finsupp.Basic
import Theorems.hex_02.hex_92.Thm_APSCounting893_Main_actual_homotopy_root_truncation_evaluation_with_retained_oracle
import Theorems.hex_26.hex_22.Thm_APSCounting893_Main_canonical_normalization_dictionary
import Theorems.hex_cc.hex_63.Thm_APSCounting893_Main_degree_initial_sets_properties
import Theorems.hex_44.hex_a2.Thm_APSCounting893_Main_initial_system_jacobian_nonsingular
import Theorems.hex_f4.hex_6a.Thm_APSCounting893_Main_initial_system_roots_all_extensions
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main
lemma initialAffineLinearForm_totalDegree {n : ℕ} (k : ℚ) :
    (initialAffineLinearForm (n:=n) k).totalDegree ≤ 1 := by
  classical
  unfold initialAffineLinearForm
  apply (MvPolynomial.totalDegree_add _ _).trans
  apply max_le (by rw [MvPolynomial.totalDegree_C];omega)
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i hi
  exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C,MvPolynomial.totalDegree_X])
lemma initialAffineSystemEquation_totalDegree {n : ℕ} (A : Finset ℚ) :
    (initialAffineSystemEquation (n:=n) A).totalDegree ≤ A.card := by
  classical
  apply (MvPolynomial.totalDegree_finsetProd A _).trans
  exact (Finset.sum_le_sum (fun k hk=>initialAffineLinearForm_totalDegree k)).trans_eq (by simp)

end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
namespace APSCounting893.Main
lemma canonical_initial_system_properties (d : ℕ → ℕ) (n D : ℕ)
    (u : (k : Fin n) → Fin (d k.val)) (hBound : ∀ k : Fin n,d k.val ≤ D) :
    let selected : Fin n → ℚ:=fun k=>((degreeOffset d k.val+(u k).val+1 : ℕ) : ℚ)
    let r:=initialRootCoordinates selected
    let A : Fin n → Finset ℚ:=fun k=>degreeInitialSet d k.val
    (∀ k,(initialAffineSystemEquation (n:=n) (A k)).totalDegree ≤ D) ∧
    (∀ k,MvPolynomial.eval r (initialAffineSystemEquation (A k))=0) ∧
    (Matrix.of (fun k l : Fin n=>MvPolynomial.eval r
      (MvPolynomial.pderiv l (initialAffineSystemEquation (A k))))).det≠0 := by
  classical
  dsimp only
  let selected : Fin n → ℚ:=fun k=>((degreeOffset d k.val+(u k).val+1 : ℕ) : ℚ)
  let A : Fin n → Finset ℚ:=fun k=>degreeInitialSet d k.val
  have hProps:=degree_initial_sets_properties d
  have hDisjoint : ∀ k l : Fin n,k≠l → Disjoint (A k) (A l) := by
    intro k l hkl
    exact hProps.2.1 k.val l.val (fun he=>hkl (Fin.ext he))
  have hMember : ∀ k,selected k∈A k:=fun k=>hProps.2.2.1 k.val (u k)
  refine ⟨?_,?_,?_⟩
  · intro k
    exact (initialAffineSystemEquation_totalDegree (A k)).trans
      ((hProps.1 k.val).le.trans (hBound k))
  · have hh:=(initial_system_roots_all_extensions (K:=ℚ) A hDisjoint).1
      (initialRootCoordinates selected)
    have hRoot:=hh.mpr ⟨selected,hMember,
      by simp only [Algebra.algebraMap_self,RingHom.id_apply]⟩
    simpa only [Algebra.algebraMap_self,MvPolynomial.map_id] using hRoot
  · exact (initial_system_jacobian_nonsingular A hDisjoint selected hMember).2.1
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
namespace APSCounting893.Main
lemma finite_box_digit_packing (B n : ℕ) (hB : 0 < B) (t : Fin (B^n)) :
    let e : Fin n →₀ ℕ:=Finsupp.equivFunOnFinite.symm (fun i=>t.val/B^i.val%B)
    (∀ i,e i < B) ∧ (∑ i : Fin n,e i*B^i.val)=t.val := by
  classical
  dsimp only
  constructor
  · intro i
    exact Nat.mod_lt _ hB
  · have hDigit (i : Fin n) :
        ((finFunctionFinEquiv (m:=B) (n:=n)).symm t i).val=t.val/B^i.val%B:=rfl
    have hCode : (∑ i : Fin n,
        ((finFunctionFinEquiv (m:=B) (n:=n)).symm t i).val*B^i.val)=t.val :=
      (finFunctionFinEquiv_apply ((finFunctionFinEquiv (m:=B) (n:=n)).symm t)).symm.trans
        (congrArg Fin.val (Equiv.apply_symm_apply finFunctionFinEquiv t))
    simpa only [hDigit,Finsupp.equivFunOnFinite_symm_apply_apply] using hCode
end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
namespace APSCounting893.Main
noncomputable def polynomialAtParameter {K : Type} [CommRing K] (n : ℕ) :
    Polynomial K →+* MvPolynomial (Fin (n+1)) K :=
  Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)
noncomputable def flattenPolynomialParameter {K : Type} [CommRing K] {n : ℕ}
    (p : MvPolynomial (Fin n) (Polynomial K)) : MvPolynomial (Fin (n+1)) K :=
  MvPolynomial.eval₂Hom (polynomialAtParameter n) (fun j=>MvPolynomial.X j.succ) p
end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def formulaNodeCode (x : Word) (path : List ℕ) : Word := encPair encBits (encList encNat) (x,path)
lemma native_formulaNodeCode : ComputableTidilyInPolyTime (fun p : Word × List ℕ=>formulaNodeCode p.1 p.2) (encPair encBits (encList encNat)) encBits := encode (encPair encBits (encList encNat))
end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma canonical_root_truncation_evaluation_proof
    (F m T d M a I : Word → ℕ) (degree : Word × ℕ → ℕ)
    (coeffMag coeffSign coeffDen : Word × (ℕ × ℕ) → Word) (j c h : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c h x.length)
    (hm : ComputableTidilyInPolyTime m encBits encNat)
    (hT : ComputableTidilyInPolyTime T encBits encNat)
    (hd : ComputableTidilyInPolyTime d encBits encNat)
    (hM : ComputableTidilyInPolyTime M encBits encNat)
    (ha : ComputableTidilyInPolyTime a encBits encNat)
    (hI : ComputableTidilyInPolyTime I encBits encNat)
    (hDegree : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat)
    (hCoeffMag : ComputableTidilyInPolyTime coeffMag (encPair encBits (encPair encNat encNat)) encBits)
    (hCoeffSign : ComputableTidilyInPolyTime coeffSign (encPair encBits (encPair encNat encNat)) encBits)
    (hCoeffDen : ComputableTidilyInPolyTime coeffDen (encPair encBits (encPair encNat encNat)) encBits)
    (hCoeffPositive : ∀ x k t,0 < F (coeffDen (x,(k,t)))) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+334873) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 161 true++x)=F x) ∧
      ∀ (x : Word) (hLength : m x+2 ≤ x.length)
        (hPositiveDegrees : ∀ k : Fin (m x+1),0 < degree (x,k.val))
        (hDegrees : ∀ k : Fin (m x+1),degree (x,k.val) ≤ d x)
        (hTuple : T x < ∏ k : Fin (m x+1),degree (x,k.val))
        (V : Fin (m x+1) → MvPolynomial (Fin (m x+1)) ℚ)
        (rho : Fin (m x+1) → PowerSeries ℚ) (i : Fin (m x+1)),
        I x=i.val →
        (∀ k,(V k).totalDegree ≤ d x) →
        (∀ (k : Fin (m x+1)) (t : Fin ((d x+2)^(m x+1))),
          (if (F (coeffSign (x,(k.val,t.val)))).testBit 0 then
            -(F (coeffMag (x,(k.val,t.val))) : ℚ) else (F (coeffMag (x,(k.val,t.val))) : ℚ))/
            (F (coeffDen (x,(k.val,t.val))) : ℚ)=
              (V k).coeff (Finsupp.equivFunOnFinite.symm (fun l=>t.val/(d x+2)^l.val%(d x+2)))) →
        let u:=(finPiFinEquiv (n:=fun k : Fin (m x+1)=>degree (x,k.val))).symm ⟨T x,hTuple⟩
        let r:=initialRootCoordinates (fun k : Fin (m x+1)=>
          ((degreeOffset (fun l=>degree (x,l)) k.val+(u k).val+1 : ℕ) : ℚ))
        let A : Fin (m x+1) → Finset ℚ:=fun k=>degreeInitialSet (fun l=>degree (x,l)) k.val
        (∀ k,PowerSeries.constantCoeff (rho k)=r k) →
        (∀ k,MvPolynomial.aeval rho
          ((1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (initialAffineSystemEquation (A k))+
            MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (V k))=0) →
        rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=
          Polynomial.eval (a x : ℚ) (PowerSeries.trunc (M x+1) (rho i)) := by
  obtain ⟨J,coeff,root,cj,dj,hJ,hJHeight,hJPos,hJCarry,hCoeff,hRoot,hDictionary⟩:=
    canonical_normalization_dictionary F m T d degree coeffMag coeffSign coeffDen j c h
      hBits hHeight hm hT hd hDegree hCoeffMag hCoeffSign hCoeffDen hCoeffPositive
  let rootSource : Word → Word:=fun x=>root (x,I x)
  have hRootSource : ComputableTidilyInPolyTime rootSource encBits encBits:=
    hRoot.comp ((id' (encIn:=encBits)).prod hI)
  obtain ⟨G,C,D,hG,hGHeight,hGPos,hGCarry,hValue⟩:=
    actual_homotopy_root_truncation_evaluation_with_retained_oracle J (fun x=>m x+1)
      d M a I rootSource coeff (j+209448) cj dj hJ hJHeight hJPos
      (binary_add' hm (const 1)) hd hM ha hI hRootSource hCoeff
  refine ⟨G,C,D,?_,hGHeight,hGPos,?_,?_⟩
  · have hLevel : j+209448+125425=j+334873:=by omega
    rw [hLevel] at hG
    exact hG
  · intro x
    exact (hGCarry (List.replicate 99 true++x)).trans (hJCarry x)
  · intro x hLength hPositiveDegrees hDegrees hTuple V rho i hIndex hV hCoefficients
    dsimp only
    let u:=(finPiFinEquiv (n:=fun k : Fin (m x+1)=>degree (x,k.val))).symm ⟨T x,hTuple⟩
    let r:=initialRootCoordinates (fun k : Fin (m x+1)=>
      ((degreeOffset (fun l=>degree (x,l)) k.val+(u k).val+1 : ℕ) : ℚ))
    let A : Fin (m x+1) → Finset ℚ:=fun k=>degreeInitialSet (fun l=>degree (x,l)) k.val
    intro hConst hRootEquation
    have hData:=hDictionary x hLength hPositiveDegrees hDegrees hTuple V hV hCoefficients
    have hInitial:=canonical_initial_system_properties (fun l=>degree (x,l)) (m x+1) (d x) u hDegrees
    have hInitialCoordinate : rationalNodeValue J (rootSource x)=r i := by
      change rationalNodeValue J (root (x,I x))=_
      rw [hIndex]
      exact hData.1 i
    apply hValue x (fun k=>initialAffineSystemEquation (A k)) V r rho i
      hLength hIndex hInitial.1 hV hInitial.2.1 hInitial.2.2 hConst hRootEquation hInitialCoordinate
    intro k t
    let e : Fin (m x+2) →₀ ℕ:=
      Finsupp.equivFunOnFinite.symm (fun l=>t.val/(d x+2)^l.val%(d x+2))
    have hDigits:=finite_box_digit_packing (d x+2) (m x+2) (by omega) t
    change (∀ l,e l < d x+2) ∧ (∑ l : Fin (m x+2),e l*(d x+2)^l.val)=t.val at hDigits
    have hh:=hData.2 k e hDigits.1
    rw [hDigits.2] at hh
    exact hh
end APSCounting893.Main
end Component_5

open APSCounting893.Main
open Turing.MultiTapeTM
theorem solution
    (F m T d M a I : Word → ℕ) (degree : Word × ℕ → ℕ)
    (coeffMag coeffSign coeffDen : Word × (ℕ × ℕ) → Word) (j c h : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c h x.length)
    (hm : ComputableTidilyInPolyTime m encBits encNat)
    (hT : ComputableTidilyInPolyTime T encBits encNat)
    (hd : ComputableTidilyInPolyTime d encBits encNat)
    (hM : ComputableTidilyInPolyTime M encBits encNat)
    (ha : ComputableTidilyInPolyTime a encBits encNat)
    (hI : ComputableTidilyInPolyTime I encBits encNat)
    (hDegree : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat)
    (hCoeffMag : ComputableTidilyInPolyTime coeffMag (encPair encBits (encPair encNat encNat)) encBits)
    (hCoeffSign : ComputableTidilyInPolyTime coeffSign (encPair encBits (encPair encNat encNat)) encBits)
    (hCoeffDen : ComputableTidilyInPolyTime coeffDen (encPair encBits (encPair encNat encNat)) encBits)
    (hCoeffPositive : ∀ x k t,0 < F (coeffDen (x,(k,t)))) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+334873) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 161 true++x)=F x) ∧
      ∀ (x : Word) (hLength : m x+2 ≤ x.length)
        (hPositiveDegrees : ∀ k : Fin (m x+1),0 < degree (x,k.val))
        (hDegrees : ∀ k : Fin (m x+1),degree (x,k.val) ≤ d x)
        (hTuple : T x < ∏ k : Fin (m x+1),degree (x,k.val))
        (V : Fin (m x+1) → MvPolynomial (Fin (m x+1)) ℚ)
        (rho : Fin (m x+1) → PowerSeries ℚ) (i : Fin (m x+1)),
        I x=i.val →
        (∀ k,(V k).totalDegree ≤ d x) →
        (∀ (k : Fin (m x+1)) (t : Fin ((d x+2)^(m x+1))),
          (if (F (coeffSign (x,(k.val,t.val)))).testBit 0 then
            -(F (coeffMag (x,(k.val,t.val))) : ℚ) else (F (coeffMag (x,(k.val,t.val))) : ℚ))/
            (F (coeffDen (x,(k.val,t.val))) : ℚ)=
              (V k).coeff (Finsupp.equivFunOnFinite.symm (fun l=>t.val/(d x+2)^l.val%(d x+2)))) →
        let u:=(finPiFinEquiv (n:=fun k : Fin (m x+1)=>degree (x,k.val))).symm ⟨T x,hTuple⟩
        let r:=initialRootCoordinates (fun k : Fin (m x+1)=>
          ((degreeOffset (fun l=>degree (x,l)) k.val+(u k).val+1 : ℕ) : ℚ))
        let A : Fin (m x+1) → Finset ℚ:=fun k=>degreeInitialSet (fun l=>degree (x,l)) k.val
        (∀ k,PowerSeries.constantCoeff (rho k)=r k) →
        (∀ k,MvPolynomial.aeval rho
          ((1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (initialAffineSystemEquation (A k))+
            MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (V k))=0) →
        rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=
          Polynomial.eval (a x : ℚ) (PowerSeries.trunc (M x+1) (rho i)) := by
  exact canonical_root_truncation_evaluation_proof F m T d M a I degree coeffMag coeffSign coeffDen j c h hBits hHeight hm hT hd hM ha hI hDegree hCoeffMag hCoeffSign hCoeffDen hCoeffPositive

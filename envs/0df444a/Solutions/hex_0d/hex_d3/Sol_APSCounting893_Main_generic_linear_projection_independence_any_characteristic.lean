-- Prove2me | solution 1 for APSCounting893.Main.generic_linear_projection_independence_any_characteristic
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T10:45:12.363411+00:00
-- url     : https://prove2.me/submissions/d0559ed2-1bdf-49fa-878c-a35e48956a38

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Localization.FractionRing
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
lemma polynomial_deformation_injective {R S : Type} [CommRing R] [CommRing S] [IsDomain S]
    (phi : Polynomial R →+* Polynomial S) (psi : R →+* S)
    (hpsi : Function.Injective psi) (hX : phi Polynomial.X=Polynomial.X)
    (hZero : ∀ p : Polynomial R,(phi p).eval 0=psi (p.eval 0)) :
    Function.Injective phi := by
  have hKill : ∀ d : ℕ, ∀ p : Polynomial R,p.natDegree=d → phi p=0 → p=0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro p hd hp
      have hCoeff : p.coeff 0=0 := by
        apply hpsi
        rw [map_zero]
        have h := hZero p
        rw [hp,Polynomial.eval_zero] at h
        simpa only [Polynomial.eval_zero,Polynomial.coeff_zero,←Polynomial.coeff_zero_eq_eval_zero] using h.symm
      by_cases hDegree : p.natDegree=0
      · rw [Polynomial.eq_C_of_natDegree_eq_zero hDegree,hCoeff,Polynomial.C_0]
      · have hFactor : Polynomial.X*p.divX=p := by
          simpa only [hCoeff,Polynomial.C_0,add_zero] using Polynomial.X_mul_divX_add p
        have hDiv : phi p.divX=0 := by
          have h := congrArg phi hFactor
          rw [map_mul,hX,hp] at h
          exact (mul_eq_zero.mp h).resolve_left Polynomial.X_ne_zero
        have hDivZero := ih p.divX.natDegree (by
          rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one,←hd]
          omega) p.divX rfl hDiv
        rw [←hFactor,hDivZero,mul_zero]
  apply (injective_iff_map_eq_zero phi).mpr
  intro p hp
  exact hKill p.natDegree p rfl hp
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
noncomputable def polynomialMvPolynomialCommute (R : Type) [CommRing R] (σ : Type) :
    MvPolynomial σ (Polynomial R) ≃+* Polynomial (MvPolynomial σ R) :=
  ((MvPolynomial.mapEquiv σ (MvPolynomial.uniqueAlgEquiv R Unit).symm.toRingEquiv).trans
    (MvPolynomial.commAlgEquiv R σ Unit).toRingEquiv).trans
      (MvPolynomial.uniqueAlgEquiv (MvPolynomial σ R) Unit).toRingEquiv
lemma polynomialMvPolynomialCommute_X (R : Type) [CommRing R] (σ : Type) (i : σ) :
    polynomialMvPolynomialCommute R σ (MvPolynomial.X i)=Polynomial.C (MvPolynomial.X i) := by
  simp [polynomialMvPolynomialCommute,MvPolynomial.uniqueAlgEquiv_apply]
lemma polynomialMvPolynomialCommute_C_X (R : Type) [CommRing R] (σ : Type) :
    polynomialMvPolynomialCommute R σ (MvPolynomial.C Polynomial.X)=Polynomial.X := by
  simp [polynomialMvPolynomialCommute,MvPolynomial.uniqueAlgEquiv_apply,
    MvPolynomial.uniqueAlgEquiv_symm_apply]
lemma polynomialMvPolynomialCommute_C_C (R : Type) [CommRing R] (σ : Type) (a : R) :
    polynomialMvPolynomialCommute R σ (MvPolynomial.C (Polynomial.C a))=
      Polynomial.C (MvPolynomial.C a) := by
  simp [polynomialMvPolynomialCommute,MvPolynomial.uniqueAlgEquiv_apply,
    MvPolynomial.uniqueAlgEquiv_symm_apply]
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma polynomialMvPolynomialCommute_map_C (R : Type) [CommRing R] (σ : Type)
    (p : MvPolynomial σ R) :
    polynomialMvPolynomialCommute R σ (MvPolynomial.map Polynomial.C p)=Polynomial.C p := by
  have h : (polynomialMvPolynomialCommute R σ).toRingHom.comp (MvPolynomial.map Polynomial.C)=
      (Polynomial.C : MvPolynomial σ R →+* Polynomial (MvPolynomial σ R)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply,MvPolynomial.map_C]
      exact polynomialMvPolynomialCommute_C_C R σ a
    · intro i
      simp only [RingHom.comp_apply,MvPolynomial.map_X]
      exact polynomialMvPolynomialCommute_X R σ i
  exact congrArg (fun f : MvPolynomial σ R →+* Polynomial (MvPolynomial σ R) => f p) h
lemma polynomial_deformation_independence {K E σ : Type} [CommRing K] [CommRing E] [IsDomain E] [Algebra K E]
    (u : σ → Polynomial E)
    (hInd : AlgebraicIndependent K (fun i => (u i).eval 0)) :
    Function.Injective (MvPolynomial.eval₂Hom (Polynomial.mapRingHom (algebraMap K E)) u) := by
  let e := polynomialMvPolynomialCommute K σ
  let f := MvPolynomial.eval₂Hom (Polynomial.mapRingHom (algebraMap K E)) u
  let phi := f.comp e.symm.toRingHom
  let psi := (MvPolynomial.aeval (R:=K) (fun i => (u i).eval 0)).toRingHom
  have hEC (p : MvPolynomial σ K) : e.symm (Polynomial.C p)=MvPolynomial.map Polynomial.C p := by
    apply e.injective
    rw [e.apply_symm_apply]
    exact (polynomialMvPolynomialCommute_map_C K σ p).symm
  have hEX : e.symm Polynomial.X=MvPolynomial.C Polynomial.X := by
    apply e.injective
    rw [e.apply_symm_apply]
    exact (polynomialMvPolynomialCommute_C_X K σ).symm
  have hX : phi Polynomial.X=Polynomial.X := by
    change f (e.symm Polynomial.X)=Polynomial.X
    rw [hEX]
    simp [f]
  have hReduce : (Polynomial.evalRingHom (0:E)).comp f=
      psi.comp (MvPolynomial.map (Polynomial.evalRingHom (0:K))) := by
    apply MvPolynomial.ringHom_ext
    · intro p
      simpa [f,psi,MvPolynomial.aeval_def,Polynomial.eval_map] using
        Polynomial.eval₂_at_apply (p:=p) (algebraMap K E) 0
    · intro i
      simp [f,psi]
  have hReduceC (p : MvPolynomial σ K) :
      (f (MvPolynomial.map Polynomial.C p)).eval 0=psi p := by
    have h := congrArg (fun g : MvPolynomial σ (Polynomial K) →+* E =>
      g (MvPolynomial.map Polynomial.C p)) hReduce
    have hC : (Polynomial.evalRingHom (0:K)).comp Polynomial.C=RingHom.id K := by
      ext a
      simp
    change (f (MvPolynomial.map Polynomial.C p)).eval 0=
      psi (MvPolynomial.map (Polynomial.evalRingHom (0:K)) (MvPolynomial.map Polynomial.C p)) at h
    rw [MvPolynomial.map_map,hC,MvPolynomial.map_id] at h
    exact h
  have hZero : ∀ p : Polynomial (MvPolynomial σ K),(phi p).eval 0=psi (p.eval 0) := by
    have h : (Polynomial.evalRingHom (0:E)).comp phi=
        psi.comp (Polynomial.evalRingHom (0:MvPolynomial σ K)) := by
      apply Polynomial.ringHom_ext
      · intro p
        change (f (e.symm (Polynomial.C p))).eval 0=psi ((Polynomial.C p).eval 0)
        rw [hEC,Polynomial.eval_C]
        exact hReduceC p
      · change (phi Polynomial.X).eval 0=psi (Polynomial.X.eval 0)
        rw [hX]
        simp
    intro p
    exact congrArg (fun g : Polynomial (MvPolynomial σ K) →+* E => g p) h
  have hPhi := polynomial_deformation_injective phi psi hInd hX hZero
  intro p q hpq
  apply e.injective
  apply hPhi
  change f (e.symm (e p))=f (e.symm (e q))
  simpa only [e.symm_apply_apply] using hpq
end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
noncomputable def genericPolynomialDeformation {R σ : Type} [CommRing R] (a : σ → R) :
    MvPolynomial σ R →+* Polynomial (MvPolynomial σ R) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (fun i => Polynomial.C (MvPolynomial.C (a i))+Polynomial.X*Polynomial.C (MvPolynomial.X i))
lemma generic_polynomial_deformation_injective {R σ : Type} [CommRing R] (a : σ → R) :
    Function.Injective (genericPolynomialDeformation a) := by
  let recover : Polynomial (MvPolynomial σ R) →+* MvPolynomial σ R :=
    (MvPolynomial.eval₂Hom MvPolynomial.C (fun i => MvPolynomial.X i-MvPolynomial.C (a i))).comp
      (Polynomial.evalRingHom 1)
  have h : recover.comp (genericPolynomialDeformation a)=RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [recover,genericPolynomialDeformation]
    · intro i
      simp [recover,genericPolynomialDeformation]
  intro p q hpq
  have h' := congrArg recover hpq
  change (recover.comp (genericPolynomialDeformation a)) p=
    (recover.comp (genericPolynomialDeformation a)) q at h'
  simpa only [h,RingHom.id_apply] using h'
end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] MvPolynomial.algebraMvPolynomial
namespace APSCounting893.Main
lemma independent_constants_over_polynomial_parameters
    {K E σ τ : Type} [CommRing K] [CommRing E] [Algebra K E]
    (f : σ → E) (hf : AlgebraicIndependent K f) :
    AlgebraicIndependent (MvPolynomial τ K) (fun i => MvPolynomial.C (σ:=τ) (f i)) := by
  let phi := (MvPolynomial.aeval (R:=K) f).toRingHom
  let e := (MvPolynomial.commAlgEquiv K σ τ).toRingEquiv
  have hC : phi.comp MvPolynomial.C=algebraMap K E := by
    ext a
    exact MvPolynomial.aeval_C f a
  have h : (MvPolynomial.aeval (R:=MvPolynomial τ K) (fun i => MvPolynomial.C (σ:=τ) (f i))).toRingHom=
      (MvPolynomial.map phi).comp e.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro p
      change MvPolynomial.aeval (R:=MvPolynomial τ K) (fun i => MvPolynomial.C (σ:=τ) (f i)) (MvPolynomial.C p)=_
      rw [MvPolynomial.aeval_C]
      change MvPolynomial.map (algebraMap K E) p=MvPolynomial.map phi
        (MvPolynomial.commAlgEquiv K σ τ (MvPolynomial.C p))
      rw [MvPolynomial.commAlgEquiv_C,MvPolynomial.map_map,hC]
    · intro i
      change MvPolynomial.aeval (R:=MvPolynomial τ K) (fun i => MvPolynomial.C (σ:=τ) (f i)) (MvPolynomial.X i)=_
      rw [MvPolynomial.aeval_X]
      change MvPolynomial.C (f i)=MvPolynomial.map phi
        (MvPolynomial.commAlgEquiv K σ τ (MvPolynomial.X i))
      rw [MvPolynomial.commAlgEquiv_X,MvPolynomial.map_C]
      congr 1
      exact (MvPolynomial.aeval_X f i).symm
  change Function.Injective (MvPolynomial.aeval (R:=MvPolynomial τ K)
    (fun i => MvPolynomial.C (σ:=τ) (f i))).toRingHom
  rw [h,RingHom.coe_comp]
  exact (MvPolynomial.map_injective phi hf).comp e.injective
end APSCounting893.Main
end Component_4

section Component_5
namespace APSCounting893.Main
noncomputable def genericLinearValues {E : Type} [CommRing E] {m r : ℕ} (f : Fin m → E) :
    Fin r → MvPolynomial (Fin r × Fin m) E :=
  fun i => ∑ a : Fin m, MvPolynomial.X (i,a)*MvPolynomial.C (f a)

end APSCounting893.Main
end Component_5

section Component_6
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] MvPolynomial.algebraMvPolynomial
namespace APSCounting893.Main
open MvPolynomial
lemma generic_polynomial_deformation_map {K E τ : Type} [CommRing K] [CommRing E]
    (gamma : K →+* E) (a : τ → K) (p : MvPolynomial τ K) :
    genericPolynomialDeformation (fun i => gamma (a i)) (MvPolynomial.map gamma p)=
      Polynomial.map (MvPolynomial.map gamma) (genericPolynomialDeformation a p) := by
  have h : (genericPolynomialDeformation (fun i => gamma (a i))).comp (MvPolynomial.map gamma)=
      (Polynomial.mapRingHom (MvPolynomial.map gamma)).comp (genericPolynomialDeformation a) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [genericPolynomialDeformation]
    · intro i
      simp [genericPolynomialDeformation]
  exact congrArg (fun f : MvPolynomial τ K →+* Polynomial (MvPolynomial τ E) => f p) h
lemma generic_linear_first_rows_characteristic_free {K E : Type} [Field K] [Field E]
    [Algebra K E] {m r k : ℕ} (hrk : r≤k) (f : Fin m → E)
    (g : Fin r → Fin m) (hg : AlgebraicIndependent K (f ∘ g)) :
    AlgebraicIndependent (MvPolynomial (Fin k × Fin m) K)
      (fun i : Fin r => genericLinearValues f (Fin.castLE hrk i)) := by
  classical
  let R := MvPolynomial (Fin k × Fin m) K
  let S := MvPolynomial (Fin k × Fin m) E
  let gamma : R →+* S := MvPolynomial.map (algebraMap K E)
  let a : Fin k × Fin m → K := fun b =>
    if h : b.1.val<r then if b.2=g ⟨b.1.val,h⟩ then 1 else 0 else 0
  have ha (i : Fin r) (j : Fin m) : a (Fin.castLE hrk i,j)=if j=g i then 1 else 0 := by
    simp [a,i.isLt]
  let thetaR := genericPolynomialDeformation a
  let thetaS := genericPolynomialDeformation (fun b => algebraMap K E (a b))
  let l : Fin r → S := fun i => genericLinearValues f (Fin.castLE hrk i)
  let u : Fin r → Polynomial S := fun i => thetaS (l i)
  have hu (i : Fin r) : (u i).eval 0=MvPolynomial.C (σ:=Fin k × Fin m) (f (g i)) := by
    simp [u,thetaS,l,genericLinearValues,genericPolynomialDeformation,ha,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_add,apply_ite,ite_mul]
  have hInd : AlgebraicIndependent R (fun i => (u i).eval 0) := by
    have heq : (fun i => (u i).eval 0)=(fun i => MvPolynomial.C (σ:=Fin k × Fin m) (f (g i))) := funext hu
    rw [heq]
    exact independent_constants_over_polynomial_parameters (f ∘ g) hg
  have hDef := polynomial_deformation_independence u hInd
  let fEval : MvPolynomial (Fin r) R →+* S := MvPolynomial.eval₂Hom gamma l
  let fDef : MvPolynomial (Fin r) (Polynomial R) →+* Polynomial S :=
    MvPolynomial.eval₂Hom (Polynomial.mapRingHom gamma) u
  have hfC (p : R) : fEval (MvPolynomial.C p)=gamma p := MvPolynomial.eval₂Hom_C _ _ _
  have hdC (p : Polynomial R) : fDef (MvPolynomial.C p)=Polynomial.map gamma p := MvPolynomial.eval₂Hom_C _ _ _
  have hfX (i : Fin r) : fEval (MvPolynomial.X i)=l i := MvPolynomial.eval₂Hom_X' _ _ _
  have hdX (i : Fin r) : fDef (MvPolynomial.X i)=u i := MvPolynomial.eval₂Hom_X' _ _ _
  have hSquare : thetaS.comp fEval=fDef.comp (MvPolynomial.map thetaR) := by
    apply MvPolynomial.ringHom_ext
    · intro p
      change thetaS (fEval (MvPolynomial.C p))=fDef (MvPolynomial.map thetaR (MvPolynomial.C p))
      rw [hfC,MvPolynomial.map_C,hdC]
      exact generic_polynomial_deformation_map (algebraMap K E) a p
    · intro i
      change thetaS (fEval (MvPolynomial.X i))=fDef (MvPolynomial.map thetaR (MvPolynomial.X i))
      rw [hfX,MvPolynomial.map_X,hdX]
  have hTheta := MvPolynomial.map_injective (σ:=Fin r) thetaR (generic_polynomial_deformation_injective a)
  change Function.Injective fEval
  intro p q hpq
  apply hTheta
  apply hDef
  change fDef (MvPolynomial.map thetaR p)=fDef (MvPolynomial.map thetaR q)
  have h := congrArg thetaS hpq
  change (thetaS.comp fEval) p=(thetaS.comp fEval) q at h
  rwa [hSquare] at h
lemma generic_linear_first_rows_independent_over_parameter_ring_characteristic_free
    {K E : Type} [Field K] [Field E] [Algebra K E] {m r k : ℕ}
    (hrk : r≤k) (f : Fin m → E) (g : Fin r → Fin m)
    (hg : AlgebraicIndependent K (f ∘ g)) :
    let S := MvPolynomial (Fin k × Fin m) E
    let T := FractionRing S
    AlgebraicIndependent (MvPolynomial (Fin k × Fin m) K)
      (fun i : Fin r => algebraMap S T (genericLinearValues f (Fin.castLE hrk i))) := by
  dsimp only
  let S := MvPolynomial (Fin k × Fin m) E
  let T := FractionRing S
  exact (generic_linear_first_rows_characteristic_free hrk f g hg).map'
    (f:=IsScalarTower.toAlgHom (MvPolynomial (Fin k × Fin m) K) S T)
    (IsFractionRing.injective S T)
end APSCounting893.Main
end Component_6

open APSCounting893.Main
attribute [local instance] MvPolynomial.algebraMvPolynomial
theorem solution
    {K E : Type} [Field K] [Field E] [Algebra K E] {m r k : ℕ}
    (hrk : r≤k) (f : Fin m → E) (g : Fin r → Fin m)
    (hg : AlgebraicIndependent K (f ∘ g)) :
    let S := MvPolynomial (Fin k × Fin m) E
    let T := FractionRing S
    AlgebraicIndependent (MvPolynomial (Fin k × Fin m) K)
      (fun i : Fin r => algebraMap S T (∑ j : Fin m, MvPolynomial.X (Fin.castLE hrk i,j)*MvPolynomial.C (f j))) := by
  exact generic_linear_first_rows_independent_over_parameter_ring_characteristic_free hrk f g hg


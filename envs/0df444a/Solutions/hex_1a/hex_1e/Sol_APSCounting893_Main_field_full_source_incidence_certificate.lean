-- Prove2me | solution 1 for APSCounting893.Main.field_full_source_incidence_certificate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T11:15:00.011696+00:00
-- url     : https://prove2.me/submissions/cf14ab8f-9128-4c14-8013-6e926bec436d

import Mathlib
import Theorems.hex_7f.hex_bc.Thm_APSCounting893_Main_rational_incidence_relation_any_characteristic
import Theorems.hex_7c.hex_95.Thm_Algebra_ringKrullDim_eq_toENat_trdeg_of_finiteType
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma coordinate_transcendence_basis_characteristic_free
    {K σ : Type} [Field K] [Fintype σ] (P : Ideal (MvPolynomial σ K)) [P.IsPrime]
    (r : ℕ) (hDim : ringKrullDim (MvPolynomial σ K ⧸ P)=((r:ℕ∞):WithBot ℕ∞)) :
    ∃ g : Fin r → σ,Function.Injective g ∧
      AlgebraicIndependent K (fun i => Ideal.Quotient.mk P (MvPolynomial.X (g i))) := by
  classical
  let B := MvPolynomial σ K ⧸ P
  let v : σ → B := fun i => Ideal.Quotient.mk P (MvPolynomial.X i)
  have hEval : MvPolynomial.aeval (R:=K) v=Ideal.Quotient.mkₐ K P := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [MvPolynomial.aeval_X]
    rfl
  have hGen : Algebra.adjoin K (Set.range v)=⊤ := by
    rw [←MvPolynomial.aeval_range,hEval]
    apply top_unique
    intro b hb
    exact Ideal.Quotient.mkₐ_surjective K P b
  let A := Algebra.adjoin K (Set.range v)
  letI : Algebra.IsAlgebraic A B := by
    constructor
    intro b
    let a : A := ⟨b,by rw [show A=⊤ from hGen];trivial⟩
    exact isAlgebraic_algebraMap a
  obtain ⟨t,ht,hBasis⟩ := exists_isTranscendenceBasis_subset (R:=K) (A:=B) (Set.range v)
  have htFin : t.Finite := (Set.finite_range v).subset ht
  letI : Fintype t := htFin.fintype
  have hCard : Fintype.card t=r := by
    have h := Algebra.ringKrullDim_eq_toENat_trdeg_of_finiteType K B
    rw [←hBasis.cardinalMk_eq_trdeg,Cardinal.mk_fintype,Cardinal.toENat_nat] at h
    exact_mod_cast h.symm.trans hDim
  let e : Fin r ≃ t := Fintype.equivOfCardEq (by simpa using hCard.symm)
  have hPre (i : Fin r) : ∃ j : σ,v j=(e i).val := ht (e i).property
  choose g hg using hPre
  have hIndependent : AlgebraicIndependent K (v ∘ g) := by
    have h := hBasis.1.comp e e.injective
    have heq : (fun i => (e i).val)=v ∘ g := by
      funext i
      exact (hg i).symm
    change AlgebraicIndependent K (fun i => (e i).val) at h
    rw [heq] at h
    exact h
  refine ⟨g,?_,hIndependent⟩
  intro i j hij
  apply hIndependent.injective
  exact congrArg v hij
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma output_algebra_coordinate_basis {K : Type} [Field K] {n m r : ℕ}
    (F : Fin m → MvPolynomial (Fin n) K)
    (hdim : ringKrullDim (Algebra.adjoin K (Set.range F))=((r:ℕ∞):WithBot ℕ∞)) :
    ∃ g : Fin r → Fin m,Function.Injective g ∧ AlgebraicIndependent K (F ∘ g) := by
  classical
  let S := MvPolynomial (Fin m) K
  let R := MvPolynomial (Fin n) K
  let P : Ideal S := RingHom.ker (MvPolynomial.aeval F).toRingHom
  letI : P.IsPrime := RingHom.ker_isPrime _
  have hPdim : ringKrullDim (S ⧸ P)=((r:ℕ∞):WithBot ℕ∞) := by
    have h := (Ideal.quotientKerEquivRange (MvPolynomial.aeval (R:=K) F)).toRingEquiv.ringKrullDim
    rw [MvPolynomial.aeval_range] at h
    exact h.trans hdim
  obtain ⟨g,hg,hQuot⟩ := coordinate_transcendence_basis_characteristic_free P r hPdim
  let phi : (S ⧸ P) →ₐ[K] R := Ideal.Quotient.liftₐ P (MvPolynomial.aeval F) (fun p hp => hp)
  have hphi (p : S) : phi (Ideal.Quotient.mk P p)=MvPolynomial.aeval F p := rfl
  have hinj : Function.Injective phi := by
    apply (injective_iff_map_eq_zero phi.toRingHom).mpr
    intro x hx
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  refine ⟨g,hg,?_⟩
  have h := hQuot.map' hinj
  have heq : (phi ∘ (fun i => Ideal.Quotient.mk P (MvPolynomial.X (g i))))=F ∘ g := by
    funext i
    rw [Function.comp_apply,hphi,MvPolynomial.aeval_X]
    rfl
  rwa [heq] at h
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000
set_option maxSynthPendingDepth 5
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

lemma coordinate_algebraic_over_ratio_field {K E σ : Type} [Field K] [Field E] [Algebra K E]
    [Fintype σ] (v : σ → E) (j : σ) (hj : v j ≠ 0)
    (p : MvPolynomial σ K) (hp : MvPolynomial.aeval v p=0)
    (hp0 : MvPolynomial.eval (0 : σ → K) p ≠ 0) :
    IsAlgebraic (IntermediateField.adjoin K (Set.range (fun i => v i / v j))) (v j) := by
  classical
  let R := IntermediateField.adjoin K (Set.range (fun i => v i / v j))
  let w : σ → R := fun i => ⟨v i / v j,IntermediateField.subset_adjoin K _ (Set.mem_range_self i)⟩
  let phi : MvPolynomial σ K →+* Polynomial R := MvPolynomial.eval₂Hom
    (Polynomial.C.comp (algebraMap K R)) (fun i => Polynomial.C (w i)*Polynomial.X)
  let Q := phi p
  have hzero : (Polynomial.evalRingHom (0 : R)).comp phi = (algebraMap K R).comp (MvPolynomial.eval (0 : σ → K)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [phi]
    · intro i
      simp [phi]
  have hQ : Q ≠ 0 := by
    intro hz
    have hh := congrArg (fun f : MvPolynomial σ K →+* R => f p) hzero
    change Q.eval 0 = algebraMap K R (MvPolynomial.eval (0 : σ → K) p) at hh
    rw [hz,Polynomial.eval_zero] at hh
    apply hp0
    exact (algebraMap K R).injective (by simpa using hh.symm)
  let psi : Polynomial R →+* E := Polynomial.eval₂RingHom (algebraMap R E) (v j)
  have hpsi : psi.comp phi = (MvPolynomial.aeval v).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [phi,psi,← IsScalarTower.algebraMap_apply K R E]
    · intro i
      simp [phi,psi,w,hj]
  refine ⟨Q,hQ,?_⟩
  have hh := congrArg (fun f : MvPolynomial σ K →+* E => f p) hpsi
  change psi Q = MvPolynomial.aeval v p at hh
  rw [hp] at hh
  exact hh

end APSCounting893.Main
end Component_2

section Component_3
namespace APSCounting893.Main
lemma all_coordinates_algebraic_over_ratio_field {K E σ : Type} [Field K] [Field E] [Algebra K E]
    [Fintype σ] (v : σ → E) (j : σ) (hj : v j ≠ 0)
    (p : MvPolynomial σ K) (hp : MvPolynomial.aeval v p=0)
    (hp0 : MvPolynomial.eval (0 : σ → K) p ≠ 0) :
    ∀ i : σ, IsAlgebraic (IntermediateField.adjoin K (Set.range (fun i => v i / v j))) (v i) := by
  intro i
  let R := IntermediateField.adjoin K (Set.range (fun i => v i / v j))
  let w : R := ⟨v i/v j,IntermediateField.subset_adjoin K _ (Set.mem_range_self i)⟩
  have hjalg := coordinate_algebraic_over_ratio_field v j hj p hp hp0
  have hw : IsAlgebraic R (algebraMap R E w) := isAlgebraic_algebraMap w
  have hh := hw.mul hjalg
  change IsAlgebraic R ((v i/v j)*v j) at hh
  simpa only [div_mul_cancel₀ _ hj] using hh


end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000
set_option maxSynthPendingDepth 5
set_option backward.isDefEq.respectTransparency.types false
open IntermediateField
namespace APSCounting893.Main

lemma trdeg_lower_of_independent_algebraic_coordinates {K R E : Type}
    [Field K] [Field R] [Field E] [Algebra K R] [Algebra K E] [Algebra R E] [IsScalarTower K R E]
    {r : ℕ} (v : Fin r → E) (hv : AlgebraicIndependent K v) (halg : ∀ i, IsAlgebraic R (v i)) :
    (r : Cardinal) ≤ Algebra.trdeg K R := by
  classical
  let M := IntermediateField.adjoin R (Set.range v)
  letI : Algebra K M := ((algebraMap R M).comp (algebraMap K R)).toAlgebra
  letI : IsScalarTower K R M := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsScalarTower K M E := IsScalarTower.of_algebraMap_eq (fun k => by
    change algebraMap K E k = algebraMap R E (algebraMap K R k)
    exact IsScalarTower.algebraMap_apply K R E k)
  let w : Fin r → M := fun i => ⟨v i,IntermediateField.subset_adjoin R _ (Set.mem_range_self i)⟩
  letI : Algebra.IsAlgebraic R M := IntermediateField.isAlgebraic_adjoin (by
    rintro x ⟨i,rfl⟩
    exact (halg i).isIntegral)
  have hw : AlgebraicIndependent K w := by
    apply AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom K M E)
    exact hv
  have hcard := hw.cardinalMk_le_trdeg
  have heq := trdeg_add_eq K R (A := M)
  have hz : Algebra.trdeg R M = 0 := trdeg_eq_zero
  rw [hz,add_zero] at heq
  rw [← heq] at hcard
  simpa using hcard

end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
set_option maxHeartbeats 400000
open Cardinal
namespace APSCounting893.Main

lemma algebraic_over_subfield_of_full_independent_algebraic_coordinates {K R E : Type}
    [Field K] [Field R] [Field E] [Algebra K R] [Algebra K E] [Algebra R E] [IsScalarTower K R E]
    {r : ℕ} (hE : Algebra.trdeg K E = (r : Cardinal))
    (v : Fin r → E) (hv : AlgebraicIndependent K v) (halg : ∀ i, IsAlgebraic R (v i)) :
    Algebra.IsAlgebraic R E := by
  have hlo := trdeg_lower_of_independent_algebraic_coordinates v hv halg
  have hhi := trdeg_le_of_injective (IsScalarTower.toAlgHom K R E) (algebraMap R E).injective
  have hR : Algebra.trdeg K R = (r : Cardinal) := le_antisymm (hhi.trans_eq hE) hlo
  have hsum := trdeg_add_eq K R (A := E)
  rw [hR,hE] at hsum
  have hz : Algebra.trdeg R E = 0 := by
    rcases Cardinal.add_eq_left_iff.mp hsum with hbad | hgood
    · have hh := (le_max_left _ _).trans hbad
      exact False.elim (not_le_of_gt (Cardinal.nat_lt_aleph0 r) hh)
    · exact hgood
  exact trdeg_eq_zero_iff.mp hz

end APSCounting893.Main
end Component_5

section Component_6
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 100000
set_option maxSynthPendingDepth 5
namespace APSCounting893.Main

lemma rationalFunction_trdeg (K : Type) [Field K] (n : ℕ) :
    Algebra.trdeg K (FractionRing (MvPolynomial (Fin n) K)) = (n : Cardinal) := by
  let P := MvPolynomial (Fin n) K
  let E := FractionRing P
  letI : Algebra.IsAlgebraic P E := IsLocalization.isAlgebraic E (nonZeroDivisors P)
  have heq := trdeg_add_eq K P (A := E)
  have hz : Algebra.trdeg P E=0 := trdeg_eq_zero
  rw [hz,add_zero] at heq
  rw [MvPolynomial.trdeg_of_isDomain] at heq
  simpa only [Cardinal.mk_fin,Cardinal.lift_natCast] using heq.symm

lemma rationalFunction_trdeg_of_isFractionRing (K : Type) [Field K] (n : ℕ)
    (E : Type) [Field E] [Algebra K E] [Algebra (MvPolynomial (Fin n) K) E]
    [IsScalarTower K (MvPolynomial (Fin n) K) E] [IsFractionRing (MvPolynomial (Fin n) K) E] :
    Algebra.trdeg K E = (n : Cardinal) := by
  let P := MvPolynomial (Fin n) K
  letI : Algebra.IsAlgebraic P E := IsLocalization.isAlgebraic E (nonZeroDivisors P)
  have heq := trdeg_add_eq K P (A := E)
  have hz : Algebra.trdeg P E = 0 := trdeg_eq_zero
  rw [hz,add_zero] at heq
  rw [MvPolynomial.trdeg_of_isDomain] at heq
  simpa only [Cardinal.mk_fin,Cardinal.lift_natCast] using heq.symm

end APSCounting893.Main
end Component_6

section Component_7
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000
set_option maxSynthPendingDepth 5
set_option backward.isDefEq.respectTransparency.types false
open scoped IntermediateField.algebraAdjoinAdjoin
namespace APSCounting893.Main

lemma exists_independent_generating_subfamily {K E : Type} [Field K] [Field E] [Algebra K E]
    {m r : ℕ} (v : Fin m → E)
    (hgen : Algebra.IsAlgebraic (IntermediateField.adjoin K (Set.range v)) E)
    (htrdeg : Algebra.trdeg K E = (r : Cardinal)) :
    ∃ g : Fin r → Fin m, Function.Injective g ∧ AlgebraicIndependent K (v ∘ g) := by
  classical
  let R := IntermediateField.adjoin K (Set.range v)
  let A := Algebra.adjoin K (Set.range v)
  letI : Algebra.IsAlgebraic R E := hgen
  letI : Algebra.IsAlgebraic A E := Algebra.IsAlgebraic.trans A R E
  obtain ⟨t,ht,hbasis⟩ := exists_isTranscendenceBasis_subset (R := K) (A := E) (Set.range v)
  have hfinite : t.Finite := (Set.finite_range v).subset ht
  letI : Fintype t := hfinite.fintype
  have hcard : Fintype.card t=r := by
    have hh := hbasis.cardinalMk_eq_trdeg
    rw [htrdeg,Cardinal.mk_fintype] at hh
    exact_mod_cast hh
  let e : Fin r ≃ t := Fintype.equivOfCardEq (by simp only [Fintype.card_fin,hcard])
  have hex (i : Fin r) : ∃ j : Fin m, v j=(e i).val := ht (e i).property
  choose g hg using hex
  have hind : AlgebraicIndependent K (v ∘ g) := by
    have hh := hbasis.1.comp e e.injective
    have heq : (fun i => (e i).val) = v ∘ g := by
      funext i
      exact (hg i).symm
    change AlgebraicIndependent K (fun i => (e i).val) at hh
    rw [heq] at hh
    exact hh
  refine ⟨g,?_,hind⟩
  intro i j hij
  apply hind.injective
  exact congrArg v hij

end APSCounting893.Main
end Component_7

section Component_8
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma rational_function_algebraic_over_output_ratios_from_annihilator
    {K : Type} [Field K] {r m : ℕ} (F : Fin (m+1) → MvPolynomial (Fin r) K)
    (hdim : ringKrullDim (Algebra.adjoin K (Set.range F))=((r:ℕ∞):WithBot ℕ∞))
    (p : MvPolynomial (Fin (m+1)) K) (hp : MvPolynomial.aeval F p=0)
    (hp0 : MvPolynomial.eval (0 : Fin (m+1) → K) p≠0)
    (j : Fin (m+1)) (hj : F j≠0) :
    let E := FractionRing (MvPolynomial (Fin r) K)
    let v : Fin (m+1) → E := fun i => algebraMap (MvPolynomial (Fin r) K) E (F i)
    Algebra.IsAlgebraic (IntermediateField.adjoin K (Set.range (fun i => v i/v j))) E := by
  classical
  let A := MvPolynomial (Fin r) K
  let E := FractionRing A
  let v : Fin (m+1) → E := fun i => algebraMap A E (F i)
  let R := IntermediateField.adjoin K (Set.range (fun i => v i/v j))
  have hvj : v j≠0 := by
    simpa only [v,map_zero] using (IsFractionRing.injective A E).ne hj
  have hEval : MvPolynomial.aeval (R:=K) v=
      (IsScalarTower.toAlgHom K A E).comp (MvPolynomial.aeval F) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [MvPolynomial.aeval_X,AlgHom.comp_apply]
    rfl
  have hRelation : MvPolynomial.aeval v p=0 := by
    rw [hEval,AlgHom.comp_apply,hp,map_zero]
  have hCoordinates : ∀ i,IsAlgebraic R (v i) :=
    all_coordinates_algebraic_over_ratio_field v j hvj p hRelation hp0
  obtain ⟨g,hg,hIndependent⟩ := output_algebra_coordinate_basis F hdim
  have hv : AlgebraicIndependent K (v ∘ g) :=
    hIndependent.map' (f:=IsScalarTower.toAlgHom K A E) (IsFractionRing.injective A E)
  exact algebraic_over_subfield_of_full_independent_algebraic_coordinates
    (rationalFunction_trdeg K r) (v ∘ g) hv (fun i => hCoordinates (g i))
lemma independent_output_ratios_from_annihilator
    {K : Type} [Field K] {r m : ℕ} (F : Fin (m+1) → MvPolynomial (Fin r) K)
    (hdim : ringKrullDim (Algebra.adjoin K (Set.range F))=((r:ℕ∞):WithBot ℕ∞))
    (p : MvPolynomial (Fin (m+1)) K) (hp : MvPolynomial.aeval F p=0)
    (hp0 : MvPolynomial.eval (0 : Fin (m+1) → K) p≠0)
    (j : Fin (m+1)) (hj : F j≠0) :
    let E := FractionRing (MvPolynomial (Fin r) K)
    let v : Fin (m+1) → E := fun i => algebraMap (MvPolynomial (Fin r) K) E (F i)
    ∃ g : Fin r → Fin (m+1),Function.Injective g ∧
      AlgebraicIndependent K (fun i => v (g i)/v j) := by
  classical
  let E := FractionRing (MvPolynomial (Fin r) K)
  let v : Fin (m+1) → E := fun i => algebraMap (MvPolynomial (Fin r) K) E (F i)
  have hAlg := rational_function_algebraic_over_output_ratios_from_annihilator F hdim p hp hp0 j hj
  exact exists_independent_generating_subfamily (fun i => v i/v j) hAlg (rationalFunction_trdeg K r)
end APSCounting893.Main
end Component_8

section Component_9
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma independent_ratios_without_pivot {K E : Type} [Field K] [Field E] [Algebra K E]
    {r m : ℕ} (v : Fin (m+1) → E) (j : Fin (m+1)) (hj : v j ≠ 0)
    (g : Fin r → Fin (m+1)) (hg : AlgebraicIndependent K (fun i => v (g i)/v j)) :
    ∃ g' : Fin r → Fin m, AlgebraicIndependent K (fun i =>
      v ((Equiv.swap 0 j) (g' i).succ)/v j) := by
  classical
  let e : Fin (m+1) ≃ Fin (m+1) := Equiv.swap 0 j
  have hgj (i : Fin r) : g i ≠ j := by
    intro heq
    have ht := hg.transcendental i
    have hconst : v (g i)/v j=1 := by rw [heq,div_self hj]
    rw [hconst] at ht
    exact ht (by simpa only [map_one] using (isAlgebraic_algebraMap (1 : K) : IsAlgebraic K (algebraMap K E 1)))
  have hpred (i : Fin r) : e.symm (g i) ≠ 0 := by
    intro hi
    have hh := congrArg e hi
    rw [Equiv.apply_symm_apply] at hh
    have he0 : e 0=j := by simp [e]
    rw [he0] at hh
    exact hgj i hh
  let g' : Fin r → Fin m := fun i => (e.symm (g i)).pred (hpred i)
  refine ⟨g',?_⟩
  have heq : (fun i : Fin r => v ((Equiv.swap 0 j) (g' i).succ)/v j) =
      fun i => v (g i)/v j := by
    funext i
    change v (e ((e.symm (g i)).pred (hpred i)).succ)/v j = _
    rw [Fin.succ_pred,Equiv.apply_symm_apply]
  rw [heq]
  exact hg

end APSCounting893.Main
end Component_9

section Component_10
namespace APSCounting893.Main
noncomputable def genericLinearValues {E : Type} [CommRing E] {m r : ℕ} (f : Fin m → E) :
    Fin r → MvPolynomial (Fin r × Fin m) E :=
  fun i => ∑ a : Fin m, MvPolynomial.X (i,a)*MvPolynomial.C (f a)

end APSCounting893.Main
end Component_10

section Component_11
namespace APSCounting893.Main
open MvPolynomial
/-- Coordinates on the normalized incidence chart, with the pivot column first. -/
noncomputable def genericIncidenceChartValues {E : Type} [Field E] {r m : ℕ} (f : Fin m → E) :
    Fin (r+1) × Fin (m+1) → FractionRing (MvPolynomial (Fin (r+1) × Fin m) E) :=
  fun a => Fin.cases (-algebraMap _ _ (genericLinearValues f a.1))
    (fun j => algebraMap (MvPolynomial (Fin (r+1) × Fin m) E) (FractionRing (MvPolynomial (Fin (r+1) × Fin m) E)) (MvPolynomial.X (a.1,j))) a.2

noncomputable def genericIncidenceChartHom (K : Type) {E : Type} [Field K] [Field E] [Algebra K E]
    {r m : ℕ} (f : Fin m → E) :
    MvPolynomial (Fin (r+1) × Fin (m+1)) K →ₐ[K]
      FractionRing (MvPolynomial (Fin (r+1) × Fin m) E) :=
  MvPolynomial.aeval (genericIncidenceChartValues (r := r) f)


end APSCounting893.Main
end Component_11

section Component_12
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

noncomputable def weightedDegreePolynomial {K σ : Type} [CommSemiring K]
    (w : σ → ℕ) : MvPolynomial σ K →ₐ[K] Polynomial (MvPolynomial σ K) :=
  MvPolynomial.aeval (fun i => Polynomial.C (MvPolynomial.X i) * Polynomial.X^(w i))

lemma weightedDegreePolynomial_monomial {K σ : Type} [CommSemiring K]
    (w : σ → ℕ) (e : σ →₀ ℕ) (c : K) :
    weightedDegreePolynomial w (MvPolynomial.monomial e c) =
      Polynomial.monomial (e.sum (fun i k => k*w i)) (MvPolynomial.monomial e c) := by
  classical
  rw [weightedDegreePolynomial,MvPolynomial.aeval_monomial]
  rw [show algebraMap K (Polynomial (MvPolynomial σ K)) c = Polynomial.C (MvPolynomial.C c) by rfl]
  simp only [mul_pow,← Polynomial.C_pow,← pow_mul]
  rw [Finsupp.prod_mul]
  have hprod : (e.prod fun i k => Polynomial.C ((MvPolynomial.X i : MvPolynomial σ K) ^ k)) =
      Polynomial.C (e.prod fun i k => (MvPolynomial.X i : MvPolynomial σ K) ^ k) := by
    unfold Finsupp.prod
    rw [map_prod]
  have hpow : (e.prod fun i k => (Polynomial.X : Polynomial (MvPolynomial σ K)) ^ (w i*k)) =
      Polynomial.X ^ (e.sum (fun i k => k*w i)) := by
    unfold Finsupp.prod Finsupp.sum
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact Nat.mul_comm _ _
  rw [hprod,hpow,← mul_assoc,← map_mul,← MvPolynomial.monomial_eq,Polynomial.C_mul_X_pow_eq_monomial]

lemma weightedDegreePolynomial_coeff_coeff {K σ : Type} [CommSemiring K]
    (w : σ → ℕ) (p : MvPolynomial σ K) (k : ℕ) (e : σ →₀ ℕ) :
    ((weightedDegreePolynomial w p).coeff k).coeff e =
      if e.sum (fun i v => v*w i) = k then p.coeff e else 0 := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial a c =>
    rw [weightedDegreePolynomial_monomial,Polynomial.coeff_monomial]
    by_cases ha : a=e
    · subst a
      by_cases hk : k=e.sum (fun i k => k*w i) <;> simp [MvPolynomial.coeff_monomial,eq_comm,hk]
    · split_ifs <;> simp [MvPolynomial.coeff_monomial,ha,Ne.symm ha]
  | add p q hp hq =>
    simp only [map_add,Polynomial.coeff_add,MvPolynomial.coeff_add,hp,hq]
    split_ifs <;> simp

lemma weightedDegreePolynomial_natDegree {K σ : Type} [CommSemiring K] (w : σ → ℕ)
    (p : MvPolynomial σ K) :
    (weightedDegreePolynomial w p).natDegree = MvPolynomial.weightedTotalDegree w p := by
  classical
  let D := MvPolynomial.weightedTotalDegree w p
  have hweight (e : σ →₀ ℕ) : Finsupp.weight w e = e.sum (fun i k => k*w i) := by
    simp only [Finsupp.weight_apply,smul_eq_mul]
  apply le_antisymm
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    ext e
    rw [weightedDegreePolynomial_coeff_coeff,MvPolynomial.coeff_zero]
    split_ifs with he
    · by_contra hne
      have hh := Finset.le_sup (f := fun e => Finsupp.weight w e) (MvPolynomial.mem_support_iff.mpr hne)
      rw [hweight,he] at hh
      exact (not_le_of_gt hk) hh
    · rfl
  · unfold MvPolynomial.weightedTotalDegree
    apply Finset.sup_le
    intro e he
    apply Polynomial.le_natDegree_of_ne_zero
    intro hz
    have hh := congrArg (fun q : MvPolynomial σ K => q.coeff e) hz
    rw [weightedDegreePolynomial_coeff_coeff,MvPolynomial.coeff_zero] at hh
    rw [hweight,if_pos rfl] at hh
    exact MvPolynomial.mem_support_iff.mp he hh

lemma weightedTotalDegree_mul_eq {K σ : Type} [CommRing K] [IsDomain K]
    (w : σ → ℕ) (p q : MvPolynomial σ K) (hp : p ≠ 0) (hq : q ≠ 0) :
    MvPolynomial.weightedTotalDegree w (p*q) =
      MvPolynomial.weightedTotalDegree w p + MvPolynomial.weightedTotalDegree w q := by
  have hinj : Function.Injective (weightedDegreePolynomial (K := K) w) := by
    intro a b h
    ext e
    have hh := congrArg (fun f : Polynomial (MvPolynomial σ K) => (f.coeff (e.sum (fun i k => k*w i))).coeff e) h
    simpa only [weightedDegreePolynomial_coeff_coeff,if_true] using hh
  rw [← weightedDegreePolynomial_natDegree, map_mul,Polynomial.natDegree_mul]
  · rw [weightedDegreePolynomial_natDegree,weightedDegreePolynomial_natDegree]
  · simpa only [map_zero] using hinj.ne hp
  · simpa only [map_zero] using hinj.ne hq

end APSCounting893.Main
end Component_12

section Component_13
set_option autoImplicit false
set_option maxHeartbeats 800000
open MvPolynomial
namespace APSCounting893.Main

noncomputable def rowDegree {K ι κ : Type} [CommSemiring K] [DecidableEq ι]
    (i : ι) (p : MvPolynomial (ι × κ) K) : ℕ :=
  MvPolynomial.weightedTotalDegree (fun a : ι × κ => if a.1=i then (1 : ℕ) else 0) p

lemma rowDegree_le_iff {K ι κ : Type} [CommSemiring K] [DecidableEq ι]
    (i : ι) (p : MvPolynomial (ι × κ) K) (d : ℕ) :
    rowDegree i p ≤ d ↔ ∀ e ∈ p.support, e.sum (fun a k => if a.1=i then k else 0) ≤ d := by
  classical
  simp only [rowDegree,MvPolynomial.weightedTotalDegree,Finset.sup_le_iff]
  congr! 3
  simp [Finsupp.weight,Finsupp.linearCombination_apply,Finsupp.sum,smul_eq_mul]

lemma totalDegree_le_sum_rowDegree {K ι κ : Type} [CommSemiring K] [Fintype ι] [DecidableEq ι]
    (p : MvPolynomial (ι × κ) K) : p.totalDegree ≤ ∑ i, rowDegree i p := by
  classical
  unfold MvPolynomial.totalDegree
  apply Finset.sup_le
  intro e he
  have hs : e.sum (fun _ k => k) = ∑ i : ι, e.sum (fun a k => if a.1=i then k else 0) := by
    unfold Finsupp.sum
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    simp
  rw [hs]
  apply Finset.sum_le_sum
  intro i _
  exact (rowDegree_le_iff i p _).mp le_rfl e he

lemma rowDegree_mul_eq {K ι κ : Type} [CommRing K] [IsDomain K] [DecidableEq ι]
    (i : ι) (p q : MvPolynomial (ι × κ) K) (hp : p ≠ 0) (hq : q ≠ 0) :
    rowDegree i (p*q) = rowDegree i p + rowDegree i q :=
  weightedTotalDegree_mul_eq _ p q hp hq

lemma rowDegree_le_of_dvd {K ι κ : Type} [CommRing K] [IsDomain K] [DecidableEq ι]
    (i : ι) {p q : MvPolynomial (ι × κ) K} (h : p ∣ q) (hq : q ≠ 0) :
    rowDegree i p ≤ rowDegree i q := by
  obtain ⟨b,rfl⟩ := h
  rw [rowDegree_mul_eq i p b (left_ne_zero_of_mul hq) (right_ne_zero_of_mul hq)]
  exact Nat.le_add_right _ _

lemma rowDegree_rename_rows {K ι κ : Type} [CommSemiring K] [DecidableEq ι]
    (e : ι ≃ ι) (i : ι) (p : MvPolynomial (ι × κ) K) :
    rowDegree (e i) (MvPolynomial.rename (fun a : ι × κ => (e a.1,a.2)) p) = rowDegree i p := by
  have hinj : Function.Injective (fun a : ι × κ => (e a.1,a.2)) := by
    intro a b h
    apply Prod.ext
    · exact e.injective (congrArg Prod.fst h)
    · simpa only using congrArg (fun x : ι × κ => x.2) h
  unfold rowDegree
  rw [MvPolynomial.weightedTotalDegree_rename_of_injective hinj]
  congr 1
  funext a
  simp only [Function.comp_apply,Equiv.apply_eq_iff_eq]

lemma totalDegree_le_rows_bound {K ι κ : Type} [CommSemiring K] [Fintype ι] [DecidableEq ι]
    (p : MvPolynomial (ι × κ) K) (d : ℕ) (h : ∀ i, rowDegree i p ≤ d) :
    p.totalDegree ≤ Fintype.card ι * d := by
  apply (totalDegree_le_sum_rowDegree p).trans
  exact (Finset.sum_le_sum (fun i _ => h i)).trans_eq (by simp)

end APSCounting893.Main
end Component_13

section Component_14
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

noncomputable def genericIncidencePolynomialValues {E : Type} [Field E] {r m : ℕ} (f : Fin m → E) :
    Fin (r+1) × Fin (m+1) → MvPolynomial (Fin (r+1) × Fin m) E :=
  fun a => Fin.cases (-genericLinearValues f a.1) (fun j => MvPolynomial.X (a.1,j)) a.2

noncomputable def genericIncidencePolynomialHom (K : Type) {E : Type} [Field K] [Field E] [Algebra K E]
    {r m : ℕ} (f : Fin m → E) :
    MvPolynomial (Fin (r+1) × Fin (m+1)) K →ₐ[K] MvPolynomial (Fin (r+1) × Fin m) E :=
  MvPolynomial.aeval (genericIncidencePolynomialValues f)

lemma genericIncidenceChartHom_eq_map {K E : Type} [Field K] [Field E] [Algebra K E]
    {r m : ℕ} (f : Fin m → E) (p : MvPolynomial (Fin (r+1) × Fin (m+1)) K) :
    genericIncidenceChartHom K f p = algebraMap _ (FractionRing (MvPolynomial (Fin (r+1) × Fin m) E))
      (genericIncidencePolynomialHom K f p) := by
  have heq : genericIncidenceChartHom K f =
      (IsScalarTower.toAlgHom K (MvPolynomial (Fin (r+1) × Fin m) E) _).comp (genericIncidencePolynomialHom K f) := by
    apply MvPolynomial.algHom_ext
    intro a
    simp only [genericIncidenceChartHom,genericIncidencePolynomialHom,AlgHom.comp_apply,MvPolynomial.aeval_X]
    rcases a with ⟨i,j⟩
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [genericIncidenceChartValues,genericIncidencePolynomialValues]
    · rfl
  exact AlgHom.congr_fun heq p

lemma genericIncidencePolynomialHom_rename_rows {K E : Type} [Field K] [Field E] [Algebra K E]
    {r m : ℕ} (f : Fin m → E) (e : Fin (r+1) ≃ Fin (r+1))
    (p : MvPolynomial (Fin (r+1) × Fin (m+1)) K) :
    genericIncidencePolynomialHom K f (MvPolynomial.rename (fun a => (e a.1,a.2)) p) =
      MvPolynomial.rename (fun a => (e a.1,a.2)) (genericIncidencePolynomialHom K f p) := by
  let u : Fin (r+1) × Fin (m+1) → Fin (r+1) × Fin (m+1) := fun a => (e a.1,a.2)
  let v : Fin (r+1) × Fin m → Fin (r+1) × Fin m := fun a => (e a.1,a.2)
  have heq : (genericIncidencePolynomialHom K f).comp (MvPolynomial.rename u) =
      ((MvPolynomial.rename v).restrictScalars K).comp (genericIncidencePolynomialHom K f) := by
    apply MvPolynomial.algHom_ext
    intro a
    simp only [AlgHom.comp_apply,MvPolynomial.rename_X,genericIncidencePolynomialHom,MvPolynomial.aeval_X]
    rcases a with ⟨i,j⟩
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [genericIncidencePolynomialValues,genericLinearValues,u,v]
    · simp [genericIncidencePolynomialValues,u,v]
  exact AlgHom.congr_fun heq p

lemma generic_incidence_kernel_row_invariant {K E : Type} [Field K] [Field E] [Algebra K E]
    {r m : ℕ} (f : Fin m → E) (e : Fin (r+1) ≃ Fin (r+1))
    (p : MvPolynomial (Fin (r+1) × Fin (m+1)) K)
    (hp : genericIncidenceChartHom K f p = 0) :
    genericIncidenceChartHom K f (MvPolynomial.rename (fun a => (e a.1,a.2)) p) = 0 := by
  rw [genericIncidenceChartHom_eq_map] at hp ⊢
  have hz : genericIncidencePolynomialHom K f p = 0 :=
    (IsFractionRing.injective (MvPolynomial (Fin (r+1) × Fin m) E) (FractionRing (MvPolynomial (Fin (r+1) × Fin m) E)))
      (by simpa only [map_zero] using hp)
  rw [genericIncidencePolynomialHom_rename_rows,hz,map_zero,map_zero]

end APSCounting893.Main
end Component_14

section Component_15
namespace APSCounting893.Main
noncomputable def incidenceMatrixAt {K : Type} [Field K] {m r : ℕ}
    (j : Fin m) (z : Fin m → K) (B : Fin r × Fin m → K) : Fin r × Fin m → K :=
  fun a => z j * B a - (∑ t : Fin m, z t * B (a.1,t)) * (if a.2=j then 1 else 0)


end APSCounting893.Main
end Component_15

section Component_16

end Component_16

section Component_17
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

lemma incidence_raw_polynomial_zero {K : Type} [Field K] {n r m : ℕ}
    (F : Fin (m+1) → MvPolynomial (Fin n) K) (hF : F 0 ≠ 0)
    (q : MvPolynomial (Fin (r+1) × Fin (m+1)) K)
    (hq : genericIncidenceChartHom K (fun j =>
      algebraMap _ (FractionRing (MvPolynomial (Fin n) K)) (F j.succ) /
        algebraMap _ (FractionRing (MvPolynomial (Fin n) K)) (F 0)) q = 0)
    (s : K) (B : Fin (r+1) × Fin (m+1) → K) :
    MvPolynomial.aeval (fun a =>
      MvPolynomial.C (B a)*MvPolynomial.C s*F 0 -
        (∑ t : Fin (m+1), MvPolynomial.C (B (a.1,t))*MvPolynomial.C s*F t)*
          (if a.2=0 then 1 else 0)) q = 0 := by
  classical
  let A := MvPolynomial (Fin n) K
  let E := FractionRing A
  let v : Fin m → E := fun j => algebraMap A E (F j.succ)/algebraMap A E (F 0)
  let u : Fin (r+1) × Fin (m+1) → A := fun a =>
    MvPolynomial.C (B a)*MvPolynomial.C s*F 0 -
      (∑ t : Fin (m+1), MvPolynomial.C (B (a.1,t))*MvPolynomial.C s*F t)*(if a.2=0 then 1 else 0)
  let c : Fin (r+1) × Fin m → E := fun a =>
    algebraMap A E (MvPolynomial.C (s*B (a.1,a.2.succ))*F 0)
  have hQ : algebraMap A E (F 0) ≠ 0 := by
    simpa only [map_zero] using (IsFractionRing.injective A E).ne hF
  have hpoly : genericIncidencePolynomialHom K v q = 0 := by
    have hh := hq
    rw [genericIncidenceChartHom_eq_map] at hh
    exact (IsFractionRing.injective (MvPolynomial (Fin (r+1) × Fin m) E) (FractionRing (MvPolynomial (Fin (r+1) × Fin m) E)))
      (by simpa only [map_zero] using hh)
  have hz := congrArg (MvPolynomial.eval c) hpoly
  change MvPolynomial.eval c (MvPolynomial.aeval (genericIncidencePolynomialValues v) q) = 0 at hz
  have hcoeff : (MvPolynomial.eval c).comp (algebraMap K (MvPolynomial (Fin (r+1) × Fin m) E)) = algebraMap K E := by
    ext k
    change MvPolynomial.eval c (MvPolynomial.C (algebraMap K E k)) = _
    exact MvPolynomial.eval_C _
  change MvPolynomial.eval c (MvPolynomial.eval₂Hom (algebraMap K _) (genericIncidencePolynomialValues v) q)=0 at hz
  rw [MvPolynomial.map_eval₂Hom,hcoeff] at hz
  have hvals : (fun a => MvPolynomial.eval c (genericIncidencePolynomialValues v a)) =
      fun a => algebraMap A E (u a) := by
    funext a
    rcases a with ⟨i,j⟩
    refine Fin.cases ?_ (fun j => ?_) j
    · simp only [genericIncidencePolynomialValues,Fin.cases_zero,map_neg,genericLinearValues,map_sum,map_mul,MvPolynomial.eval_X,MvPolynomial.eval_C]
      change -(∑ j : Fin m, algebraMap A E (MvPolynomial.C (s*B (i,j.succ))*F 0) *
        (algebraMap A E (F j.succ)/algebraMap A E (F 0))) = algebraMap A E (u (i,0))
      have hterm (j : Fin m) : algebraMap A E (MvPolynomial.C (s*B (i,j.succ))*F 0) *
          (algebraMap A E (F j.succ)/algebraMap A E (F 0)) =
          algebraMap A E (MvPolynomial.C (B (i,j.succ))*MvPolynomial.C s*F j.succ) := by
        simp only [map_mul,MvPolynomial.C_mul]
        rw [div_eq_mul_inv]
        calc
          _ = algebraMap A E (MvPolynomial.C s) * algebraMap A E (MvPolynomial.C (B (i,j.succ))) * algebraMap A E (F j.succ) *
            (algebraMap A E (F 0)*(algebraMap A E (F 0))⁻¹) := by ring
          _ = _ := by rw [mul_inv_cancel₀ hQ,mul_one]; ring
      simp_rw [hterm]
      simp only [u,ite_true,mul_one,Fin.sum_univ_succ,map_sub,map_add,map_sum,map_mul]
      ring
    · simp only [genericIncidencePolynomialValues,Fin.cases_succ,MvPolynomial.eval_X]
      change algebraMap A E (MvPolynomial.C (s*B (i,j.succ))*F 0)=algebraMap A E (u (i,j.succ))
      congr 1
      simp [u,Fin.succ_ne_zero,MvPolynomial.C_mul,mul_comm,mul_left_comm]
  rw [hvals] at hz
  have hm := MvPolynomial.map_eval₂Hom (MvPolynomial.C : K →+* A) u (algebraMap A E) q
  have hmcoeff : (algebraMap A E).comp MvPolynomial.C = algebraMap K E := by ext k; rfl
  rw [hmcoeff] at hm
  apply (IsFractionRing.injective A E)
  rw [map_zero]
  exact hm.trans hz

end APSCounting893.Main
end Component_17

section Component_18
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

lemma incidence_raw_scaled_image_vanishes {K : Type} [Field K] {n r m : ℕ}
    (F : Fin (m+1) → MvPolynomial (Fin n) K) (hF : F 0 ≠ 0)
    (q : MvPolynomial (Fin (r+1) × Fin (m+1)) K)
    (hq : genericIncidenceChartHom K (fun j =>
      algebraMap _ (FractionRing (MvPolynomial (Fin n) K)) (F j.succ) /
        algebraMap _ (FractionRing (MvPolynomial (Fin n) K)) (F 0)) q = 0)
    (s : K) (x : Fin n → K) (B : Fin (r+1) × Fin (m+1) → K) :
    MvPolynomial.eval (incidenceMatrixAt 0 (fun i => s*MvPolynomial.eval x (F i)) B) q=0 := by
  classical
  let u : Fin (r+1) × Fin (m+1) → MvPolynomial (Fin n) K := fun a =>
    MvPolynomial.C (B a)*MvPolynomial.C s*F 0 -
      (∑ t : Fin (m+1), MvPolynomial.C (B (a.1,t))*MvPolynomial.C s*F t)*(if a.2=0 then 1 else 0)
  have hz := incidence_raw_polynomial_zero F hF q hq s B
  have hh := congrArg (MvPolynomial.eval x) hz
  change MvPolynomial.eval x (MvPolynomial.eval₂Hom MvPolynomial.C u q)=0 at hh
  rw [MvPolynomial.map_eval₂Hom] at hh
  have hcoef : (MvPolynomial.eval x).comp MvPolynomial.C = RingHom.id K := by ext k; simp
  rw [hcoef] at hh
  have hpoint : (fun a => MvPolynomial.eval x (u a)) = incidenceMatrixAt 0 (fun i => s*MvPolynomial.eval x (F i)) B := by
    funext a
    by_cases ha : a.2=0 <;> simp [u,incidenceMatrixAt,ha,mul_comm,mul_left_comm,mul_assoc]
  rw [hpoint] at hh
  exact hh


end APSCounting893.Main
end Component_18

section Component_19
set_option autoImplicit false
set_option maxHeartbeats 500000
open MvPolynomial
namespace APSCounting893.Main

lemma incidenceMatrixAt_permute_columns {K : Type} [Field K] {m r : ℕ}
    (e : Fin (m+1) ≃ Fin (m+1)) (j : Fin (m+1)) (he : e 0=j)
    (z : Fin (m+1) → K) (B : Fin r × Fin (m+1) → K) :
    (fun a : Fin r × Fin (m+1) => incidenceMatrixAt j z B (a.1,e a.2)) =
      incidenceMatrixAt 0 (fun i => z (e i)) (fun a => B (a.1,e a.2)) := by
  classical
  funext a
  have hs : (∑ t : Fin (m+1), z (e t)*B (a.1,e t)) = ∑ t : Fin (m+1), z t*B (a.1,t) :=
    Equiv.sum_comp e (fun t => z t*B (a.1,t))
  have hi : e a.2=j ↔ a.2=0 := by rw [← he]; exact e.apply_eq_iff_eq
  simp only [incidenceMatrixAt,he,hs,hi]

lemma incidence_polynomial_column_permutation {K : Type} [Field K] {n r m : ℕ}
    (e : Fin (m+1) ≃ Fin (m+1)) (j : Fin (m+1)) (he : e 0=j)
    (F : Fin (m+1) → MvPolynomial (Fin n) K)
    (q : MvPolynomial (Fin r × Fin (m+1)) K) (s : K) (x : Fin n → K)
    (B : Fin r × Fin (m+1) → K) :
    MvPolynomial.eval (incidenceMatrixAt j (fun i => s*MvPolynomial.eval x (F i)) B)
      (MvPolynomial.rename (fun a : Fin r × Fin (m+1) => (a.1,e a.2)) q) =
    MvPolynomial.eval (incidenceMatrixAt 0 (fun i => s*MvPolynomial.eval x (F (e i)))
      (fun a => B (a.1,e a.2))) q := by
  rw [MvPolynomial.eval_rename]
  have hh := incidenceMatrixAt_permute_columns e j he (fun i => s*MvPolynomial.eval x (F i)) B
  change MvPolynomial.eval (fun a => incidenceMatrixAt j _ B (a.1,e a.2)) q = _
  rw [hh]

end APSCounting893.Main
end Component_19

section Component_20
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma generic_incidence_polynomial_coefficient_base_change
    {K L E H : Type} [Field K] [Field L] [Field E] [Field H]
    [Algebra K E] [Algebra L H] (phi : K →+* L) (psi : E →+* H)
    (hBase : ∀ a : K,psi (algebraMap K E a)=algebraMap L H (phi a))
    {r m : ℕ} (v : Fin m → E) (q : MvPolynomial (Fin (r+1) × Fin (m+1)) K) :
    MvPolynomial.map psi (genericIncidencePolynomialHom K (r:=r) v q)=
      genericIncidencePolynomialHom L (r:=r) (psi ∘ v) (MvPolynomial.map phi q) := by
  have h : (MvPolynomial.map psi).comp (genericIncidencePolynomialHom K (r:=r) v).toRingHom=
      (genericIncidencePolynomialHom L (r:=r) (psi ∘ v)).toRingHom.comp (MvPolynomial.map phi) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change MvPolynomial.map psi (MvPolynomial.aeval (R:=K) (genericIncidencePolynomialValues v) (MvPolynomial.C a))=
        MvPolynomial.aeval (R:=L) (genericIncidencePolynomialValues (psi ∘ v)) (MvPolynomial.map phi (MvPolynomial.C a))
      rw [MvPolynomial.aeval_C,MvPolynomial.map_C,MvPolynomial.aeval_C]
      change MvPolynomial.map psi (MvPolynomial.C (algebraMap K E a))=
        MvPolynomial.C (algebraMap L H (phi a))
      rw [MvPolynomial.map_C,hBase a]
    · rintro ⟨i,j⟩
      change MvPolynomial.map psi (MvPolynomial.aeval (R:=K) (genericIncidencePolynomialValues v) (MvPolynomial.X (i,j)))=
        MvPolynomial.aeval (R:=L) (genericIncidencePolynomialValues (psi ∘ v)) (MvPolynomial.map phi (MvPolynomial.X (i,j)))
      rw [MvPolynomial.aeval_X,MvPolynomial.map_X,MvPolynomial.aeval_X]
      refine Fin.cases ?_ (fun j => ?_) j
      · simp [genericIncidencePolynomialValues,genericLinearValues,Function.comp_def]
      · simp [genericIncidencePolynomialValues]
  exact congrArg (fun f : MvPolynomial (Fin (r+1) × Fin (m+1)) K →+*
    MvPolynomial (Fin (r+1) × Fin m) H => f q) h
lemma generic_incidence_chart_relation_base_change
    {K L E H : Type} [Field K] [Field L] [Field E] [Field H]
    [Algebra K E] [Algebra L H] (phi : K →+* L) (psi : E →+* H)
    (hBase : ∀ a : K,psi (algebraMap K E a)=algebraMap L H (phi a))
    {r m : ℕ} (v : Fin m → E) (q : MvPolynomial (Fin (r+1) × Fin (m+1)) K)
    (hq : genericIncidenceChartHom K v q=0) :
    genericIncidenceChartHom L (psi ∘ v) (MvPolynomial.map phi q)=0 := by
  rw [genericIncidenceChartHom_eq_map] at hq ⊢
  have hPoly : genericIncidencePolynomialHom K (r:=r) v q=0 := by
    apply IsFractionRing.injective (MvPolynomial (Fin (r+1) × Fin m) E)
      (FractionRing (MvPolynomial (Fin (r+1) × Fin m) E))
    simpa only [map_zero] using hq
  rw [←generic_incidence_polynomial_coefficient_base_change phi psi hBase v q,hPoly,map_zero,map_zero]
end APSCounting893.Main
end Component_20

section Component_21
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
noncomputable def polynomialFractionCoefficientBaseChange
    {K L : Type} [Field K] [Field L] (phi : K →+* L) (n : ℕ) :
    FractionRing (MvPolynomial (Fin n) K) →+* FractionRing (MvPolynomial (Fin n) L) :=
  IsFractionRing.lift (K:=FractionRing (MvPolynomial (Fin n) K))
    (g:=(algebraMap (MvPolynomial (Fin n) L) (FractionRing (MvPolynomial (Fin n) L))).comp (MvPolynomial.map phi))
    ((IsFractionRing.injective (MvPolynomial (Fin n) L)
    (FractionRing (MvPolynomial (Fin n) L))).comp
      (MvPolynomial.map_injective phi phi.injective))
lemma polynomial_fraction_base_change_on_polynomial
    {K L : Type} [Field K] [Field L] (phi : K →+* L) (n : ℕ)
    (p : MvPolynomial (Fin n) K) :
    polynomialFractionCoefficientBaseChange phi n
        (algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) p)=
      algebraMap (MvPolynomial (Fin n) L) (FractionRing (MvPolynomial (Fin n) L)) (MvPolynomial.map phi p) := by
  exact IsFractionRing.lift_algebraMap
    (K:=FractionRing (MvPolynomial (Fin n) K))
    (g:=(algebraMap (MvPolynomial (Fin n) L) (FractionRing (MvPolynomial (Fin n) L))).comp (MvPolynomial.map phi)) _ p
lemma polynomial_fraction_base_change_on_scalar
    {K L : Type} [Field K] [Field L] (phi : K →+* L) (n : ℕ) (a : K) :
    polynomialFractionCoefficientBaseChange phi n
        (algebraMap K (FractionRing (MvPolynomial (Fin n) K)) a)=
      algebraMap L (FractionRing (MvPolynomial (Fin n) L)) (phi a) := by
  change polynomialFractionCoefficientBaseChange phi n
      (algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) (MvPolynomial.C a))=_
  rw [polynomial_fraction_base_change_on_polynomial,MvPolynomial.map_C]
  rfl
lemma rational_incidence_relation_field_base_change
    {K L : Type} [Field K] [Field L] (phi : K →+* L) {n r m : ℕ}
    (F : Fin (m+1) → MvPolynomial (Fin n) K)
    (q : MvPolynomial (Fin (r+1) × Fin (m+1)) K)
    (hq : genericIncidenceChartHom K (fun j =>
      algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) (F j.succ)/
        algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) (F 0)) q=0) :
    genericIncidenceChartHom L (fun j =>
      algebraMap (MvPolynomial (Fin n) L) (FractionRing (MvPolynomial (Fin n) L)) (MvPolynomial.map phi (F j.succ))/
        algebraMap (MvPolynomial (Fin n) L) (FractionRing (MvPolynomial (Fin n) L)) (MvPolynomial.map phi (F 0)))
      (MvPolynomial.map phi q)=0 := by
  let psi := polynomialFractionCoefficientBaseChange phi n
  let v : Fin m → FractionRing (MvPolynomial (Fin n) K) := fun j =>
    algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) (F j.succ)/
      algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) (F 0)
  have h := generic_incidence_chart_relation_base_change phi psi
    (polynomial_fraction_base_change_on_scalar phi n) v q hq
  have heq : (psi ∘ v)=fun j =>
      algebraMap (MvPolynomial (Fin n) L) (FractionRing (MvPolynomial (Fin n) L)) (MvPolynomial.map phi (F j.succ))/
        algebraMap (MvPolynomial (Fin n) L) (FractionRing (MvPolynomial (Fin n) L)) (MvPolynomial.map phi (F 0)) := by
    funext j
    simp only [Function.comp_apply,psi,v,map_div₀,polynomial_fraction_base_change_on_polynomial]
  rwa [heq] at h
end APSCounting893.Main
end Component_21

section Component_22
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma universal_full_source_incidence_certificate
    {K : Type} [Field K] {r m : ℕ} (F : Fin (m+1) → MvPolynomial (Fin r) K)
    (hdim : ringKrullDim (Algebra.adjoin K (Set.range F))=((r:ℕ∞):WithBot ℕ∞))
    (p : MvPolynomial (Fin (m+1)) K) (hp : MvPolynomial.aeval F p=0)
    (hp0 : MvPolynomial.eval (0 : Fin (m+1) → K) p≠0)
    (j : Fin (m+1)) (hj : F j≠0)
    (d : ℕ) (hd : 0<d) (hdeg : ∀ i,(F i).totalDegree≤d) :
    ∃ q : MvPolynomial (Fin (r+1) × Fin (m+1)) K,
      q≠0 ∧ q.totalDegree≤(r+1)*d^r ∧
      ∀ (L : Type) [Field L] (phi : K →+* L) (s : L) (x : Fin r → L)
        (B : Fin (r+1) × Fin (m+1) → L),
        MvPolynomial.eval (incidenceMatrixAt j
          (fun i => s*MvPolynomial.eval x (MvPolynomial.map phi (F i))) B)
          (MvPolynomial.map phi q)=0 := by
  classical
  let A := MvPolynomial (Fin r) K
  let E := FractionRing A
  let w : Fin (m+1) → E := fun i => algebraMap A E (F i)
  let e : Fin (m+1) ≃ Fin (m+1) := Equiv.swap 0 j
  have he0 : e 0=j := by simp [e]
  have hQ : w j≠0 := by simpa only [w,map_zero] using (IsFractionRing.injective A E).ne hj
  obtain ⟨g,hg,hgi⟩ := independent_output_ratios_from_annihilator F hdim p hp hp0 j hj
  obtain ⟨g',hg'⟩ := independent_ratios_without_pivot w j hQ g hgi
  let v : Fin m → E := fun i => w (e i.succ)/w j
  let P : Fin m → A := fun i => F (e i.succ)
  have hP (i : Fin m) : algebraMap A E (P i)=algebraMap A E (F j)*v i := by
    change w (e i.succ)=w j*(w (e i.succ)/w j)
    exact (mul_div_cancel₀ (w (e i.succ)) hQ).symm
  have hg'' : AlgebraicIndependent K (v ∘ g') := hg'
  obtain ⟨q,hqn,hqd,hqv⟩ := rational_incidence_relation_any_characteristic
    (F j) hj P v hP g' hg'' d hd (hdeg j) (fun i => hdeg (e i.succ))
  change genericIncidenceChartHom K v q=0 at hqv
  let u : Fin (r+1) × Fin (m+1) → Fin (r+1) × Fin (m+1) := fun a => (a.1,e a.2)
  have hu : Function.Injective u := by
    intro a b h
    have h1 := congrArg (fun a : Fin (r+1) × Fin (m+1) => a.1) h
    have h2 := congrArg (fun a : Fin (r+1) × Fin (m+1) => a.2) h
    exact Prod.ext h1 (e.injective h2)
  refine ⟨MvPolynomial.rename u q,?_,(MvPolynomial.totalDegree_rename_le u q).trans hqd,?_⟩
  · simpa only [map_zero] using (MvPolynomial.rename_injective u hu).ne hqn
  · intro L _ phi s x B
    rw [MvPolynomial.map_rename]
    rw [incidence_polynomial_column_permutation e j he0 (fun i => MvPolynomial.map phi (F i))
      (MvPolynomial.map phi q) s x B]
    have hF0 : MvPolynomial.map phi (F (e 0))≠0 := by
      rw [he0]
      simpa only [map_zero] using (MvPolynomial.map_injective phi phi.injective).ne hj
    apply incidence_raw_scaled_image_vanishes (fun i => MvPolynomial.map phi (F (e i))) hF0
      (MvPolynomial.map phi q)
    have hqSwap : genericIncidenceChartHom K (fun i =>
        algebraMap A E (F (e i.succ))/algebraMap A E (F (e 0))) q=0 := by
      rw [he0]
      exact hqv
    exact rational_incidence_relation_field_base_change phi (fun i => F (e i)) q hqSwap
end APSCounting893.Main
end Component_22

open APSCounting893.Main
theorem solution
    {K : Type} [Field K] {r m : ℕ} (F : Fin (m+1) → MvPolynomial (Fin r) K)
    (hdim : ringKrullDim (Algebra.adjoin K (Set.range F))=((r:ℕ∞):WithBot ℕ∞))
    (p : MvPolynomial (Fin (m+1)) K) (hp : MvPolynomial.aeval F p=0)
    (hp0 : MvPolynomial.eval (0 : Fin (m+1) → K) p≠0)
    (j : Fin (m+1)) (hj : F j≠0)
    (d : ℕ) (hd : 0<d) (hdeg : ∀ i,(F i).totalDegree≤d) :
    ∃ q : MvPolynomial (Fin (r+1) × Fin (m+1)) K,
      q≠0 ∧ q.totalDegree≤(r+1)*d^r ∧
      ∀ (L : Type) [Field L] (phi : K →+* L) (s : L) (x : Fin r → L)
        (B : Fin (r+1) × Fin (m+1) → L),
        let z : Fin (m+1) → L := fun i => s*MvPolynomial.eval x (MvPolynomial.map phi (F i))
        MvPolynomial.eval (fun a : Fin (r+1) × Fin (m+1) =>
          z j*B a-(∑ t : Fin (m+1),z t*B (a.1,t))*(if a.2=j then 1 else 0))
          (MvPolynomial.map phi q)=0 := by
  exact universal_full_source_incidence_certificate F hdim p hp hp0 j hj d hd hdeg


-- Prove2me | solution 1 for APSCounting893.Main.full_dimension_aps_augmentation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T10:31:00.161156+00:00
-- url     : https://prove2.me/submissions/5fb85155-b2ec-42ca-9239-8010472f6cf7

import Definitions.hex_4c.hex_55.Def_APSCounting893_Main_GenericFiberCoordinate
import Definitions.hex_46.hex_5a.Def_APSCounting893_Main_Geometry
import Mathlib.RingTheory.MvPolynomial.Ideal
import Theorems.hex_fe.hex_05.Thm_APSCounting893_Main_characteristic_free_generic_fiber_dimension
import Theorems.hex_02.hex_26.Thm_APSCounting893_Main_origin_relations_descent
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
noncomputable def fullDimensionAugmentation {R : Type} [CommRing R] {n m : ℕ}
    (F : Fin m → MvPolynomial (Fin n) R) : Fin (m+(n+1)) → MvPolynomial (Fin (n+1)) R :=
  Fin.addCases (fun j => MvPolynomial.rename Fin.succ (F j))
    (Fin.cases (MvPolynomial.X 0) (fun i => MvPolynomial.X 0*MvPolynomial.X i.succ))
noncomputable def augmentationInputZero {R : Type} [CommRing R] (n : ℕ) :
    MvPolynomial (Fin (n+1)) R →+* MvPolynomial (Fin n) R :=
  MvPolynomial.eval₂Hom MvPolynomial.C (Fin.cases 0 (fun i => MvPolynomial.X i))
noncomputable def augmentationOutputZero {R : Type} [CommRing R] (n m : ℕ) :
    MvPolynomial (Fin (m+(n+1))) R →+* MvPolynomial (Fin m) R :=
  MvPolynomial.eval₂Hom MvPolynomial.C (Fin.addCases (fun i => MvPolynomial.X i) (fun _ => 0))
lemma augmentation_input_zero_rename {R : Type} [CommRing R] (n : ℕ) (p : MvPolynomial (Fin n) R) :
    augmentationInputZero n (MvPolynomial.rename Fin.succ p)=p := by
  have h : (augmentationInputZero (R:=R) n).comp
      (MvPolynomial.rename (R:=R) (Fin.succ : Fin n → Fin (n+1))).toRingHom=RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [augmentationInputZero]
    · intro i
      simp [augmentationInputZero]
  exact congrArg (fun f : MvPolynomial (Fin n) R →+* MvPolynomial (Fin n) R => f p) h
lemma augmentation_input_zero_coordinate {R : Type} [CommRing R] {n m : ℕ}
    (F : Fin m → MvPolynomial (Fin n) R) (j : Fin (m+(n+1))) :
    augmentationInputZero n (fullDimensionAugmentation F j)=Fin.addCases F (fun _ => 0) j := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [fullDimensionAugmentation,Fin.addCases_left,augmentation_input_zero_rename]
  · simp only [fullDimensionAugmentation,Fin.addCases_right]
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [augmentationInputZero]
    · simp [augmentationInputZero]
lemma augmentation_annihilator_lift {R : Type} [CommRing R] {n m : ℕ}
    (F : Fin m → MvPolynomial (Fin n) R) (p : MvPolynomial (Fin m) R) :
    MvPolynomial.eval₂Hom MvPolynomial.C (fullDimensionAugmentation F)
        (MvPolynomial.rename (Fin.castAdd (n+1)) p)=
      MvPolynomial.rename Fin.succ (MvPolynomial.eval₂Hom MvPolynomial.C F p) := by
  let h1 := (MvPolynomial.eval₂Hom MvPolynomial.C (fullDimensionAugmentation F)).comp
    (MvPolynomial.rename (R:=R) (Fin.castAdd (n+1) : Fin m → Fin (m+(n+1)))).toRingHom
  let h2 := (MvPolynomial.rename (R:=R) (Fin.succ : Fin n → Fin (n+1))).toRingHom.comp (MvPolynomial.eval₂Hom MvPolynomial.C F)
  have h : h1=h2 := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [h1,h2]
    · intro i
      simp [h1,h2,fullDimensionAugmentation]
  exact congrArg (fun f : MvPolynomial (Fin m) R →+* MvPolynomial (Fin (n+1)) R => f p) h
lemma augmentation_annihilator_restrict {R : Type} [CommRing R] {n m : ℕ}
    (F : Fin m → MvPolynomial (Fin n) R) (p : MvPolynomial (Fin (m+(n+1))) R) :
    MvPolynomial.eval₂Hom MvPolynomial.C F (augmentationOutputZero n m p)=
      augmentationInputZero n (MvPolynomial.eval₂Hom MvPolynomial.C (fullDimensionAugmentation F) p) := by
  let h1 := (MvPolynomial.eval₂Hom MvPolynomial.C F).comp (augmentationOutputZero n m)
  let h2 := (augmentationInputZero n).comp (MvPolynomial.eval₂Hom MvPolynomial.C (fullDimensionAugmentation F))
  have h : h1=h2 := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [h1,h2,augmentationInputZero,augmentationOutputZero]
    · intro i
      simp only [h1,h2,RingHom.comp_apply,MvPolynomial.eval₂Hom_X',augmentationOutputZero,
        augmentation_input_zero_coordinate]
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp [MvPolynomial.eval₂Hom_X',Fin.addCases_left,augmentation_input_zero_coordinate]
      · simp [MvPolynomial.eval₂Hom_X',Fin.addCases_right,augmentation_input_zero_coordinate]
  exact congrArg (fun f : MvPolynomial (Fin (m+(n+1))) R →+* MvPolynomial (Fin n) R => f p) h
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma augmentation_output_zero_eval {R : Type} [CommRing R] (n m : ℕ)
    (p : MvPolynomial (Fin (m+(n+1))) R) :
    MvPolynomial.eval (fun _ : Fin m => (0:R)) (augmentationOutputZero n m p)=
      MvPolynomial.eval (fun _ : Fin (m+(n+1)) => (0:R)) p := by
  let h1 := (MvPolynomial.eval (fun _ : Fin m => (0:R))).comp (augmentationOutputZero n m)
  let h2 := MvPolynomial.eval (fun _ : Fin (m+(n+1)) => (0:R))
  have h : h1=h2 := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [h1,h2,augmentationOutputZero]
    · intro i
      simp only [h1,h2,RingHom.comp_apply,augmentationOutputZero,MvPolynomial.eval₂Hom_X']
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp
      · simp
  exact congrArg (fun f : MvPolynomial (Fin (m+(n+1))) R →+* R => f p) h
lemma augmentation_lift_eval {R : Type} [CommRing R] (n m : ℕ) (p : MvPolynomial (Fin m) R) :
    MvPolynomial.eval (fun _ : Fin (m+(n+1)) => (0:R))
        (MvPolynomial.rename (Fin.castAdd (n+1)) p)=MvPolynomial.eval (fun _ : Fin m => (0:R)) p := by
  rw [MvPolynomial.eval_rename]
  rfl
lemma augmentation_annihilator_origin_iff {R : Type} [CommRing R] {n m : ℕ}
    (F : Fin m → MvPolynomial (Fin n) R) :
    (∀ p : MvPolynomial (Fin (m+(n+1))) R,
      MvPolynomial.eval₂Hom MvPolynomial.C (fullDimensionAugmentation F) p=0 →
        MvPolynomial.eval (fun _ : Fin (m+(n+1)) => (0:R)) p=0) ↔
    (∀ q : MvPolynomial (Fin m) R,MvPolynomial.eval₂Hom MvPolynomial.C F q=0 →
      MvPolynomial.eval (fun _ : Fin m => (0:R)) q=0) := by
  constructor
  · intro h q hq
    have hRel : MvPolynomial.eval₂Hom MvPolynomial.C (fullDimensionAugmentation F)
        (MvPolynomial.rename (Fin.castAdd (n+1)) q)=0 := by
      rw [augmentation_annihilator_lift,hq,map_zero]
    have hZero := h (MvPolynomial.rename (Fin.castAdd (n+1)) q) hRel
    rwa [augmentation_lift_eval] at hZero
  · intro h p hp
    have hRel := augmentation_annihilator_restrict F p
    rw [hp,map_zero] at hRel
    have hZero := h (augmentationOutputZero n m p) hRel
    rwa [augmentation_output_zero_eval] at hZero
lemma full_dimension_augmentation_aps_iff_proof (k : Type) [Field k] {n m : ℕ}
    (F : Fin m → MvPolynomial (Fin n) k) :
    ((0 : Affine (AlgebraicClosure k) (m+(n+1)))∈imageClosure (fun j =>
      MvPolynomial.map (algebraMap k (AlgebraicClosure k)) (fullDimensionAugmentation F j))) ↔
    ((0 : Affine (AlgebraicClosure k) m)∈imageClosure (fun j =>
      MvPolynomial.map (algebraMap k (AlgebraicClosure k)) (F j))) := by
  exact (origin_relations_descent (E:=AlgebraicClosure k) (fullDimensionAugmentation F)).trans
    ((augmentation_annihilator_origin_iff F).trans (origin_relations_descent (E:=AlgebraicClosure k) F).symm)
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma generic_fiber_diagonal_evaluation_polynomial {k : Type} [Field k] {n : ℕ}
    (p : MvPolynomial (Fin n) k) :
    MvPolynomial.aeval (fun i : Fin n => algebraMap (MvPolynomial (Fin n) k)
        (FractionRing (MvPolynomial (Fin n) k)) (MvPolynomial.X i))
        (MvPolynomial.map (algebraMap k (FractionRing (MvPolynomial (Fin n) k))) p)=
      algebraMap (MvPolynomial (Fin n) k) (FractionRing (MvPolynomial (Fin n) k)) p := by
  let A := MvPolynomial (Fin n) k
  let E := FractionRing A
  let z := fun i : Fin n => algebraMap A E (MvPolynomial.X i)
  have h : (MvPolynomial.aeval z).toRingHom.comp (MvPolynomial.map (algebraMap k E))=algebraMap A E := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply,MvPolynomial.map_C]
      change (MvPolynomial.aeval z) (MvPolynomial.C (algebraMap k E a))=algebraMap A E (MvPolynomial.C a)
      rw [MvPolynomial.aeval_C]
      change algebraMap k E a=algebraMap A E (algebraMap k A a)
      exact IsScalarTower.algebraMap_apply k A E a
    · intro i
      change (MvPolynomial.aeval z) (MvPolynomial.map (algebraMap k E) (MvPolynomial.X i))=algebraMap A E (MvPolynomial.X i)
      rw [MvPolynomial.map_X,MvPolynomial.aeval_X]
  exact congrArg (fun f : A →+* E => f p) h
noncomputable def genericFiberDiagonalPoint {k : Type} [Field k] {n m : ℕ}
    (F : Fin m → MvPolynomial (Fin n) k) :
    GenericFiberCoordinateRing F →ₐ[FractionRing (MvPolynomial (Fin n) k)]
      FractionRing (MvPolynomial (Fin n) k) :=
  Ideal.Quotient.liftₐ (genericFiberIdeal F)
    (MvPolynomial.aeval (fun i : Fin n => algebraMap (MvPolynomial (Fin n) k)
      (FractionRing (MvPolynomial (Fin n) k)) (MvPolynomial.X i))) (by
        change Ideal.span (Set.range (genericFiberPolynomial F))≤RingHom.ker
          (MvPolynomial.aeval (fun i : Fin n => algebraMap (MvPolynomial (Fin n) k)
            (FractionRing (MvPolynomial (Fin n) k)) (MvPolynomial.X i))).toRingHom
        apply Ideal.span_le.mpr
        rintro p ⟨i,rfl⟩
        change MvPolynomial.aeval _ (genericFiberPolynomial F i)=0
        simp only [genericFiberPolynomial,map_sub,MvPolynomial.aeval_C,
          generic_fiber_diagonal_evaluation_polynomial,Algebra.algebraMap_self_apply,sub_self])
lemma generic_fiber_constants_surjective_of_coordinates {k : Type} [Field k] {n m : ℕ}
    (F : Fin m → MvPolynomial (Fin n) k)
    (hX : ∀ i : Fin n,Ideal.Quotient.mk (genericFiberIdeal F) (MvPolynomial.X i)=
      algebraMap (FractionRing (MvPolynomial (Fin n) k)) (GenericFiberCoordinateRing F)
        (algebraMap (MvPolynomial (Fin n) k) (FractionRing (MvPolynomial (Fin n) k)) (MvPolynomial.X i))) :
    Function.Surjective (algebraMap (FractionRing (MvPolynomial (Fin n) k)) (GenericFiberCoordinateRing F)) := by
  let A := MvPolynomial (Fin n) k
  let E := FractionRing A
  let Q := GenericFiberCoordinateRing F
  let ev : MvPolynomial (Fin n) E →ₐ[E] E := MvPolynomial.aeval (fun i => algebraMap A E (MvPolynomial.X i))
  have h : Ideal.Quotient.mkₐ E (genericFiberIdeal F)=(Algebra.ofId E Q).comp ev := by
    apply MvPolynomial.algHom_ext
    intro i
    change Ideal.Quotient.mk (genericFiberIdeal F) (MvPolynomial.X i)=
      algebraMap E Q (ev (MvPolynomial.X i))
    simp only [ev,MvPolynomial.aeval_X]
    exact hX i
  intro q
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective q
  refine ⟨ev p,?_⟩
  exact (congrArg (fun g : MvPolynomial (Fin n) E →ₐ[E] Q => g p) h).symm
lemma generic_fiber_field_equiv_of_coordinates {k : Type} [Field k] {n m : ℕ}
    (F : Fin m → MvPolynomial (Fin n) k)
    (hX : ∀ i : Fin n,Ideal.Quotient.mk (genericFiberIdeal F) (MvPolynomial.X i)=
      algebraMap (FractionRing (MvPolynomial (Fin n) k)) (GenericFiberCoordinateRing F)
        (algebraMap (MvPolynomial (Fin n) k) (FractionRing (MvPolynomial (Fin n) k)) (MvPolynomial.X i))) :
    Nonempty (FractionRing (MvPolynomial (Fin n) k) ≃ₐ[FractionRing (MvPolynomial (Fin n) k)] GenericFiberCoordinateRing F) := by
  let E := FractionRing (MvPolynomial (Fin n) k)
  let Q := GenericFiberCoordinateRing F
  have hInj : Function.Injective (Algebra.ofId E Q) := by
    intro a b h
    have h' := congrArg (genericFiberDiagonalPoint F) h
    exact ((genericFiberDiagonalPoint F).commutes a).symm.trans
      (h'.trans ((genericFiberDiagonalPoint F).commutes b))
  exact ⟨AlgEquiv.ofBijective (Algebra.ofId E Q)
    ⟨hInj,generic_fiber_constants_surjective_of_coordinates F hX⟩⟩
end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma augmentation_generic_fiber_coordinates {k : Type} [Field k] {n m : ℕ}
    (F : Fin m → MvPolynomial (Fin n) k) :
    let G := fullDimensionAugmentation F
    ∀ i : Fin (n+1),Ideal.Quotient.mk (genericFiberIdeal G) (MvPolynomial.X i)=
      algebraMap (FractionRing (MvPolynomial (Fin (n+1)) k)) (GenericFiberCoordinateRing G)
        (algebraMap (MvPolynomial (Fin (n+1)) k) (FractionRing (MvPolynomial (Fin (n+1)) k)) (MvPolynomial.X i)) := by
  classical
  dsimp only
  let G := fullDimensionAugmentation F
  let A := MvPolynomial (Fin (n+1)) k
  let E := FractionRing A
  let Q := GenericFiberCoordinateRing G
  let q : MvPolynomial (Fin (n+1)) E →+* Q := Ideal.Quotient.mk (genericFiberIdeal G)
  let z := fun i : Fin (n+1) => algebraMap A E (MvPolynomial.X i)
  have hRelation (j : Fin (m+(n+1))) : q (genericFiberPolynomial G j)=0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self j))
  have h0 : q (MvPolynomial.X 0)=algebraMap E Q (z 0) := by
    have h := hRelation ((0:Fin (n+1)).natAdd m)
    simp only [genericFiberPolynomial,G,fullDimensionAugmentation,Fin.addCases_right,
      Fin.cases_zero,MvPolynomial.map_X,map_sub] at h
    change q (MvPolynomial.X 0)-algebraMap E Q (z 0)=0 at h
    exact sub_eq_zero.mp h
  have hz0 : z 0≠0 :=
    (map_ne_zero_iff (algebraMap A E) (IsFractionRing.injective A E)).mpr
      (MvPolynomial.X_ne_zero (0:Fin (n+1)))
  have hInv : algebraMap E Q ((z 0)⁻¹)*algebraMap E Q (z 0)=1 := by
    rw [←map_mul,inv_mul_cancel₀ hz0,map_one]
  have hSucc (i : Fin n) : q (MvPolynomial.X i.succ)=algebraMap E Q (z i.succ) := by
    have h := hRelation (i.succ.natAdd m)
    simp only [genericFiberPolynomial,G,fullDimensionAugmentation,Fin.addCases_right,
      Fin.cases_succ,MvPolynomial.map_X,map_sub,map_mul] at h
    change q (MvPolynomial.X 0)*q (MvPolynomial.X i.succ)-
      algebraMap E Q (z 0)*algebraMap E Q (z i.succ)=0 at h
    have hMul := sub_eq_zero.mp h
    rw [h0] at hMul
    have hCancel := congrArg (fun a : Q => algebraMap E Q ((z 0)⁻¹)*a) hMul
    simpa only [←mul_assoc,hInv,one_mul] using hCancel
  intro i
  exact Fin.cases h0 hSucc i
end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma augmentation_generic_fiber_dimension {k : Type} [Field k] {n m : ℕ}
    (F : Fin m → MvPolynomial (Fin n) k) :
    ringKrullDim (GenericFiberCoordinateRing (fullDimensionAugmentation F))=0 := by
  obtain ⟨e⟩ := generic_fiber_field_equiv_of_coordinates (fullDimensionAugmentation F)
    (augmentation_generic_fiber_coordinates F)
  rw [←e.toRingEquiv.ringKrullDim]
  exact ringKrullDim_eq_zero_of_field _
lemma augmentation_image_dimension {k : Type} [Field k] [Infinite k] {n m : ℕ}
    (F : Fin m → MvPolynomial (Fin n) k) :
    RSCapacity.algDim (imageClosure (fullDimensionAugmentation F))=((n+1 : ℕ∞) : WithBot ℕ∞) := by
  have h := characteristic_free_generic_fiber_dimension (fullDimensionAugmentation F)
  rw [augmentation_generic_fiber_dimension,zero_add] at h
  exact h
lemma augmentation_map {R S : Type} [CommRing R] [CommRing S] (phi : R →+* S)
    {n m : ℕ} (F : Fin m → MvPolynomial (Fin n) R) (j : Fin (m+(n+1))) :
    MvPolynomial.map phi (fullDimensionAugmentation F j)=
      fullDimensionAugmentation (fun i => MvPolynomial.map phi (F i)) j := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [fullDimensionAugmentation,Fin.addCases_left,MvPolynomial.map_rename]
  · simp only [fullDimensionAugmentation,Fin.addCases_right]
    refine Fin.cases ?_ (fun i => ?_) i
    · simp
    · simp
lemma full_dimension_augmentation_image_dimension_proof (k : Type) [Field k] {n m : ℕ}
    (F : Fin m → MvPolynomial (Fin n) k) :
    RSCapacity.algDim (imageClosure (fun j => MvPolynomial.map
      (algebraMap k (AlgebraicClosure k)) (fullDimensionAugmentation F j)))=
        ((n+1 : ℕ∞) : WithBot ℕ∞) := by
  have h := augmentation_image_dimension (fun j => MvPolynomial.map (algebraMap k (AlgebraicClosure k)) (F j))
  have hMap : (fun j => MvPolynomial.map (algebraMap k (AlgebraicClosure k)) (fullDimensionAugmentation F j))=
      fullDimensionAugmentation (fun j => MvPolynomial.map (algebraMap k (AlgebraicClosure k)) (F j)) := by
    funext j
    exact augmentation_map _ F j
  rw [hMap]
  exact h
end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
lemma full_dimension_aps_augmentation_proof (k : Type) [Field k] {n m : ℕ}
    (F : Fin m → MvPolynomial (Fin n) k) :
    let G := fullDimensionAugmentation F
    (((0 : Affine (AlgebraicClosure k) (m+(n+1)))∈imageClosure
        (fun j => MvPolynomial.map (algebraMap k (AlgebraicClosure k)) (G j))) ↔
      ((0 : Affine (AlgebraicClosure k) m)∈imageClosure
        (fun j => MvPolynomial.map (algebraMap k (AlgebraicClosure k)) (F j)))) ∧
      RSCapacity.algDim (imageClosure (fun j =>
        MvPolynomial.map (algebraMap k (AlgebraicClosure k)) (G j)))=((n+1 : ℕ∞) : WithBot ℕ∞) := by
  exact ⟨full_dimension_augmentation_aps_iff_proof k F,
    full_dimension_augmentation_image_dimension_proof k F⟩
end APSCounting893.Main
end Component_5

open APSCounting893.Main
theorem solution (k : Type) [Field k] {n m : ℕ}
    (F : Fin m → MvPolynomial (Fin n) k) :
    let G : Fin (m+(n+1)) → MvPolynomial (Fin (n+1)) k :=
      Fin.addCases (fun j => MvPolynomial.rename Fin.succ (F j))
        (Fin.cases (MvPolynomial.X 0) (fun i => MvPolynomial.X 0*MvPolynomial.X i.succ))
    (((0 : Affine (AlgebraicClosure k) (m+(n+1)))∈imageClosure
        (fun j => MvPolynomial.map (algebraMap k (AlgebraicClosure k)) (G j))) ↔
      ((0 : Affine (AlgebraicClosure k) m)∈imageClosure
        (fun j => MvPolynomial.map (algebraMap k (AlgebraicClosure k)) (F j)))) ∧
      RSCapacity.algDim (imageClosure (fun j =>
        MvPolynomial.map (algebraMap k (AlgebraicClosure k)) (G j)))=((n+1 : ℕ∞) : WithBot ℕ∞) := by
  exact full_dimension_aps_augmentation_proof k F


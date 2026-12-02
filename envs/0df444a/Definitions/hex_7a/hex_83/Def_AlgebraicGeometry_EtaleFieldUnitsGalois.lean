-- Prove2me | Definitions.hex_7a.hex_83.Def_AlgebraicGeometry_EtaleFieldUnitsGalois
-- name    : AlgebraicGeometry_EtaleFieldUnitsGalois
-- status  : Definition
-- author  : @tomasz
-- created : 2026-12-02T05:59:31.156803+00:00
-- url     : https://prove2.me/theorems/7a83e6cb-8941-5496-a334-3bd4cdeb0be6
-- title:
--   Finite Galois covers and étale cohomology of units over fields
-- statement:
--   The polynomial zero property over finite extensions gives vanishing of positive étale units cohomology via finite Galois Čech covers.
-- source:
--   Stacks Project, Lemma 59.67.12, https://stacks.math.columbia.edu/tag/03RG.

import Definitions.hex_06.hex_f8.Def_AlgebraicGeometry_EtaleFiniteCohomologyBaseChange
import Definitions.hex_24.hex_40.Def_AlgebraicGeometry_EtaleKummerRestriction
import Definitions.hex_87.hex_32.Def_AlgebraicGeometry_EtaleModeledCech
import Definitions.hex_64.hex_c5.Def_AlgebraicGeometry_EtalePullbackAcyclicResolution
import Definitions.hex_45.hex_56.Def_AlgebraicGeometry_EtaleTwoAffineFilteredCohomology

noncomputable section

section

set_option synthInstance.maxHeartbeats 240000

set_option maxHeartbeats 750000

set_option linter.style.haveILetI false

attribute [local instance] etaleHasSheafify etaleHasExt etaleEnoughInjectives

section
set_option autoImplicit false
set_option maxHeartbeats 600000

open scoped BigOperators TensorProduct
open PiTensorProduct LinearMap

noncomputable section

namespace PhilipponAmitsur

variable (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]

/-- Tensor powers indexed by the number of factors. The augmented degree is zero factors. -/
abbrev Terms (n : ℕ) := ⨂[A] _ : Fin n, B

variable {A B}

def insertOne {n : ℕ} (i : Fin (n + 1)) : Terms A B n →ₗ[A] Terms A B (n + 1) :=
  PiTensorProduct.lift ((PiTensorProduct.tprod A (s := fun _ : Fin (n + 1) => B)).curryMid i 1)

@[simp] theorem insertOne_tprod {n : ℕ} (i : Fin (n + 1)) (x : Fin n → B) :
    insertOne (A := A) i (PiTensorProduct.tprod A x) = PiTensorProduct.tprod A (i.insertNth 1 x) := by
  rw [insertOne, PiTensorProduct.lift.tprod]
  rfl

def prepend {n : ℕ} (b : B) : Terms A B n →ₗ[A] Terms A B (n + 1) :=
  PiTensorProduct.lift ((PiTensorProduct.tprod A (s := fun _ : Fin (n + 1) => B)).curryLeft b)

@[simp] theorem prepend_tprod {n : ℕ} (b : B) (x : Fin n → B) :
    prepend (A := A) b (PiTensorProduct.tprod A x) = PiTensorProduct.tprod A (Fin.cons b x) := by
  simp [prepend, PiTensorProduct.lift.tprod, MultilinearMap.curryLeft_apply]

private theorem prepend_one {n : ℕ} :
    prepend (A := A) (n := n) (1 : B) = insertOne 0 := by
  apply PiTensorProduct.ext
  ext x
  simp only [LinearMap.compMultilinearMap_apply, prepend_tprod, insertOne_tprod]
  rw [Fin.insertNth_zero]
  rfl

private theorem insertOne_prepend {n : ℕ} (b : B) (i : Fin (n + 1)) :
    (insertOne (A := A) i.succ).comp (prepend b) =
      (prepend b).comp (insertOne i) := by
  apply PiTensorProduct.ext
  ext x
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, insertOne_tprod,
    prepend_tprod, Fin.insertNth_succ_cons]

variable (A B)

/-- The alternating sum of all unit insertions in the augmented Amitsur complex. -/
def d (n : ℕ) : Terms A B n →ₗ[A] Terms A B (n + 1) :=
  ∑ i : Fin (n + 1), ((-1 : ℤ) ^ (i : ℕ)) • insertOne i

variable {A B}

theorem d_apply (n : ℕ) (z : Terms A B n) :
    d A B n z = ∑ i : Fin (n + 1), ((-1 : ℤ) ^ (i : ℕ)) • insertOne i z := by
  simp only [d, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact map_zsmul
    (LinearMap.evalAddMonoidHom (σ₁₂ := RingHom.id A) (M₂ := Terms A B (n + 1)) z)
    ((-1 : ℤ) ^ (i : ℕ)) (insertOne i)

theorem d_prepend {n : ℕ} (b : B) (z : Terms A B n) :
    d A B (n + 1) (prepend b z) =
      prepend 1 (prepend b z) - prepend b (d A B n z) := by
  have h (i : Fin (n + 1)) : insertOne i.succ (prepend (A := A) b z) =
      prepend b (insertOne i z) := DFunLike.congr_fun (insertOne_prepend b i) z
  rw [d_apply, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_zsmul, ← prepend_one, Fin.val_succ, h,
    pow_succ, mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg]
  rw [d_apply n z, map_sum]
  simp only [map_zsmul]

/-- Consecutive Amitsur differentials compose to zero. -/
theorem d_d (n : ℕ) : (d A B (n + 1)).comp (d A B n) = 0 := by
  induction n with
  | zero =>
    apply PiTensorProduct.ext
    ext x
    have h₁ : d A B 0 = prepend (1 : B) := by
      dsimp only [d]
      rw [Fin.sum_univ_one]
      simpa only [Fin.val_zero, pow_zero, one_zsmul] using prepend_one.symm
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.zero_apply,
      h₁, d_prepend, sub_self]
  | succ n ih =>
    apply PiTensorProduct.ext
    ext x
    have hx : PiTensorProduct.tprod A x = prepend (x 0) (PiTensorProduct.tprod A (Fin.tail x)) := by
      rw [prepend_tprod, Fin.cons_self_tail]
    rw [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, hx, d_prepend, map_sub,
      d_prepend, d_prepend, d_prepend]
    have hz : d A B (n + 1) (d A B n (PiTensorProduct.tprod A (Fin.tail x))) = 0 :=
      DFunLike.congr_fun ih _
    rw [hz, map_sub, map_zero, LinearMap.compMultilinearMap_apply, LinearMap.zero_apply]
    abel

variable (A B)

/-- Splitting off the first factor by multilinearity. -/
private def splitHead (n : ℕ) : Terms A B (n + 1) →ₗ[A] B ⊗[A] Terms A B n :=
  PiTensorProduct.lift <| LinearMap.uncurryLeft
    ((PiTensorProduct.lift (R := A) (s := fun _ : Fin n => B)
      (E := B ⊗[A] Terms A B n)).symm.toLinearMap.comp (TensorProduct.mk A B (Terms A B n)))

private theorem splitHead_tprod (n : ℕ) (x : Fin (n + 1) → B) :
    splitHead A B n (PiTensorProduct.tprod A x) = x 0 ⊗ₜ[A] PiTensorProduct.tprod A (Fin.tail x) := by
  rw [splitHead, PiTensorProduct.lift.tprod]
  simp [LinearMap.uncurryLeft_apply, PiTensorProduct.lift_symm]

private def contraction (n : ℕ) : B ⊗[A] Terms A B (n + 1) →ₗ[A] B ⊗[A] Terms A B n :=
  (TensorProduct.map (LinearMap.mul' A B) LinearMap.id).comp
    ((TensorProduct.assoc A B B (Terms A B n)).symm.toLinearMap.comp
      (LinearMap.lTensor B (splitHead A B n)))

variable {A B}

private theorem contraction_tprod {n : ℕ} (b : B) (x : Fin (n + 1) → B) :
    contraction A B n (b ⊗ₜ[A] PiTensorProduct.tprod A x) = (b * x 0) ⊗ₜ[A] PiTensorProduct.tprod A (Fin.tail x) := by
  simp [contraction, splitHead_tprod]

private theorem contraction_prepend {n : ℕ} (b c : B) (z : Terms A B n) :
    contraction A B n (b ⊗ₜ[A] prepend c z) = (b * c) ⊗ₜ[A] z := by
  have h : (contraction A B n).comp ((TensorProduct.mk A B _) b |>.comp (prepend c)) =
      (TensorProduct.mk A B _) (b * c) := by
    apply PiTensorProduct.ext
    ext x
    simp [contraction_tprod]
  exact DFunLike.congr_fun h z

/-- Multiplying the first two factors contracts the Amitsur complex after tensoring with the cover. -/
private theorem contraction_identity (n : ℕ) :
    (contraction A B (n + 1)).comp (LinearMap.lTensor B (d A B (n + 1))) +
      (LinearMap.lTensor B (d A B n)).comp (contraction A B n) = LinearMap.id := by
  apply TensorProduct.ext
  ext b x
  have hx : PiTensorProduct.tprod A x = prepend (x 0) (PiTensorProduct.tprod A (Fin.tail x)) := by
    rw [prepend_tprod, Fin.cons_self_tail]
  change ((contraction A B (n + 1)).comp (LinearMap.lTensor B (d A B (n + 1))) +
    (LinearMap.lTensor B (d A B n)).comp (contraction A B n))
      (b ⊗ₜ[A] PiTensorProduct.tprod A x) = b ⊗ₜ[A] PiTensorProduct.tprod A x
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.lTensor_tmul]
  rw [hx, d_prepend, TensorProduct.tmul_sub, map_sub, contraction_prepend, contraction_prepend,
    contraction_prepend, LinearMap.lTensor_tmul, mul_one, sub_add_cancel]

private theorem exact_of_contractions
    {P Q T : Type*} [AddCommGroup P] [AddCommGroup Q] [AddCommGroup T]
    [Module A P] [Module A Q] [Module A T]
    (f : P →ₗ[A] Q) (g : Q →ₗ[A] T) (r : Q →ₗ[A] P) (s : T →ₗ[A] Q)
    (hzero : g.comp f = 0) (hcontract : s.comp g + f.comp r = LinearMap.id) :
    Function.Exact f g := by
  rw [LinearMap.exact_iff]
  apply le_antisymm
  · rintro x hx
    change g x = 0 at hx
    refine ⟨r x, ?_⟩
    have h := DFunLike.congr_fun hcontract x
    simpa [hx] using h
  · exact LinearMap.range_le_ker_iff.mpr hzero

/-- Faithfully flat descent gives exactness of the augmented Amitsur complex. -/
theorem exact [Module.FaithfullyFlat A B] (n : ℕ) :
    Function.Exact (d A B n) (d A B (n + 1)) := by
  apply (Module.FaithfullyFlat.lTensor_exact_iff_exact A B _ _).mp
  apply exact_of_contractions _ _ _ _ ?_ (contraction_identity n)
  rw [← LinearMap.lTensor_comp, d_d, LinearMap.lTensor_zero]

/-- The Amitsur complex with arbitrary module coefficients remains exact.
The contraction is constructed before tensoring with the coefficients. -/
theorem exactWithCoefficients [Module.FaithfullyFlat A B] (n : ℕ)
    (M : Type*) [AddCommGroup M] [Module A M] :
    Function.Exact ((d A B n).rTensor M) ((d A B (n + 1)).rTensor M) := by
  refine (Module.FaithfullyFlat.lTensor_exact_iff_exact A B
    (N1 := Terms A B n ⊗[A] M) (N2 := Terms A B (n + 1) ⊗[A] M)
    (N3 := Terms A B (n + 2) ⊗[A] M)
    ((d A B n).rTensor M) ((d A B (n + 1)).rTensor M)).mp ?_
  have h : Function.Exact ((LinearMap.lTensor B (d A B n)).rTensor M)
      ((LinearMap.lTensor B (d A B (n + 1))).rTensor M) := by
    refine exact_of_contractions _ _
      (P := (B ⊗[A] Terms A B n) ⊗[A] M)
      (Q := (B ⊗[A] Terms A B (n + 1)) ⊗[A] M)
      (T := (B ⊗[A] Terms A B (n + 2)) ⊗[A] M)
      ((contraction A B n).rTensor M) ((contraction A B (n + 1)).rTensor M) ?_ ?_
    · rw [← LinearMap.rTensor_comp, ← LinearMap.lTensor_comp, d_d,
        LinearMap.lTensor_zero, LinearMap.rTensor_zero]
    · rw [← LinearMap.rTensor_comp, ← LinearMap.rTensor_comp, ← LinearMap.rTensor_add,
        contraction_identity, LinearMap.rTensor_id]
  exact h.of_ladder_linearEquiv_of_exact
    (e₁ := TensorProduct.assoc A B (Terms A B n) M)
    (e₂ := TensorProduct.assoc A B (Terms A B (n + 1)) M)
    (e₃ := TensorProduct.assoc A B (Terms A B (n + 1 + 1)) M)
    (LinearMap.lTensor_rTensor_comp_assoc (R := A) (P := B) (Q := M) (Terms A B n) (d A B n))
    (LinearMap.lTensor_rTensor_comp_assoc (R := A) (P := B) (Q := M) (Terms A B (n + 1)) (d A B (n + 1)))

end PhilipponAmitsur
end

end


section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators TensorProduct
open AlgebraicGeometry CategoryTheory PiTensorProduct

noncomputable section

namespace PhilipponAmitsur

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

/-- The unit insertions are algebra morphisms on the rings of the affine Čech terms. -/
def insertOneAlg {n : ℕ} (i : Fin (n + 1)) : Terms A B n →ₐ[A] Terms A B (n + 1) :=
  PiTensorProduct.liftAlgHom
    ((PiTensorProduct.tprod A (s := fun _ : Fin (n + 1) => B)).curryMid i 1)
    (by
      change PiTensorProduct.tprod A (i.insertNth 1 1 : Fin (n + 1) → B) = 1
      rw [PiTensorProduct.one_def]
      congr 1
      funext j
      refine Fin.succAboveCases i ?_ (fun k => ?_) j <;> simp)
    (by
      intro x y
      change PiTensorProduct.tprod A (i.insertNth (α := fun _ => B) 1 (x * y)) =
        PiTensorProduct.tprod A (i.insertNth (α := fun _ => B) 1 x) *
          PiTensorProduct.tprod A (i.insertNth (α := fun _ => B) 1 y)
      rw [PiTensorProduct.tprod_mul_tprod]
      congr 1
      funext j
      refine Fin.succAboveCases i ?_ (fun k => ?_) j <;> simp)

@[simp] theorem insertOneAlg_linear {n : ℕ} (i : Fin (n + 1)) :
    (insertOneAlg (A := A) (B := B) i).toLinearMap = insertOne i := rfl

/-- The maps from each factor into the chosen tensor power. -/
def coordinate {n : ℕ} (i : Fin n) : B →ₐ[A] Terms A B n :=
  PiTensorProduct.singleAlgHom (R := A) (A := fun _ : Fin n => B) i

theorem insertOneAlg_coordinate {n : ℕ} (i : Fin (n + 1)) (j : Fin n) :
    (insertOneAlg (A := A) i).comp (coordinate (B := B) j) = coordinate (i.succAbove j) := by
  ext a
  change insertOne (A := A) i (PiTensorProduct.tprod A (MonoidHom.mulSingle _ j a)) =
    PiTensorProduct.tprod A (MonoidHom.mulSingle _ (i.succAbove j) a)
  rw [insertOne_tprod]
  congr 1
  funext k
  refine Fin.succAboveCases i ?_ (fun k => ?_) k
  · simp [Fin.succAbove_ne]
  · simp only [Fin.insertNth_apply_succAbove]
    by_cases hk : k = j
    · subst k
      simp
    · have h' : i.succAbove k ≠ i.succAbove j :=
        fun e => hk (Fin.succAbove_right_injective e)
      simp [Pi.mulSingle_eq_of_ne, hk, h']

variable {S : Type*} [CommRing S] [Algebra A S]

/-- A family of algebra maps out of the factors induces the tensor-power map. -/
def liftCoordinates {n : ℕ} (a : Fin n → B →ₐ[A] S) : Terms A B n →ₐ[A] S :=
  PiTensorProduct.liftAlgHom
    ((MultilinearMap.mkPiAlgebra A (Fin n) S).compLinearMap fun i => (a i).toLinearMap)
    (by simp [MultilinearMap.mkPiAlgebra_apply])
    (by simp [MultilinearMap.mkPiAlgebra_apply, Finset.prod_mul_distrib])

private theorem liftCoordinates_tprod {n : ℕ} (a : Fin n → B →ₐ[A] S) (x : Fin n → B) :
    liftCoordinates a (PiTensorProduct.tprod A x) = ∏ i, a i (x i) := by
  simp [liftCoordinates, PiTensorProduct.lift.tprod, MultilinearMap.mkPiAlgebra_apply]

@[simp] theorem liftCoordinates_coordinate {n : ℕ} (a : Fin n → B →ₐ[A] S) (i : Fin n) :
    (liftCoordinates a).comp (coordinate i) = a i := by
  ext x
  change liftCoordinates a (PiTensorProduct.tprod A (MonoidHom.mulSingle _ i x)) = a i x
  rw [liftCoordinates_tprod, Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.mulSingle_eq_of_ne, hj]
  · simp

theorem existsUnique_liftCoordinates {n : ℕ} (a : Fin n → B →ₐ[A] S) :
    ∃! f : Terms A B n →ₐ[A] S, ∀ i, f.comp (coordinate i) = a i := by
  refine ⟨liftCoordinates a, liftCoordinates_coordinate a, fun g hg => ?_⟩
  exact PiTensorProduct.algHom_ext (fun i => (hg i).trans (liftCoordinates_coordinate a i).symm)

end PhilipponAmitsur
end

end


section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TensorProduct

namespace PhilipponAffineEtaleTorsorCocycle
universe u
variable {R A B C : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
variable [Algebra R A] [Algebra R B] [Algebra R C]

abbrev baseMap (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] :=
  Spec.map (CommRingCat.ofHom (algebraMap R A))

abbrev specMap (k : A →ₐ[R] B) := Spec.map (CommRingCat.ofHom k.toRingHom)

theorem specMap_over (k : A →ₐ[R] B) : specMap k ≫ baseMap R A = baseMap R B := by
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  exact k.commutes x

end PhilipponAffineEtaleTorsorCocycle
end

end


section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open PhilipponAffineEtaleTorsorCocycle (baseMap specMap specMap_over)

noncomputable section

namespace PhilipponAmitsur

universe u

private def onFunctions {C : Type u} [CommRing C] {W : Scheme.{u}}
    (f : W ⟶ Spec (.of C)) : C →+* Γ(W, ⊤) :=
  ((Scheme.ΓSpecIso (.of C)).inv ≫ f.appTop).hom

private theorem onFunctions_comp {C D : Type u} [CommRing C] [CommRing D]
    {W : Scheme.{u}} (f : W ⟶ Spec (.of D)) (k : C →+* D) :
    onFunctions (f ≫ Spec.map (CommRingCat.ofHom k)) = (onFunctions f).comp k := by
  change ((Scheme.ΓSpecIso (.of C)).inv ≫
      (f ≫ Spec.map (CommRingCat.ofHom k)).appTop).hom =
    ((CommRingCat.ofHom k) ≫ (Scheme.ΓSpecIso (.of D)).inv ≫ f.appTop).hom
  rw [Scheme.Hom.comp_appTop, Scheme.ΓSpecIso_inv_naturality_assoc]

private theorem onFunctions_injective {C : Type u} [CommRing C] {W : Scheme.{u}} :
    Function.Injective (onFunctions (C := C) (W := W)) := by
  intro f g h
  apply ext_to_Spec
  exact CommRingCat.hom_ext h

private def fromFunctions {C : Type u} [CommRing C] {W : Scheme.{u}}
    (k : C →+* Γ(W, ⊤)) : W ⟶ Spec (.of C) :=
  (ΓSpec.adjunction.homEquiv W (op (CommRingCat.of C))) (CommRingCat.ofHom k).op

@[simp] private theorem onFunctions_fromFunctions {C : Type u} [CommRing C]
    {W : Scheme.{u}} (k : C →+* Γ(W, ⊤)) : onFunctions (fromFunctions k) = k :=
  congrArg CommRingCat.Hom.hom (ΓSpecIso_inv_ΓSpec_adjunction_homEquiv (CommRingCat.ofHom k))

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

/-- The spectrum of the `n`-fold tensor power is the `n`-fold fibre product
of `Spec B` over `Spec A`, specified by its projection maps. -/
theorem existsUnique_specLift {n : ℕ} {W : Scheme.{u}} (g : W ⟶ Spec (.of A))
    (f : Fin n → (W ⟶ Spec (.of B))) (hf : ∀ i, f i ≫ baseMap A B = g) :
    ∃! l : W ⟶ Spec (.of (Terms A B n)),
      l ≫ baseMap A (Terms A B n) = g ∧
        ∀ i : Fin n, l ≫ specMap (coordinate (A := A) (B := B) i) = f i := by
  let : Algebra A Γ(W, ⊤) := (onFunctions g).toAlgebra
  let a (i : Fin n) : B →ₐ[A] Γ(W, ⊤) :=
    { toRingHom := onFunctions (f i)
      commutes' := fun x => by
        have h := congrArg onFunctions (hf i)
        rw [onFunctions_comp] at h
        exact RingHom.congr_fun h x }
  let k := liftCoordinates a
  let l : W ⟶ Spec (.of (Terms A B n)) := fromFunctions k.toRingHom
  refine ⟨l, ⟨?_, fun i => ?_⟩, fun l' hl' => ?_⟩
  · apply onFunctions_injective
    rw [onFunctions_comp, onFunctions_fromFunctions]
    ext x
    exact k.commutes x
  · apply onFunctions_injective
    rw [onFunctions_comp, onFunctions_fromFunctions]
    exact congrArg AlgHom.toRingHom (liftCoordinates_coordinate a i)
  · let k' : Terms A B n →ₐ[A] Γ(W, ⊤) :=
      { toRingHom := onFunctions l'
        commutes' := fun x => by
          have h := congrArg onFunctions hl'.1
          rw [onFunctions_comp] at h
          exact RingHom.congr_fun h x }
    have hk : k' = k := (existsUnique_liftCoordinates a).unique
      (fun i => by
        apply AlgHom.coe_ringHom_injective
        have h := congrArg onFunctions (hl'.2 i)
        rw [onFunctions_comp] at h
        exact h)
      (liftCoordinates_coordinate a)
    apply onFunctions_injective
    rw [onFunctions_fromFunctions]
    exact congrArg AlgHom.toRingHom hk

/-- Deleting a coordinate induces the corresponding unit insertion on
global functions, and composes each projection with the matching index. -/
theorem specInsertOne_coordinate {n : ℕ} (i : Fin (n + 1)) (j : Fin n) :
    specMap (insertOneAlg (A := A) (B := B) i) ≫ specMap (coordinate j) =
      specMap (coordinate (i.succAbove j)) := by
  rw [← Spec.map_comp]
  change specMap ((insertOneAlg (A := A) (B := B) i).comp (coordinate j)) = _
  rw [insertOneAlg_coordinate]

variable (A B)

/-- The affine cone presenting an iterated fibre product over `Spec A`. -/
def tensorCone (n : ℕ) : WidePullbackCone (fun _ : Fin n => baseMap A B) :=
  WidePullbackCone.mk (baseMap A (Terms A B n))
    (fun i => specMap (coordinate (A := A) (B := B) i)) (fun i => specMap_over (coordinate i))

/-- The tensor-power cone is a wide pullback in schemes. -/
def tensorConeIsLimit (n : ℕ) : IsLimit (tensorCone A B n) := by
  let lift := fun (s : WidePullbackCone (fun _ : Fin n => baseMap A B)) =>
    (existsUnique_specLift s.base s.π s.condition).exists.choose
  have hl (s : WidePullbackCone (fun _ : Fin n => baseMap A B)) :
      lift s ≫ (tensorCone A B n).base = s.base ∧
        ∀ i, lift s ≫ (tensorCone A B n).π i = s.π i :=
    (existsUnique_specLift s.base s.π s.condition).exists.choose_spec
  exact WidePullbackCone.IsLimit.mk _ lift (fun s => (hl s).1) (fun s => (hl s).2)
    (fun s l hb hπ => (existsUnique_specLift s.base s.π s.condition).unique ⟨hb, hπ⟩ (hl s))

/-- Splitting off the first factor of a tensor power presents the
corresponding spectrum as a pullback along `Spec B → Spec A`. -/
theorem tensorHead_isPullback (n : ℕ) :
    IsPullback (specMap (coordinate (A := A) (B := B) (0 : Fin (n + 1))))
      (specMap (insertOneAlg (A := A) (B := B) (0 : Fin (n + 1))))
      (baseMap A B) (baseMap A (Terms A B n)) := by
  let p (i : Fin (n + 1)) := specMap (coordinate (A := A) (B := B) i)
  let d := specMap (insertOneAlg (A := A) (B := B) (0 : Fin (n + 1)))
  let e (i : Fin n) := specMap (coordinate (A := A) (B := B) i)
  have hbase := specMap_over (insertOneAlg (A := A) (B := B) (0 : Fin (n + 1)))
  have hd (i : Fin n) : d ≫ e i = p i.succ := specInsertOne_coordinate 0 i
  let c := PullbackCone.mk (p 0) d ((specMap_over (coordinate 0)).trans hbase.symm)
  apply (IsPullback.of_isLimit (c := c))
  refine PullbackCone.isLimitAux' c (fun s => ?_)
  let a : Fin (n + 1) → (s.pt ⟶ Spec (.of B)) :=
    Fin.cases s.fst (fun i => s.snd ≫ e i)
  have ha (i : Fin (n + 1)) : a i ≫ baseMap A B = s.snd ≫ baseMap A (Terms A B n) := by
    cases i using Fin.cases with
    | zero => exact s.condition
    | succ i =>
        change (s.snd ≫ e i) ≫ baseMap A B = _
        rw [Category.assoc, show e i ≫ baseMap A B = _ from specMap_over (coordinate i)]
  have hex := existsUnique_specLift (s.snd ≫ baseMap A (Terms A B n)) a ha
  let l := hex.exists.choose
  have hl := hex.exists.choose_spec
  refine ⟨l, hl.2 0, ?_, fun {m} hm₁ hm₂ => ?_⟩
  · apply WidePullbackCone.IsLimit.hom_ext (tensorConeIsLimit A B n)
    · change (l ≫ d) ≫ baseMap A (Terms A B n) = s.snd ≫ baseMap A (Terms A B n)
      rw [Category.assoc, hbase]
      exact hl.1
    · intro i
      change (l ≫ d) ≫ e i = s.snd ≫ e i
      rw [Category.assoc, hd]
      exact hl.2 i.succ
  · refine hex.unique ?_ hl
    change m ≫ p 0 = s.fst at hm₁
    change m ≫ d = s.snd at hm₂
    constructor
    · rw [← hbase, ← Category.assoc, hm₂]
    · intro i
      cases i using Fin.cases with
      | zero => exact hm₁
      | succ i =>
          change m ≫ p i.succ = s.snd ≫ e i
          rw [← hd, ← Category.assoc, hm₂]

/-- Tensor powers of an étale algebra give étale affine schemes over the base. -/
theorem tensorBase_etale [Etale (baseMap A B)] : ∀ n : ℕ, Etale (baseMap A (Terms A B n))
  | 0 => by
      let a : Fin 0 → (Spec (.of A) ⟶ Spec (.of B)) := Fin.elim0
      have hex := existsUnique_specLift (𝟙 (Spec (.of A))) a (fun i => i.elim0)
      obtain ⟨l, hl, _⟩ := hex
      let p := baseMap A (Terms A B 0)
      have hl0 : l ≫ p = 𝟙 _ := hl.1
      have hl' : p ≫ l = 𝟙 _ := by
        apply WidePullbackCone.IsLimit.hom_ext (tensorConeIsLimit A B 0)
        · change (p ≫ l) ≫ p = 𝟙 _ ≫ p
          rw [Category.assoc, hl0, Category.comp_id, Category.id_comp]
        · intro i
          exact i.elim0
      have : IsIso p := ⟨⟨l, hl', hl0⟩⟩
      exact inferInstanceAs (Etale p)
  | n + 1 => by
      let d := specMap (insertOneAlg (A := A) (B := B) (0 : Fin (n + 1)))
      have : Etale d := MorphismProperty.of_isPullback (P := @Etale)
        (tensorHead_isPullback A B n) inferInstance
      have : Etale (baseMap A (Terms A B n)) := tensorBase_etale n
      rw [← specMap_over (insertOneAlg (A := A) (B := B) (0 : Fin (n + 1)))]
      exact inferInstanceAs (Etale (d ≫ baseMap A (Terms A B n)))

end PhilipponAmitsur
end

end


section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open PhilipponAffineEtaleTorsorCocycle (baseMap specMap specMap_over)
open scoped Simplicial

noncomputable section

namespace PhilipponAmitsur

universe u
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
  [Etale (baseMap A B)] {X : Scheme.{u}} (g : Spec (.of A) ⟶ X) [Etale g]

abbrev siteBase : X.Etale := Scheme.Etale.mk g
abbrev siteSource : X.Etale := Scheme.Etale.mk (baseMap A B ≫ g)

/-- A morphism of affine spectra viewed in the small étale site of `X`. -/
def siteArrow : siteSource (B := B) g ⟶ siteBase g :=
  MorphismProperty.Over.homMk (baseMap A B) rfl trivial

/-- An affine tensor power, viewed as an object of the small étale site. -/
abbrev siteTensor (n : ℕ) : X.Etale := by
  let : Etale (baseMap A (Terms A B n)) := tensorBase_etale A B n
  exact Scheme.Etale.mk (baseMap A (Terms A B n) ≫ g)

private def siteTensorBase (n : ℕ) : siteTensor (B := B) g n ⟶ siteBase g :=
  MorphismProperty.Over.homMk (baseMap A (Terms A B n)) rfl trivial

private def siteTensorProjection {n : ℕ} (i : Fin n) :
    siteTensor (B := B) g n ⟶ siteSource (B := B) g :=
  MorphismProperty.Over.homMk (specMap (coordinate i))
    (by
      change specMap (coordinate i) ≫ baseMap A B ≫ g = baseMap A (Terms A B n) ≫ g
      rw [← Category.assoc, specMap_over]) trivial

private def siteTensorCone (n : ℕ) : WidePullbackCone (fun _ : Fin n => siteArrow (B := B) g) :=
  WidePullbackCone.mk (siteTensorBase (B := B) g n) (siteTensorProjection (B := B) g)
    (fun i => MorphismProperty.Over.Hom.ext (specMap_over (coordinate i)))

private def siteTensorConeIsLimit (n : ℕ) : IsLimit (siteTensorCone (B := B) g n) := by
  let h (s : WidePullbackCone (fun _ : Fin n => siteArrow (B := B) g)) :=
    existsUnique_specLift s.base.left (fun i => (s.π i).left) (fun i =>
      congrArg (fun a : s.pt ⟶ siteBase g => a.left) (s.condition i))
  let lift (s : WidePullbackCone (fun _ : Fin n => siteArrow (B := B) g)) :
      s.pt ⟶ siteTensor (B := B) g n :=
    MorphismProperty.Over.homMk (h s).exists.choose (by
      change (h s).exists.choose ≫ baseMap A (Terms A B n) ≫ g = s.pt.hom
      rw [← Category.assoc, (h s).exists.choose_spec.1]
      exact MorphismProperty.Over.w s.base) trivial
  refine WidePullbackCone.IsLimit.mk _ lift ?_ ?_ ?_
  · intro s
    exact MorphismProperty.Over.Hom.ext (h s).exists.choose_spec.1
  · intro s i
    exact MorphismProperty.Over.Hom.ext ((h s).exists.choose_spec.2 i)
  · intro s m hb hp
    apply MorphismProperty.Over.Hom.ext
    refine (h s).unique ?_ (h s).exists.choose_spec
    exact ⟨congrArg (fun a : s.pt ⟶ siteBase g => a.left) hb, fun i =>
      congrArg (fun a : s.pt ⟶ siteSource (B := B) g => a.left) (hp i)⟩

/-- The simplices of the actual small étale Čech nerve are the spectra of
the repeated tensor powers of the affine covering algebra. -/
def siteNerveTensorIso (j : ℕ) :
    (Arrow.mk (siteArrow (B := B) g)).cechNerve.obj (op ⦋j⦌) ≅ siteTensor (B := B) g (j + 1) :=
  (limit.isLimit _).conePointUniqueUpToIso (siteTensorConeIsLimit (B := B) g (j + 1))

private theorem siteNerveTensorIso_base (j : ℕ) :
    (siteNerveTensorIso (B := B) g j).hom ≫ siteTensorBase (B := B) g (j + 1) =
      WidePullback.base (fun _ : Fin (j + 1) => siteArrow (B := B) g) :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ (siteTensorConeIsLimit (B := B) g _) none

private theorem siteNerveTensorIso_π (j : ℕ) (i : Fin (j + 1)) :
    (siteNerveTensorIso (B := B) g j).hom ≫ siteTensorProjection (B := B) g i =
      WidePullback.π (fun _ : Fin (j + 1) => siteArrow (B := B) g) i :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ (siteTensorConeIsLimit (B := B) g _) (some i)

/-- A coordinate deletion on tensor powers is an arrow of the small étale site. -/
def siteTensorDelete {n : ℕ} (i : Fin (n + 1)) :
    siteTensor (B := B) g (n + 1) ⟶ siteTensor (B := B) g n :=
  MorphismProperty.Over.homMk (specMap (insertOneAlg i))
    (by
      change specMap (insertOneAlg (A := A) (B := B) i) ≫ baseMap A (Terms A B n) ≫ g =
        baseMap A (Terms A B (n + 1)) ≫ g
      rw [← Category.assoc, specMap_over]) trivial

/-- The affine presentation carries each actual Čech face to deletion of
the matching coordinate in the affine tensor powers. -/
theorem siteNerveTensorIso_face (j : ℕ) (i : Fin (j + 2)) :
    (siteNerveTensorIso (B := B) g (j + 1)).hom ≫ siteTensorDelete (B := B) g i =
      (Arrow.mk (siteArrow (B := B) g)).cechNerve.δ i ≫ (siteNerveTensorIso (B := B) g j).hom := by
  let f := siteArrow (B := B) g
  let d := (Arrow.mk f).cechNerve.δ i
  apply WidePullbackCone.IsLimit.hom_ext (siteTensorConeIsLimit (B := B) g (j + 1))
  · have h : siteTensorDelete (B := B) g i ≫ siteTensorBase (B := B) g (j + 1) =
        siteTensorBase (B := B) g (j + 2) :=
      MorphismProperty.Over.Hom.ext (specMap_over (insertOneAlg i))
    change (_ ≫ _) ≫ siteTensorBase (B := B) g (j + 1) =
      (d ≫ _) ≫ siteTensorBase (B := B) g (j + 1)
    rw [Category.assoc, Category.assoc, h, siteNerveTensorIso_base, siteNerveTensorIso_base]
    exact (WidePullback.lift_base _ _ _ _).symm
  · intro k
    have h : siteTensorDelete (B := B) g i ≫ siteTensorProjection (B := B) g k =
        siteTensorProjection (B := B) g (i.succAbove k) :=
      MorphismProperty.Over.Hom.ext (specInsertOne_coordinate i k)
    change (_ ≫ _) ≫ siteTensorProjection (B := B) g k =
      (d ≫ _) ≫ siteTensorProjection (B := B) g k
    rw [Category.assoc, Category.assoc, h, siteNerveTensorIso_π, siteNerveTensorIso_π]
    symm
    change WidePullback.lift (WidePullback.base (fun _ : Fin (j + 2) => f))
        (fun k' : Fin (j + 1) => WidePullback.π (fun _ : Fin (j + 2) => f) (i.succAbove k'))
        (by simp) ≫ WidePullback.π (fun _ : Fin (j + 1) => f) k = _
    exact WidePullback.lift_π _ _ _ _ _

end PhilipponAmitsur
end

end


section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace PhilipponEtaleFiniteDisjointCohomology

universe u
variable {X : Scheme.{u}} {U : X.Etale} {I : Type u} [Fintype I] {V : I → X.Etale}
  (f : ∀ i, V i ⟶ U) (e : (∐ fun i => (V i).left) ≅ U.left)
  (hf : ∀ i, (f i).left = Sigma.ι (fun i => (V i).left) i ≫ e.hom)

include e hf in
/-- Vanishing of étale cohomology on the summands of a finite disjoint
union implies vanishing on the union. -/
theorem subsingleton_H'_of_coproduct (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (q : ℕ) (h : ∀ i, Subsingleton (F.H' q (V i))) : Subsingleton (F.H' q U) := by
  let Y := fun i => (V i).left
  have hCover : Sieve.ofArrows V f ∈ X.smallEtaleTopology U := by
    apply (Scheme.ofArrows_mem_smallEtaleTopology_iff f).mpr
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨i, y, hy⟩ := (sigmaOpenCover Y).exists_eq (e.inv x)
    refine Set.mem_iUnion.mpr ⟨i, y, ?_⟩
    rw [hf, Scheme.Hom.comp_apply]
    change e.hom (Sigma.ι Y i y) = x
    rw [show Sigma.ι Y i y = e.inv x from hy]
    exact congrArg (fun a : U.left ⟶ U.left => a x) e.inv_hom_id
  refine subsingleton_of_forall_eq 0 fun z => ?_
  apply PhilipponSheafCohomology.class_eq_zero_of_disjoint_gluing X.smallEtaleTopology f
    ?_ F q z (fun i => (h i).elim _ _)
  intro G
  let P := G.obj ⋙ CategoryTheory.forget AddCommGrpCat
  have hP := Presheaf.isSheaf_comp_of_isSheaf X.smallEtaleTopology G.obj
    (CategoryTheory.forget AddCommGrpCat) G.property
  have hSheaf : Presieve.IsSheafFor P (.ofArrows V f) :=
    (Presieve.isSheafFor_iff_generate (.ofArrows V f)).mpr
      ((isSheaf_iff_isSheaf_of_type _ _).mp hP _ hCover)
  constructor
  · intro x y hxy
    apply hSheaf.isSeparatedFor.ext
    rintro _ _ ⟨i⟩
    exact congrFun hxy i
  · intro s
    have hCompat : Presieve.Arrows.Compatible P f s := by
      intro i j W a b hab
      have hh : a.left ≫ Sigma.ι Y i = b.left ≫ Sigma.ι Y j := by
        apply (cancel_mono e.hom).mp
        have hleft : a.left ≫ (f i).left = b.left ≫ (f j).left :=
          congrArg (fun t : W ⟶ U => t.left) hab
        rw [Category.assoc, Category.assoc, ← hf, ← hf]
        exact hleft
      by_cases he : i = j
      · subst j
        have hEq : a = b := MorphismProperty.Over.Hom.ext ((cancel_mono (Sigma.ι Y i)).mp hh)
        rw [hEq]
      · exact (Scheme.subsingleton_sections_of_isEmpty
          (isEmpty_of_commSq_sigmaι_of_ne ⟨hh⟩ he) G).elim _ _
    obtain ⟨t, ht, _⟩ := (Presieve.isSheafFor_arrows_iff (π := f) (P := P)).mp hSheaf s hCompat
    exact ⟨t, funext ht⟩

end PhilipponEtaleFiniteDisjointCohomology
end


section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory IntermediateField Opposite

namespace PhilipponEtaleGaloisCover

universe u

noncomputable section

variable {K : Type u} [Field K]

abbrev fieldMap (L : Type u) [Field L] [Algebra K L] :
    Spec (.of L) ⟶ Spec (.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K L))

instance (L : Type u) [Field L] [Algebra K L] [Module.Finite K L] [IsGalois K L] :
    Etale (fieldMap (K := K) L) := by
  let : Algebra.Etale K L :=
    ⟨Algebra.FormallyEtale.of_isSeparable K L,
      Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  exact (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
    (RingHom.etale_algebraMap.mpr inferInstance)

/-- A nonempty étale scheme over a field has a point over a finite Galois extension. -/
theorem exists_galois_point {Y : Scheme.{u}} (f : Y ⟶ Spec (.of K)) [Etale f] (y : Y) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : Module.Finite K L)
      (_ : IsGalois K L) (s : Spec (.of L) ⟶ Y), s ≫ f = fieldMap L := by
  obtain ⟨i, z, _⟩ := Y.affineCover.exists_eq y
  let W := Y.affineCover.X i
  let A := Γ(W, ⊤)
  let t := W.isoSpec.inv ≫ Y.affineCover.f i ≫ f
  obtain ⟨g, hg⟩ := Spec.map_surjective t
  let : Algebra K A := g.hom.toAlgebra
  have hÉtale : Etale (Spec.map g) :=
    hg.symm ▸ inferInstanceAs (Etale (W.isoSpec.inv ≫ Y.affineCover.f i ≫ f))
  let : Algebra.Etale K A := (HasRingHomProperty.Spec_iff (P := @Etale)).mp hÉtale
  let : Module.Finite K A := Algebra.FormallyUnramified.finite_of_free K A
  let : IsArtinianRing A := isArtinian_of_tower K inferInstance
  let m := (W.isoSpec.hom z : PrimeSpectrum A).asIdeal
  let : m.IsPrime := (W.isoSpec.hom z : PrimeSpectrum A).isPrime
  let : m.IsMaximal := IsArtinianRing.isMaximal_of_isPrime m
  let F := A ⧸ m
  let : Field F := Ideal.Quotient.field m
  let : Module.Finite K F := Module.Finite.of_surjective (Ideal.Quotient.mkₐ K m).toLinearMap
    Ideal.Quotient.mk_surjective
  let e : F →ₐ[K] SeparableClosure K := IsSepClosed.lift
  let : Algebra F (SeparableClosure K) := e.toRingHom.toAlgebra
  let : IsScalarTower K F (SeparableClosure K) := IsScalarTower.of_algebraMap_eq' (by
    exact RingHom.ext fun x => (e.commutes x).symm)
  let L := normalClosure K F (SeparableClosure K)
  let b : A →ₐ[K] L := (IsScalarTower.toAlgHom K F L).comp (Ideal.Quotient.mkₐ K m)
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance,
    Spec.map (CommRingCat.ofHom b.toRingHom) ≫ W.isoSpec.inv ≫ Y.affineCover.f i, ?_⟩
  simp only [Category.assoc]
  change Spec.map (CommRingCat.ofHom b.toRingHom) ≫ t = fieldMap L
  rw [← hg, ← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext fun x => b.commutes x)

variable {X : Scheme.{u}} (g : Spec (.of K) ⟶ X) [Etale g]

abbrev siteSource (L : Type u) [Field L] [Algebra K L] [Module.Finite K L] [IsGalois K L] :
    X.Etale :=
  Scheme.Etale.mk (fieldMap L ≫ g)

/-- A finite Galois extension as a covering arrow of the small étale site. -/
def siteArrow (L : Type u) [Field L] [Algebra K L] [Module.Finite K L] [IsGalois K L] :
    siteSource g L ⟶ Scheme.Etale.mk g :=
  MorphismProperty.Over.homMk (fieldMap L) rfl trivial

theorem siteArrow_cover (L : Type u) [Field L] [Algebra K L] [Module.Finite K L] [IsGalois K L] :
    Sieve.generate (Presieve.singleton (siteArrow g L)) ∈
      X.smallEtaleTopology (Scheme.Etale.mk g) := by
  rw [← Presieve.ofArrows_pUnit.{0} (siteArrow g L)]
  apply (Scheme.ofArrows_mem_smallEtaleTopology_iff (fun _ : PUnit => siteArrow g L)).mpr
  refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨PUnit.unit, ?_⟩
  refine ⟨(default : PrimeSpectrum L), ?_⟩
  exact Subsingleton.elim (α := PrimeSpectrum K) _ _

/-- Each positive-degree class at an étale field object is killed by restriction
to some finite Galois extension of that field. -/
theorem exists_galois_cover_killing_class (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (q : ℕ) (x : F.H' (q + 1) (Scheme.Etale.mk g)) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : Module.Finite K L)
      (_ : IsGalois K L), (F.cohomologyPresheaf (q + 1)).map (siteArrow g L).op x = 0 := by
  let U := Scheme.Etale.mk g
  let : CompactSpace U.left := inferInstanceAs (CompactSpace (PrimeSpectrum K))
  obtain ⟨E, f, _, hsurj, hx⟩ := Scheme.exists_surjective_affine_arrow_killing_class U F q x
  obtain ⟨y, _⟩ := hsurj (default : PrimeSpectrum K)
  obtain ⟨L, _, _, _, _, s, hs⟩ := exists_galois_point f.left y
  have hE : f.left ≫ g = E.hom := MorphismProperty.Over.w f
  let b : siteSource g L ⟶ E := MorphismProperty.Over.homMk s (by
    change s ≫ E.hom = fieldMap L ≫ g
    rw [← hE, ← Category.assoc, hs]) trivial
  have hb : b ≫ f = siteArrow g L := MorphismProperty.Over.Hom.ext hs
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  rw [← hb, op_comp, Functor.map_comp, ConcreteCategory.comp_apply, hx, map_zero]

end

end PhilipponEtaleGaloisCover
end


section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open PhilipponAmitsur

noncomputable section

namespace PhilipponGaloisTensorPower

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

abbrev Indices (K L : Type*) [Field K] [Field L] [Algebra K L] (n : ℕ) :=
  Fin n → L ≃ₐ[K] L

/-- Evaluate the first tensor factor at the identity and the rest at the chosen automorphisms. -/
def component {n : ℕ} (a : Indices K L n) : Terms K L (n + 1) →ₐ[K] L :=
  liftCoordinates (Fin.cons (AlgHom.id K L) fun i => (a i).toAlgHom)

@[simp] theorem component_zero {n : ℕ} (a : Indices K L n) (x : L) :
    component a (coordinate 0 x) = x := by
  exact AlgHom.congr_fun (liftCoordinates_coordinate _ 0) x

@[simp] theorem component_succ {n : ℕ} (a : Indices K L n) (i : Fin n) (x : L) :
    component a (coordinate i.succ x) = a i x := by
  exact AlgHom.congr_fun (liftCoordinates_coordinate _ i.succ) x

abbrev tuple {n : ℕ} (a : Indices K L n) : Indices K L (n + 1) :=
  Fin.cons 1 a

/-- Delete a coordinate and renormalize by the inverse of the new first automorphism. -/
def face {n : ℕ} (i : Fin (n + 2)) (a : Indices K L (n + 1)) : Indices K L n :=
  fun j => (tuple a (i.succAbove 0))⁻¹ * tuple a (i.succAbove j.succ)

private theorem component_coordinate {n : ℕ} (a : Indices K L n) (i : Fin (n + 1)) :
    (component a).comp (coordinate i) = (tuple a i).toAlgHom := by
  refine Fin.cases ?_ (fun j => ?_) i
  · ext x
    simpa only [AlgHom.comp_apply, Fin.cons_zero, AlgEquiv.toAlgHom_apply, AlgEquiv.one_apply]
      using component_zero a x
  · ext x
    simpa only [AlgHom.comp_apply, Fin.cons_succ, AlgEquiv.toAlgHom_apply]
      using component_succ a j x

/-- Restriction to a Čech face deletes a coordinate and acts on the resulting
value by the new first automorphism. -/
theorem component_insertOne {n : ℕ} (i : Fin (n + 2)) (a : Indices K L (n + 1))
    (x : Terms K L (n + 1)) :
    component a (insertOneAlg i x) = tuple a (i.succAbove 0) (component (face i a) x) := by
  refine AlgHom.congr_fun (φ₁ := (component a).comp (insertOneAlg i))
    (φ₂ := (tuple a (i.succAbove 0)).toAlgHom.comp (component (face i a))) ?_ x
  apply PiTensorProduct.algHom_ext
  intro j
  change ((component a).comp (insertOneAlg i)).comp (coordinate j) =
    ((tuple a (i.succAbove 0)).toAlgHom.comp (component (face i a))).comp (coordinate j)
  simp only [AlgHom.comp_assoc, insertOneAlg_coordinate, component_coordinate]
  ext z
  refine Fin.cases ?_ (fun k => ?_) j
  · simp
  · simp [face, AlgEquiv.mul_apply]

/-- Convert the successive steps of a Galois tuple to its vertices with the identity omitted. -/
def vertices (n : ℕ) : Indices K L n ≃ Indices K L n where
  toFun a := fun i => Fin.partialProd a i.succ
  invFun a := fun i => (tuple a i.castSucc)⁻¹ * tuple a i.succ
  left_inv a := by
    have h : (tuple (fun i => Fin.partialProd a i.succ)) = Fin.partialProd a := by
      funext i
      exact Fin.cases (by simp) (by simp) i
    funext i
    change (tuple (fun i => Fin.partialProd a i.succ) i.castSucc)⁻¹ *
      tuple (fun i => Fin.partialProd a i.succ) i.succ = a i
    rw [h, Fin.partialProd_right_inv]
  right_inv a := by
    have h := Fin.partialProd_left_inv (tuple a)
    rw [show tuple a 0 = 1 by simp, one_smul] at h
    funext i
    exact (congrFun h i.succ).trans (Fin.cons_succ _ _ _)

private theorem tuple_vertices {n : ℕ} (a : Indices K L n) :
    tuple (vertices n a) = Fin.partialProd a := by
  funext i
  refine Fin.cases (by simp) (fun j => ?_) i
  exact Fin.cons_succ _ _ _

/-- The first Čech face gives the first, action-twisted term of the group differential. -/
theorem component_insertOne_zero {n : ℕ} (a : Indices K L (n + 1)) (x : Terms K L (n + 1)) :
    component (vertices (n + 1) a) (insertOneAlg 0 x) =
      a 0 (component (vertices n (Fin.tail a)) x) := by
  rw [component_insertOne]
  have h : face 0 (vertices (n + 1) a) = vertices n (Fin.tail a) := by
    funext j
    unfold face
    rw [tuple_vertices]
    simp only [Fin.zero_succAbove, Fin.partialProd_succ', Fin.partialProd_zero, mul_one,
      inv_mul_cancel_left]
    rfl
  rw [h, tuple_vertices, Fin.zero_succAbove, Fin.partialProd_succ', Fin.partialProd_zero, mul_one]

/-- The remaining Čech faces contract adjoining steps or omit the final step. -/
theorem component_insertOne_succ {n : ℕ} (i : Fin (n + 1)) (a : Indices K L (n + 1))
    (x : Terms K L (n + 1)) :
    component (vertices (n + 1) a) (insertOneAlg i.succ x) =
      component (vertices n (Fin.contractNth i (· * ·) a)) x := by
  have h : face i.succ (vertices (n + 1) a) = vertices n (Fin.contractNth i (· * ·) a) := by
    funext j
    unfold face
    rw [tuple_vertices, Fin.succ_succAbove_zero, Fin.partialProd_zero, inv_one, one_mul]
    exact (congrFun (Fin.partialProd_contractNth a i) j.succ).symm
  rw [component_insertOne, Fin.succ_succAbove_zero, tuple_vertices, Fin.partialProd_zero,
    AlgEquiv.one_apply, h]

variable [Module.Finite K L]

private theorem evaluation_surjective (n : ℕ) :
    Function.Surjective (AlgHom.pi fun a : Indices K L n => component a) := by
  classical
  let : Fintype (L ≃ₐ[K] L) := Fintype.ofFinite _
  have hseparate (a b : Indices K L n) (hab : a ≠ b) :
      ∃ t : Terms K L (n + 1), component a t = 1 ∧ component b t = 0 := by
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := by
      by_contra! h
      exact hab (funext h)
    obtain ⟨x, hx⟩ : ∃ x, a i x ≠ b i x := by
      by_contra! h
      exact hi (AlgEquiv.ext h)
    refine ⟨coordinate 0 ((a i x - b i x)⁻¹) *
      (coordinate i.succ x - coordinate 0 (b i x)), ?_, ?_⟩
    · simp [inv_mul_cancel₀ (sub_ne_zero.mpr hx)]
    · simp
  choose t ht using hseparate
  let factor (a b : Indices K L n) := if h : a ≠ b then t a b h else 1
  let e (a : Indices K L n) := ∏ b ∈ Finset.univ.erase a, factor a b
  intro x
  refine ⟨∑ a, coordinate 0 (x a) * e a, ?_⟩
  funext a
  change component a (∑ b, coordinate 0 (x b) * e b) = x a
  rw [map_sum, Fintype.sum_eq_single a]
  · rw [map_mul, component_zero, show component a (e a) = 1 from ?_, mul_one]
    simp only [e, map_prod]
    refine Finset.prod_eq_one fun b hb => ?_
    have hab := (Finset.ne_of_mem_erase hb).symm
    simpa only [factor, dif_pos hab] using (ht a b hab).1
  · intro b hb
    rw [map_mul, show component a (e b) = 0 from ?_, mul_zero]
    simp only [e, map_prod]
    refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hb.symm, Finset.mem_univ _⟩) ?_
    simpa only [factor, dif_pos hb] using (ht b a hb).2

variable [IsGalois K L]

/-- The tensor power of a finite Galois extension splits as the product of its
evaluations indexed by the automorphisms of the factors after the first. -/
def split (n : ℕ) : Terms K L (n + 1) ≃ₐ[K] (Indices K L n → L) := by
  classical
  let : Fintype (L ≃ₐ[K] L) := Fintype.ofFinite _
  let b := (Module.finBasis K L)
  let B := Basis.piTensorProduct (fun _ : Fin (n + 1) => b)
  let : Module.Finite K (Terms K L (n + 1)) := Module.Finite.of_basis B
  have hcard : Fintype.card (L ≃ₐ[K] L) = Module.finrank K L := by
    rw [Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank]
  have hdim : Module.finrank K (Terms K L (n + 1)) =
      Module.finrank K (Indices K L n → L) := by
    rw [Module.finrank_eq_card_basis B, Module.finrank_pi_fintype]
    simp [Indices, hcard, pow_succ]
  let ev := AlgHom.pi fun a : Indices K L n => component a
  exact AlgEquiv.ofBijective ev
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim (f := ev.toLinearMap)).mpr
      (evaluation_surjective n), evaluation_surjective n⟩

@[simp] theorem split_apply (n : ℕ) (x : Terms K L (n + 1)) (a : Indices K L n) :
    split n x a = component a x := rfl

end PhilipponGaloisTensorPower
end

end


section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open PhilipponAmitsur PhilipponGaloisTensorPower
open PhilipponAffineEtaleTorsorCocycle (baseMap specMap specMap_over)
open scoped Simplicial

namespace PhilipponEtaleGaloisNerveCohomology

noncomputable section

universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L] [Module.Finite K L] [IsGalois K L]
  {X : Scheme.{u}} (g : Spec (.of K) ⟶ X) [Etale g]

private def tensorCoproduct (j : ℕ) :
    (∐ fun _ : Indices K L j => Spec (.of L)) ≅ Spec (.of (Terms K L (j + 1))) :=
  asIso (sigmaSpec fun _ : Indices K L j => CommRingCat.of L) ≪≫
    Scheme.Spec.mapIso (split (K := K) (L := L) j).toRingEquiv.toCommRingCatIso.op

private theorem coproduct_inclusion (j : ℕ) (a : Indices K L j) :
    Sigma.ι (fun _ : Indices K L j => Spec (.of L)) a ≫ (tensorCoproduct j).hom =
      specMap (component.{u, u} (K := K) (L := L) a) := by
  change Sigma.ι _ a ≫ sigmaSpec _ ≫ Spec.map _ = _
  rw [← Category.assoc, ι_sigmaSpec, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ => rfl))

private def tensorInclusion (j : ℕ) (a : Indices K L j) :
    PhilipponEtaleGaloisCover.siteSource g L ⟶ siteTensor (B := L) g (j + 1) :=
  MorphismProperty.Over.homMk (specMap (component.{u, u} (K := K) (L := L) a)) (by
    change specMap (component.{u, u} (K := K) (L := L) a) ≫
      baseMap K (Terms K L (j + 1)) ≫ g = baseMap K L ≫ g
    rw [← Category.assoc, specMap_over]) trivial

/-- The cohomology of each Galois Čech term vanishes in every degree in
which it vanishes on the spectrum of the covering field. -/
theorem subsingleton_nerve (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (j q : ℕ)
    (h : Subsingleton (F.H' q (PhilipponEtaleGaloisCover.siteSource g L))) :
    Subsingleton (F.H' q
      ((Arrow.mk (PhilipponEtaleGaloisCover.siteArrow g L)).cechNerve.obj (op ⦋j⦌))) := by
  let : Fintype (Indices K L j) := Fintype.ofFinite _
  let hT := PhilipponEtaleFiniteDisjointCohomology.subsingleton_H'_of_coproduct
    (tensorInclusion g j) (tensorCoproduct j) (fun a => (coproduct_inclusion j a).symm) F q (fun _ => h)
  let e := (F.cohomologyPresheaf q).mapIso (siteNerveTensorIso (B := L) g j).op
  exact ⟨fun x y => (e.addCommGroupIsoToAddEquiv.symm).injective (hT.elim _ _)⟩

end

end PhilipponEtaleGaloisNerveCohomology
end


section
set_option autoImplicit false

open MvPolynomial

namespace PhilipponC1NormSurjectivity

/-- The polynomial zero property of a C1 field makes the norm of every
finite field extension surjective. -/
theorem surjective_norm (K L : Type*) [Field K] [Field L] [Algebra K L] [Module.Finite K L]
    (hC1 : ∀ (n : ℕ) (P : MvPolynomial (Fin n) K), P.totalDegree < n →
      MvPolynomial.constantCoeff P = 0 → ∃ x : Fin n → K, x ≠ 0 ∧ MvPolynomial.eval x P = 0) :
    Function.Surjective (Algebra.norm K : L →* K) := by
  intro c
  classical
  let d := Module.finrank K L
  let b : Module.Basis (Fin d) K L := Module.finBasis K L
  let M : Matrix (Fin d) (Fin d) (MvPolynomial (Fin (d + 1)) K) := fun i j =>
    ∑ k : Fin d, C (Algebra.leftMulMatrix b (b k) i j) * X k.succ
  let P := M.det - C c * X 0 ^ d
  let y (x : Fin (d + 1) → K) : L := ∑ k : Fin d, x k.succ • b k
  have dpos : 0 < d := Module.finrank_pos
  have hM (i j : Fin d) : (M i j).totalDegree ≤ 1 := by
    apply totalDegree_finsetSum_le
    intro k _
    exact (totalDegree_mul _ _).trans (by simp)
  have hdet : M.det.totalDegree ≤ d := by
    rw [Matrix.det_apply]
    apply totalDegree_finsetSum_le
    intro σ _
    refine (totalDegree_smul_le _ _).trans ((totalDegree_finsetProd _ _).trans ?_)
    calc
      ∑ i : Fin d, (M (σ i) i).totalDegree ≤ ∑ _i : Fin d, 1 := Finset.sum_le_sum fun i _ => hM _ _
      _ = d := by simp
  have hdeg : P.totalDegree < d + 1 := by
    refine (totalDegree_sub _ _).trans_lt (Nat.lt_succ_of_le (max_le hdet ?_))
    apply (totalDegree_mul _ _).trans
    simpa only [totalDegree_C, zero_add, totalDegree_X, mul_one] using
      (totalDegree_pow (X (0 : Fin (d + 1)) : MvPolynomial (Fin (d + 1)) K) d)
  have hEval (x : Fin (d + 1) → K) :
      eval x P = Algebra.norm K (y x) - c * x 0 ^ d := by
    dsimp only [P]
    rw [map_sub, map_mul, map_pow, eval_C, eval_X, RingHom.map_det, Algebra.norm_eq_matrix_det b]
    congr 2
    ext i j
    change eval x (M i j) = _
    simp [M, y, Matrix.sum_apply, Matrix.smul_apply, mul_comm]
  have hconst : P.constantCoeff = 0 := by
    rw [← eval_zero, hEval]
    simp [y, Algebra.norm_zero, dpos.ne']
  obtain ⟨x, hx, he⟩ := hC1 (d + 1) P hdeg hconst
  have hy : Algebra.norm K (y x) = c * x 0 ^ d := sub_eq_zero.mp ((hEval x).symm.trans he)
  have hrepr (i : Fin d) : b.repr (y x) i = x i.succ := by
    simp [y, map_sum, Finset.sum_apply, Finsupp.single_apply, Module.Basis.repr_self]
  have h0 : x 0 ≠ 0 := by
    intro hx0
    have hnorm : Algebra.norm K (y x) = 0 := by
      rw [hy, hx0, zero_pow dpos.ne', mul_zero]
    have hzero : y x = 0 := Algebra.norm_eq_zero_iff.mp hnorm
    apply hx
    funext i
    refine Fin.cases hx0 (fun j => ?_) i
    exact (hrepr j).symm.trans (by simp [hzero])
  refine ⟨(x 0)⁻¹ • y x, ?_⟩
  rw [Algebra.smul_def, map_mul, Algebra.norm_algebraMap, hy, inv_pow, mul_left_comm,
    inv_mul_cancel₀ (pow_ne_zero d h0), mul_one]

end PhilipponC1NormSurjectivity
end


section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory groupCohomology

namespace PhilipponGaloisUnitsRepresentation

universe u

scoped instance {A : Type u} [AddCommGroup A] : Module (ULift.{u} ℤ) A :=
  Module.compHom A ULift.ringEquiv.toRingHom

private instance {G A : Type u} [Monoid G] [AddCommGroup A] [DistribMulAction G A] :
    SMulCommClass G (ULift.{u} ℤ) A :=
  ⟨fun g z x => (DistribSMul.toAddMonoidHom A g).map_zsmul z.down x⟩

private instance {G A : Type u} [Monoid G] [CommGroup A] [MulDistribMulAction G A] :
    DistribMulAction G (Additive A) :=
  DistribMulAction.compHom (Additive A)
    ((monoidEndToAdditive A).toMonoidHom.comp (MulDistribMulAction.toMonoidEnd G A))

variable (K L : Type u) [Field K] [Field L] [Algebra K L]

/-- The action of the Galois group on units, with integer scalars lifted to
the universe of the fields. -/
def unitsRep : Rep (ULift.{u} ℤ) (L ≃ₐ[K] L) :=
  Rep.ofDistribMulAction (ULift.{u} ℤ) (L ≃ₐ[K] L) (Additive Lˣ)

theorem norm_units_eq [Module.Finite K L] [IsGalois K L] (x : Lˣ) :
    ((Additive.toMul ((unitsRep K L).norm.hom (Additive.ofMul x)) : Lˣ) : L) =
      algebraMap K L (Algebra.norm K (x : L)) := by
  simp [unitsRep, Algebra.norm_eq_prod_automorphisms, Representation.norm]
  change ((Additive.toMul (∑ g : L ≃ₐ[K] L, Additive.ofMul (g • x)) : Lˣ) : L) = _
  rw [toMul_sum]
  simp [AlgEquiv.smul_units_def]

/-- Hilbert 90 for the lifted integer representation of the units. -/
theorem subsingleton_H1 [Module.Finite K L] : Subsingleton (H1 (unitsRep K L)) := by
  refine subsingleton_of_forall_eq 0 fun x => H1_induction_on x fun y => ?_
  apply (H1π_eq_zero_iff y).mpr
  have hy : IsMulCocycle₁ (fun g : L ≃ₐ[K] L => (Additive.toMul (y g) : Lˣ)) := by
    intro g h
    exact congrArg (fun a : Additive Lˣ => a.toMul) ((mem_cocycles₁_iff _).mp y.property g h)
  obtain ⟨v, hv⟩ := isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units _ hy
  exact ⟨Additive.ofMul v, funext fun g => congrArg Additive.ofMul (hv g)⟩

end PhilipponGaloisUnitsRepresentation
end


section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Rep Rep.FiniteCyclicGroup
open PhilipponGaloisUnitsRepresentation
open scoped PhilipponGaloisUnitsRepresentation

namespace PhilipponC1CyclicCohomology

universe u

attribute [local instance] IsCyclic.commGroup

/-- The units of a finite cyclic Galois extension of a C1 field have zero
positive group cohomology. -/
theorem subsingleton_groupCohomology_units (K L : Type u) [Field K] [Field L]
    [Algebra K L] [Module.Finite K L] [IsGalois K L] [IsCyclic (L ≃ₐ[K] L)]
    (hC1 : ∀ (n : ℕ) (P : MvPolynomial (Fin n) K), P.totalDegree < n →
      MvPolynomial.constantCoeff P = 0 →
      ∃ x : Fin n → K, x ≠ 0 ∧ MvPolynomial.eval x P = 0) (q : ℕ) :
    Subsingleton (groupCohomology (unitsRep K L) (q + 1)) := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := L ≃ₐ[K] L)
  let A := unitsRep K L
  let i := q + 1
  let : NeZero i := ⟨Nat.succ_ne_zero q⟩
  change Subsingleton (groupCohomology A i)
  refine subsingleton_of_forall_eq 0 fun z => ?_
  rcases Nat.even_or_odd i with hi | hi
  · let p := groupCohomologyπEven A g hg i hi
    have hp : Function.Surjective p := (ModuleCat.epi_iff_surjective p).mp inferInstance
    obtain ⟨x, rfl⟩ := hp z
    apply (groupCohomologyπEven_eq_zero_iff A g hg i hi x).mpr
    have hgen : A.ρ g x.val = x.val :=
      sub_eq_zero.mp (show A.ρ g x.val - x.val = 0 from x.property)
    have hinv := (Representation.mem_invariants_iff_of_forall_mem_zpowers A.ρ g hg x.val).mpr hgen
    let u : Lˣ := Additive.toMul x.val
    have hfix (σ : L ≃ₐ[K] L) : σ (u : L) = (u : L) :=
      congrArg (fun a : A.V => ((Additive.toMul a : Lˣ) : L)) (hinv σ)
    obtain ⟨c, hc⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (u : L)).mpr hfix
    obtain ⟨v, hv⟩ := PhilipponC1NormSurjectivity.surjective_norm K L hC1 c
    have hvne : v ≠ 0 := by
      intro hv0
      apply Units.ne_zero u
      rw [← hc, ← hv, hv0, Algebra.norm_zero, map_zero]
    let w : Lˣ := Units.mk0 v hvne
    refine ⟨Additive.ofMul w, ?_⟩
    change A.norm.hom _ = x.val
    apply Additive.toMul.injective
    apply Units.ext
    exact (norm_units_eq K L w).trans
      ((congrArg (algebraMap K L) hv).trans hc)
  · let p := groupCohomologyπOdd A g hg i hi
    have hp : Function.Surjective p := (ModuleCat.epi_iff_surjective p).mp inferInstance
    obtain ⟨x, rfl⟩ := hp z
    apply (groupCohomologyπOdd_eq_zero_iff A g hg i hi x).mpr
    exact (groupCohomologyπOdd_eq_zero_iff A g hg 1 (by decide) x).mp
      ((subsingleton_H1 K L).elim _ _)

end PhilipponC1CyclicCohomology
end


section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory IntermediateField
open PhilipponGaloisUnitsRepresentation
open scoped PhilipponGaloisUnitsRepresentation

noncomputable section

namespace PhilipponGaloisUnitsFixedField

universe u

variable {K L : Type u} [Field K] [Field L] [Algebra K L] [Module.Finite K L]

/-- Restricting the action on units to a subgroup computes the cohomology
of the extension over its fixed field. -/
def cohomologyRestrictIso (S : Subgroup (L ≃ₐ[K] L)) (q : ℕ) :
    groupCohomology (Rep.res S.subtype (unitsRep K L)) q ≅
      groupCohomology (unitsRep (fixedField S) L) q :=
  groupCohomology.mapIso (subgroupEquivAlgEquiv S) (LinearEquiv.refl (ULift.{u} ℤ) _) (fun _ => by
    ext x
    rfl) q

variable [IsGalois K L]

private def fixedUnitsEquiv (S : Subgroup (L ≃ₐ[K] L)) :
    Additive ((fixedField S)ˣ) ≃ₗ[ULift.{u} ℤ]
      Representation.invariants ((unitsRep K L).ρ.comp S.subtype) := by
  let F := fixedField S
  let incl := (Units.map F.subtype.toMonoidHom).toAdditive
  let V := Representation.invariants ((unitsRep K L).ρ.comp S.subtype)
  let mapUnits : Additive Fˣ →ₗ[ULift.{u} ℤ] Additive Lˣ :=
    { incl with map_smul' := fun r x => incl.map_zsmul r.down x }
  let f : Additive Fˣ →ₗ[ULift.{u} ℤ] V :=
    mapUnits.codRestrict V (fun x σ => by
      apply Additive.toMul.injective
      apply Units.ext
      exact x.toMul.val.property σ)
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    apply Additive.toMul.injective
    apply Units.ext
    apply Subtype.ext
    exact congrArg (fun z : V => (Additive.toMul z.val : Lˣ).val) h
  · intro y
    let yUnit : Lˣ := Additive.toMul y.val
    have hfix : (yUnit : L) ∈ F := fun σ =>
      congrArg (fun z : (unitsRep K L).V => (Additive.toMul z : Lˣ).val) (y.property σ)
    let z : F := ⟨yUnit, hfix⟩
    have hz : z ≠ 0 := fun h => Units.ne_zero yUnit (congrArg Subtype.val h)
    refine ⟨Additive.ofMul (Units.mk0 z hz), Subtype.ext ?_⟩
    apply Additive.toMul.injective
    apply Units.ext
    rfl

/-- The quotient representation on the subgroup-invariant units is the
usual Galois representation on the units of the fixed field. -/
def cohomologyQuotientIso (S : Subgroup (L ≃ₐ[K] L)) [S.Normal] (q : ℕ) :
    groupCohomology ((unitsRep K L).quotientToInvariants S) q ≅
      groupCohomology (unitsRep K (fixedField S)) q := by
  let F := fixedField S
  let e := IsGalois.normalAutEquivQuotient S
  let A := (unitsRep K L).quotientToInvariants S
  let B := unitsRep K F
  let f : B.V ≃ₗ[ULift.{u} ℤ] A.V := fixedUnitsEquiv S
  refine (groupCohomology.mapIso e.symm f (A := A) (B := B) ?_ q).symm
  intro g
  obtain ⟨σ, rfl⟩ := (AlgEquiv.restrictNormalHom_surjective L) g
  rw [← IsGalois.normalAutEquivQuotient_apply S σ]
  change f.toLinearMap ∘ₗ B.ρ (e σ) = A.ρ (e.symm (e σ)) ∘ₗ f.toLinearMap
  rw [MulEquiv.symm_apply_apply]
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  apply Additive.toMul.injective
  apply Units.ext
  let w : Additive Fˣ := x
  change ((e σ) (w.toMul : F) : L) = σ (w.toMul : F)
  exact AlgEquiv.restrictNormalHom_apply F σ (w.toMul : F)

end PhilipponGaloisUnitsFixedField
end

end


section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits

namespace PhilipponGroupCohomologyInjectives

universe u

/-- Positive group cohomology vanishes on injective representations. -/
theorem isZero_groupCohomology_succ_of_injective
    {k G : Type u} [CommRing k] [Group G] (A : Rep.{u} k G) [Injective A] (n : ℕ) :
    IsZero (groupCohomology A (n + 1)) := by
  let P := Rep.barResolution k G
  let L := (linearYoneda k (Rep.{u} k G)).obj A
  let U := forget₂ (ModuleCat.{u} k) AddCommGrpCat.{u}
  let E := preadditiveYonedaObj A ⋙ forget₂ (ModuleCat.{u} (End A)) AddCommGrpCat.{u}
  let e : L ⋙ U ≅ E := Iso.refl _
  let : PreservesFiniteColimits (preadditiveYonedaObj A) :=
    preservesFiniteColimits_preadditiveYonedaObj_of_injective A
  let : PreservesFiniteColimits E :=
    comp_preservesFiniteColimits (preadditiveYonedaObj A) _
  let : PreservesFiniteLimits (L ⋙ U) := preservesFiniteLimits_of_natIso e.symm
  let : PreservesFiniteColimits (L ⋙ U) := preservesFiniteColimits_of_natIso e.symm
  let : PreservesFiniteLimits L := preservesFiniteLimits_of_reflects_of_preserves L U
  let : PreservesFiniteColimits L := preservesFiniteColimits_of_reflects_of_preserves L U
  refine IsZero.of_iso ?_ (groupCohomologyIso A (n + 1) P)
  apply (HomologicalComplex.exactAt_iff_isZero_homology _ _).mp
  exact (show (P.complex.op.sc (n + 1)).Exact from (P.complex_exactAt_succ n).op).map L

/-- Degree-zero group cohomology is the group of maps from the trivial representation. -/
noncomputable def degreeZeroHomEquiv {k G : Type u} [CommRing k] [Group G] (A : Rep.{u} k G) :
    groupCohomology A 0 ≃+ (Rep.trivial k G k ⟶ A) := by
  let I := (Rep.invariantsFunctor k G).obj A
  let M := ModuleCat.of k k
  let e : (M ⟶ I) ≃ₗ[k] I :=
    ModuleCat.homLinearEquiv.trans (LinearMap.ringLmapEquivSelf k k I)
  let adj := Rep.invariantsAdjunction k G
  let : (Rep.trivialFunctor k G).Additive := adj.left_adjoint_additive
  exact (groupCohomology.H0Iso A).toLinearEquiv.toAddEquiv.trans
    (e.toAddEquiv.symm.trans (adj.homAddEquiv M A).symm)

private theorem degreeZeroHomEquiv_under_adjunction {k G : Type u} [CommRing k] [Group G]
    (A : Rep.{u} k G) (x : groupCohomology A 0) :
    ((Rep.invariantsAdjunction k G).homEquiv (ModuleCat.of k k) A) (degreeZeroHomEquiv A x) =
      ModuleCat.ofHom ((LinearMap.ringLmapEquivSelf k k _).symm ((groupCohomology.H0Iso A).hom x)) := by
  unfold degreeZeroHomEquiv
  change ((Rep.invariantsAdjunction k G).homEquiv (ModuleCat.of k k) A)
    (((Rep.invariantsAdjunction k G).homEquiv (ModuleCat.of k k) A).symm _) = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- The degree-zero identification commutes with maps of representations. -/
theorem degreeZeroHomEquiv_naturality {k G : Type u} [CommRing k] [Group G]
    {A B : Rep.{u} k G} (f : A ⟶ B) (x : groupCohomology A 0) :
    degreeZeroHomEquiv B (groupCohomology.map (MonoidHom.id G) f 0 x) =
      degreeZeroHomEquiv A x ≫ f := by
  apply ((Rep.invariantsAdjunction k G).homEquiv (ModuleCat.of k k) B).injective
  have h := ConcreteCategory.congr_hom (groupCohomology.map_id_comp_H0Iso_hom f) x
  change (groupCohomology.H0Iso B).hom (groupCohomology.map (MonoidHom.id G) f 0 x) =
    ((Rep.invariantsFunctor k G).map f) ((groupCohomology.H0Iso A).hom x) at h
  rw [Adjunction.homEquiv_naturality_right, degreeZeroHomEquiv_under_adjunction,
    degreeZeroHomEquiv_under_adjunction, h]
  apply ModuleCat.hom_ext
  exact LinearMap.ext fun a => (map_smul ((Rep.invariantsFunctor k G).map f).hom a _).symm

end PhilipponGroupCohomologyInjectives
end


section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace PhilipponGroupCohomologyQuotientInvariants

universe u v w

section Adjunction

variable (k : Type u) [CommRing k] {G : Type v} [Group G] (S : Subgroup G) [S.Normal]

/-- Inflation along a group quotient is left adjoint to taking invariants
under the normal subgroup. -/
noncomputable def inflationInvariantsAdjunction :
    Rep.resFunctor.{w} (k := k) (QuotientGroup.mk' S) ⊣ Rep.quotientToInvariantsFunctor k S where
  unit :=
    { app := fun A => Rep.ofHom
        ⟨LinearMap.id.codRestrict _ (fun x => by
          intro s
          change A.ρ (QuotientGroup.mk' S s.val) x = x
          have hs : QuotientGroup.mk' S s.val = 1 := (QuotientGroup.eq_one_iff s.val).mpr s.property
          rw [hs, map_one]
          rfl),
          fun t => QuotientGroup.induction_on t fun g => by ext x; rfl⟩
      naturality := by
        intro A B f
        ext x
        rfl }
  counit :=
    { app := fun A => Rep.ofHom (A.ρ.quotientToInvariants_lift S)
      naturality := by
        intro A B f
        ext x
        rfl }
  left_triangle_components A := by ext x; rfl
  right_triangle_components A := by ext x; rfl

instance : (Rep.quotientToInvariantsFunctor.{w} k S).Additive where
  map_add {_ _} _ _ := by ext x; rfl

end Adjunction

local instance {k G : Type u} [CommRing k] [Group G] : EnoughInjectives (Rep.{u} k G) :=
  EnoughInjectives.of_equivalence (Rep.equivalenceModuleMonoidAlgebra (k := k) (G := G)).functor

local instance {k G : Type u} [CommRing k] [Group G] : HasExt.{u} (Rep.{u} k G) :=
  hasExt_of_enoughInjectives.{u, u, u + 1} (Rep.{u} k G)

/-- Forgetting the quotient action on derived normal-subgroup invariants
gives the derived invariants of the restricted representation. -/
noncomputable def forgetDerivedQuotientInvariantsIso
    {k G : Type u} [CommRing k] [Group G] (S : Subgroup G) [S.Normal] [S.FiniteIndex]
    (A : Rep.{u} k G) (n : ℕ) :
    (forget₂ (Rep.{u} k (G ⧸ S)) (ModuleCat.{u} k)).obj
      (((Rep.quotientToInvariantsFunctor k S).rightDerived n).obj A) ≅
      ((Rep.invariantsFunctor k S).rightDerived n).obj (Rep.res S.subtype A) := by
  classical
  let T := Rep.resFunctor.{u} (k := k) S.subtype
  let R := Rep.quotientToInvariantsFunctor.{u} k S
  let U := forget₂ (Rep.{u} k (G ⧸ S)) (ModuleCat.{u} k)
  let V := Rep.invariantsFunctor.{u} k S
  let : T.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      (Rep.indResAdjunction k S.subtype)
  let I := injectiveResolution A
  have hT (q : ℕ) : IsZero ((T.rightDerived (q + 1)).obj A) := by
    refine IsZero.of_iso ?_ (I.isoRightDerivedObj T (q + 1))
    apply (HomologicalComplex.exactAt_iff_isZero_homology _ _).mp
    exact (show (I.cocomplex.sc (q + 1)).Exact from I.cocomplex_exactAt_succ q).map T
  let J := PhilipponDerivedAdjunction.mapInjectiveResolution T I hT
  let K := (R.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  let e : R ⋙ U ≅ T ⋙ V := Iso.refl _
  let eK := (Functor.mapHomologicalComplexCompIso e (ComplexShape.up ℕ)).app I.cocomplex
  exact U.mapIso (I.isoRightDerivedObj R n) ≪≫ ((K.sc n).mapHomologyIso U).symm ≪≫
    (HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (ComplexShape.up ℕ) n).mapIso eK ≪≫
    (J.isoRightDerivedObj V n).symm

/-- When a representation is acyclic for invariants under a normal subgroup,
Ext from an inflated representation is computed on the quotient group. -/
noncomputable def extEquivOfAcyclicSubgroup
    {k G : Type u} [CommRing k] [Group G] (S : Subgroup G) [S.Normal] [S.FiniteIndex]
    (A : Rep.{u} k G) (B : Rep.{u} k (G ⧸ S))
    (h : ∀ n : ℕ, IsZero (((Rep.invariantsFunctor k S).rightDerived (n + 1)).obj
      (Rep.res S.subtype A))) (q : ℕ) :
    Ext B (A.quotientToInvariants S) q ≃+ Ext (Rep.res (QuotientGroup.mk' S) B) A q := by
  let R := Rep.quotientToInvariantsFunctor.{u} k S
  let adj := inflationInvariantsAdjunction k S
  let : R.IsRightAdjoint := adj.isRightAdjoint
  let : R.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms adj
  have hR (n : ℕ) : IsZero ((R.rightDerived (n + 1)).obj A) := by
    have hz := IsZero.of_iso (h n) (forgetDerivedQuotientInvariantsIso S A (n + 1))
    exact (Rep.isZero_iff k (G ⧸ S) _).mpr (ModuleCat.isZero_iff_subsingleton.mp hz)
  exact PhilipponDerivedAdjunction.extEquivOfAcyclic adj hR B q

end PhilipponGroupCohomologyQuotientInvariants
end


section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite
open PhilipponGroupCohomologyInjectives

noncomputable section

namespace PhilipponGroupCohomologyDerived

universe u

variable {k G : Type u} [CommRing k] [Group G]

local instance : EnoughInjectives (Rep.{u} k G) :=
  EnoughInjectives.of_equivalence (Rep.equivalenceModuleMonoidAlgebra (k := k) (G := G)).functor

local instance : HasExt.{u} (Rep.{u} k G) :=
  hasExt_of_enoughInjectives.{u, u, u + 1} (Rep.{u} k G)

private abbrev trivial := Rep.trivial k G k

private def zeroEquiv (A : Rep.{u} k G) :
    groupCohomology A 0 ≃+ Ext (trivial (k := k) (G := G)) A 0 :=
  (degreeZeroHomEquiv A).trans Ext.addEquiv₀.symm

private def oneEquiv {S : ShortComplex (Rep.{u} k G)} (hS : S.ShortExact)
    [Injective S.X₂] :
    groupCohomology S.X₁ 1 ≃+ Ext (trivial (k := k) (G := G)) S.X₁ 1 := by
  let P := trivial (k := k) (G := G)
  let U := forget₂ (ModuleCat.{u} k) AddCommGrpCat.{u}
  let d := groupCohomology.δ hS 0 1 rfl
  let dH := d.hom.toAddMonoidHom
  let dE := hS.extClass.postcomp P (rfl : 0 + 1 = 1)
  let dE' := dE.comp (zeroEquiv S.X₃).toAddMonoidHom
  let gH := groupCohomology.map (MonoidHom.id G) S.g 0
  let gE := (Ext.mk₀ S.g).postcomp P (add_zero 0)
  have hH : Function.Exact gH dH :=
    (ShortComplex.ab_exact_iff_function_exact _).mp
      ((groupCohomology.mapShortComplex₃_exact hS (rfl : 0 + 1 = 1)).map U)
  have hE : Function.Exact gE dE :=
    (ShortComplex.ab_exact_iff_function_exact _).mp
      (Ext.covariant_sequence_exact₃' P hS 0 1 rfl)
  have hComm (x : groupCohomology S.X₂ 0) :
      zeroEquiv S.X₃ (gH x) = gE (zeroEquiv S.X₂ x) := by
    change Ext.mk₀ (degreeZeroHomEquiv S.X₃ (gH x)) =
      (Ext.mk₀ (degreeZeroHomEquiv S.X₂ x)).comp (Ext.mk₀ S.g) (add_zero 0)
    rw [degreeZeroHomEquiv_naturality, Ext.mk₀_comp_mk₀]
  have hker : dH.ker = dE'.ker := by
    ext x
    change dH x = 0 ↔ dE (zeroEquiv S.X₃ x) = 0
    rw [hH x, hE (zeroEquiv S.X₃ x)]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨zeroEquiv S.X₂ y, (hComm y).symm⟩
    · rintro ⟨e, he⟩
      obtain ⟨y, rfl⟩ := (zeroEquiv S.X₂).surjective e
      exact ⟨y, (zeroEquiv S.X₃).injective ((hComm y).trans he)⟩
  let : Epi d := groupCohomology.epi_δ_of_isZero hS 0
    (isZero_groupCohomology_succ_of_injective S.X₂ 0)
  have hdH : Function.Surjective dH := (ModuleCat.epi_iff_surjective d).mp inferInstance
  have hdE : Function.Surjective dE := fun x =>
    Ext.covariant_sequence_exact₁ P hS x (Ext.eq_zero_of_injective _) rfl
  exact (QuotientAddGroup.quotientKerEquivOfSurjective dH hdH).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq hker).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective dE'
        (hdE.comp (zeroEquiv S.X₃).surjective)))

private def extShift {S : ShortComplex (Rep.{u} k G)} (hS : S.ShortExact)
    [Injective S.X₂] (q : ℕ) :
    Ext (trivial (k := k) (G := G)) S.X₃ (q + 1) ≃+
      Ext (trivial (k := k) (G := G)) S.X₁ (q + 2) := by
  let P := trivial (k := k) (G := G)
  let d := hS.extClass.postcomp P (rfl : q + 1 + 1 = q + 2)
  refine AddEquiv.ofBijective d ⟨?_, fun x =>
    Ext.covariant_sequence_exact₁ P hS x (Ext.eq_zero_of_injective _) rfl⟩
  rw [← AddMonoidHom.ker_eq_bot_iff, AddSubgroup.eq_bot_iff_forall]
  intro x hx
  obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ P hS x (rfl : q + 1 + 1 = q + 2) hx
  rw [← hy, Ext.eq_zero_of_injective y, Ext.zero_comp]

/-- Group cohomology computes Ext from the trivial representation, with
Ext taken in the derived category. -/
def cohomologyExtEquiv (A : Rep.{u} k G) (q : ℕ) :
    groupCohomology A q ≃+ Ext (trivial (k := k) (G := G)) A q := by
  cases q with
  | zero => exact zeroEquiv A
  | succ q =>
    induction q generalizing A with
    | zero =>
      let i := Injective.ι A
      let S := ShortComplex.mk i (cokernel.π i) (cokernel.condition i)
      have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel i }
      exact oneEquiv hS
    | succ q ih =>
      let i := Injective.ι A
      let S := ShortComplex.mk i (cokernel.π i) (cokernel.condition i)
      have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel i }
      let δ := groupCohomology.δ hS (q + 1) (q + 2) rfl
      let : IsIso δ := groupCohomology.isIso_δ_of_isZero hS (q + 1)
        (isZero_groupCohomology_succ_of_injective S.X₂ q)
        (isZero_groupCohomology_succ_of_injective S.X₂ (q + 1))
      exact (asIso δ).toLinearEquiv.toAddEquiv.symm.trans
        ((ih S.X₃).trans (extShift hS q))

private def invariantsHomEquiv (A : Rep.{u} k G) :
    (trivial (k := k) (G := G) ⟶ A) ≃+ (Rep.invariantsFunctor k G).obj A := by
  let M := ModuleCat.of k k
  let I := (Rep.invariantsFunctor k G).obj A
  let adj := Rep.invariantsAdjunction k G
  let : (Rep.trivialFunctor k G).Additive := adj.left_adjoint_additive
  exact (adj.homAddEquiv M A).trans
    (ModuleCat.homLinearEquiv.trans (LinearMap.ringLmapEquivSelf k k I)).toAddEquiv

private def invariantsCoyonedaIso :
    preadditiveCoyoneda.obj (op (trivial (k := k) (G := G))) ≅
      Rep.invariantsFunctor k G ⋙ forget₂ (ModuleCat.{u} k) AddCommGrpCat.{u} := by
  refine NatIso.ofComponents (fun A => (invariantsHomEquiv A).toAddCommGrpIso) ?_
  intro A B f
  apply ConcreteCategory.hom_ext
  intro x
  change invariantsHomEquiv B (x ≫ f) =
    ((Rep.invariantsFunctor k G).map f) (invariantsHomEquiv A x)
  change (((Rep.invariantsAdjunction k G).homEquiv (ModuleCat.of k k) B) (x ≫ f)) 1 =
    ((Rep.invariantsFunctor k G).map f)
      (((Rep.invariantsAdjunction k G).homEquiv (ModuleCat.of k k) A) x 1)
  rw [Adjunction.homEquiv_naturality_right, ModuleCat.comp_apply]

/-- Group cohomology is the right derived functor of invariants, as an
additive group in each degree. -/
def cohomologyDerivedInvariantsEquiv (A : Rep.{u} k G) (q : ℕ) :
    groupCohomology A q ≃+ ((Rep.invariantsFunctor k G).rightDerived q).obj A := by
  let I := injectiveResolution A
  let V := Rep.invariantsFunctor k G
  let U := forget₂ (ModuleCat.{u} k) AddCommGrpCat.{u}
  let K := (V.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  let e := (Functor.mapHomologicalComplexCompIso invariantsCoyonedaIso.symm
    (ComplexShape.up ℕ)).symm.app I.cocomplex
  let eH := (HomologicalComplex.homologyFunctor AddCommGrpCat.{u} (ComplexShape.up ℕ) q).mapIso e
  let eD := U.mapIso (I.isoRightDerivedObj V q)
  exact (cohomologyExtEquiv A q).trans
    ((PhilipponDerivedHom.extEquivHomology (trivial (k := k) (G := G)) I q).trans
      (eH ≪≫ (K.sc q).mapHomologyIso U ≪≫ eD.symm).addCommGroupIsoToAddEquiv)

/-- An acyclic normal subgroup can be removed by passing to the invariants on
the quotient. -/
def cohomologyQuotientEquivOfAcyclic (S : Subgroup G) [S.Normal] [S.FiniteIndex]
    (A : Rep.{u} k G)
    (h : ∀ n : ℕ, Subsingleton (groupCohomology (Rep.res S.subtype A) (n + 1))) (q : ℕ) :
    groupCohomology A q ≃+ groupCohomology (A.quotientToInvariants S) q := by
  have hI (n : ℕ) : IsZero (((Rep.invariantsFunctor k S).rightDerived (n + 1)).obj
      (Rep.res S.subtype A)) := by
    apply ModuleCat.isZero_iff_subsingleton.mpr
    exact (cohomologyDerivedInvariantsEquiv (Rep.res S.subtype A) (n + 1)).symm.injective.subsingleton
  let B := Rep.trivial k (G ⧸ S) k
  let e := PhilipponGroupCohomologyQuotientInvariants.extEquivOfAcyclicSubgroup S A B hI q
  exact (cohomologyExtEquiv A q).trans
    (e.symm.trans (cohomologyExtEquiv (A.quotientToInvariants S) q).symm)

end PhilipponGroupCohomologyDerived
end

end


section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory IntermediateField
open PhilipponGaloisUnitsRepresentation

namespace PhilipponC1PGroupCohomology

universe u

/-- Norm surjectivity over all finite extensions of a C1 field gives
positive cohomology vanishing for the units in finite Galois p-extensions. -/
theorem subsingleton_groupCohomology_units
    (K : Type u) [Field K]
    (hC1 : ∀ (F : Type u) [Field F] [Algebra K F] [Module.Finite K F]
      (n : ℕ) (P : MvPolynomial (Fin n) F), P.totalDegree < n →
      MvPolynomial.constantCoeff P = 0 →
      ∃ x : Fin n → F, x ≠ 0 ∧ MvPolynomial.eval x P = 0)
    (p : ℕ) [Fact p.Prime] (L : Type u) [Field L] [Algebra K L] [Module.Finite K L]
    [IsGalois K L] (hP : IsPGroup p (L ≃ₐ[K] L)) (q : ℕ) :
    Subsingleton (groupCohomology (unitsRep K L) (q + 1)) := by
  classical
  have H : ∀ n : ℕ, ∀ (E : Type u) [Field E] [Algebra K E] [Module.Finite K E]
      [IsGalois K E], Nat.card (E ≃ₐ[K] E) = n → IsPGroup p (E ≃ₐ[K] E) →
      ∀ i : ℕ, Subsingleton (groupCohomology (unitsRep K E) (i + 1)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro E _ _ _ _ hcard hG i
      let Γ := E ≃ₐ[K] E
      rcases subsingleton_or_nontrivial Γ with hSub | hNon
      · let : Subsingleton Γ := hSub
        exact ModuleCat.isZero_iff_subsingleton.mp
          (isZero_groupCohomology_succ_of_subsingleton (unitsRep K E) i)
      let : Nontrivial Γ := hNon
      let : Nontrivial (Subgroup.center Γ) := hG.center_nontrivial
      obtain ⟨g, hg⟩ := exists_ne (1 : Subgroup.center Γ)
      let S := Subgroup.zpowers g.val
      have hg' : g.val ≠ 1 := fun h => hg (Subtype.ext h)
      have hcent : S ≤ Subgroup.center Γ := Subgroup.zpowers_le.mpr g.property
      let : S.Normal := ⟨fun s hs t => by
        rw [Subgroup.mem_center_iff.mp (hcent hs) t, mul_assoc, mul_inv_cancel, mul_one]
        exact hs⟩
      let F := fixedField S
      let e := IsGalois.normalAutEquivQuotient S
      have hcardS : 1 < Nat.card S :=
        S.one_lt_card_iff_ne_bot.mpr (fun h => hg' (Subgroup.zpowers_eq_bot.mp h))
      have hlt : Nat.card (F ≃ₐ[K] F) < n := calc
        Nat.card (F ≃ₐ[K] F) = Nat.card (Γ ⧸ S) := (Nat.card_congr e.toEquiv).symm
        _ < S.index * Nat.card S := lt_mul_of_one_lt_right Nat.card_pos hcardS
        _ = n := S.index_mul_card.trans hcard
      have hG' : IsPGroup p (F ≃ₐ[K] F) := (hG.to_quotient S).of_equiv e
      let : IsCyclic (E ≃ₐ[F] E) :=
        (IntermediateField.subgroupEquivAlgEquiv S).isCyclic.mp inferInstance
      have hS (j : ℕ) : Subsingleton (groupCohomology
          (Rep.res S.subtype (unitsRep K E)) (j + 1)) := by
        let : Subsingleton (groupCohomology (unitsRep F E) (j + 1)) :=
          PhilipponC1CyclicCohomology.subsingleton_groupCohomology_units F E (hC1 F) j
        exact (PhilipponGaloisUnitsFixedField.cohomologyRestrictIso S (j + 1)).toLinearEquiv.injective.subsingleton
      let : Subsingleton (groupCohomology (unitsRep K F) (i + 1)) :=
        ih _ hlt F rfl hG' i
      let eq := PhilipponGroupCohomologyDerived.cohomologyQuotientEquivOfAcyclic S
        (unitsRep K E) hS (i + 1)
      exact (eq.trans
        (PhilipponGaloisUnitsFixedField.cohomologyQuotientIso S (i + 1)).toLinearEquiv.toAddEquiv).injective.subsingleton
  exact H _ L rfl hP q

end PhilipponC1PGroupCohomology
end


section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits

noncomputable section

namespace PhilipponGroupCohomologyIndex

universe u

variable {k G : Type u} [CommRing k] [Group G]

open scoped Classical
attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

private abbrev liftToCoind (S : Subgroup G) (A : Rep.{u} k G) :
    A ⟶ Rep.coind S.subtype (Rep.res S.subtype A) :=
  Rep.resCoindHomEquiv.{u} S.subtype A (Rep.res S.subtype A) (𝟙 _)

private abbrev traceFromCoind (S : Subgroup G) [S.FiniteIndex] (A : Rep.{u} k G) :
    Rep.coind S.subtype (Rep.res S.subtype A) ⟶ A :=
  (Rep.indCoindIso (Rep.res S.subtype A)).inv ≫
    (Rep.indResHomEquiv S.subtype (Rep.res S.subtype A) A).symm (𝟙 _)

private theorem trace_comp_lift (S : Subgroup G) [S.FiniteIndex] (A : Rep.{u} k G) :
    liftToCoind S A ≫ traceFromCoind S A = S.index • 𝟙 A := by
  classical
  let B := Rep.res S.subtype A
  let c := (Rep.indResHomEquiv S.subtype B A).symm (𝟙 B)
  apply Rep.hom_ext
  ext x
  let f := (liftToCoind S A).hom x
  change c.hom (Rep.coindToInd B f) = S.index • x
  rw [Rep.coindToInd_apply, map_sum]
  calc
    _ = ∑ _ : Quotient (QuotientGroup.rightRel S), x := by
      apply Finset.sum_congr rfl
      intro q _
      refine Quotient.inductionOn q fun g => ?_
      change c.hom (Representation.IndV.mk S.subtype B.ρ g (f.val g)) = x
      have hv : f.val g = A.ρ g x := rfl
      rw [hv]
      have hAtOne (a : B) : c.hom (Representation.IndV.mk S.subtype B.ρ 1 a) = a :=
        ConcreteCategory.congr_hom
          ((Rep.indResHomEquiv S.subtype B A).apply_symm_apply (𝟙 B)) a
      have hAtG : (Rep.ind S.subtype B).ρ g⁻¹
          (Representation.IndV.mk S.subtype B.ρ 1 (A.ρ g x)) =
          Representation.IndV.mk S.subtype B.ρ g (A.ρ g x) := by
        change Representation.ind S.subtype B.ρ g⁻¹ _ = _
        rw [Representation.ind_mk, inv_inv, one_mul]
      rw [← hAtG, Rep.hom_comm_apply, hAtOne]
      change (A.ρ g⁻¹ * A.ρ g) x = x
      rw [← map_mul, inv_mul_cancel, map_one]
      rfl
    _ = S.index • x := by
      rw [Finset.sum_const, Finset.card_univ, QuotientGroup.card_quotient_rightRel,
        Fintype.card_eq_nat_card]
      rfl

/-- If cohomology on a finite-index subgroup vanishes, its index annihilates
the cohomology of the group in that degree. -/
theorem index_nsmul_eq_zero (S : Subgroup G) [S.FiniteIndex] (A : Rep.{u} k G) (q : ℕ)
    (h : Subsingleton (groupCohomology (Rep.res S.subtype A) q))
    (x : groupCohomology A q) : S.index • x = 0 := by
  let F := groupCohomology.functor k G q
  let : F.Additive := inferInstanceAs
    ((groupCohomology.cochainsFunctor k G ⋙
      HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (ComplexShape.up ℕ) q).Additive)
  have hz : IsZero (F.obj (Rep.coind S.subtype (Rep.res S.subtype A))) :=
    IsZero.of_iso (ModuleCat.isZero_iff_subsingleton.mpr h)
      (groupCohomology.coindIso (Rep.res S.subtype A) q)
  have he : F.map (S.index • 𝟙 A) = 0 := by
    rw [← trace_comp_lift, F.map_comp, hz.eq_of_tgt (F.map (liftToCoind S A)) 0, zero_comp]
  rw [F.map_nsmul, F.map_id] at he
  have hx := ConcreteCategory.congr_hom he x
  simpa using hx

/-- Vanishing on all Sylow subgroups forces vanishing on the finite group. -/
theorem subsingleton_cohomology_of_sylow [Finite G] (A : Rep.{u} k G) (q : ℕ)
    (h : ∀ (p : ℕ) [Fact p.Prime] (S : Sylow p G),
      Subsingleton (groupCohomology (Rep.res (S : Subgroup G).subtype A) q)) :
    Subsingleton (groupCohomology A q) := by
  classical
  refine subsingleton_of_forall_eq 0 fun x => ?_
  by_contra hx
  obtain ⟨p, hp, hpdiv⟩ := Nat.exists_prime_and_dvd
    (fun he => hx (AddMonoid.addOrderOf_eq_one_iff.mp he))
  let : Fact p.Prime := ⟨hp⟩
  let S : Sylow p G := Sylow.nonempty.some
  have hzero := index_nsmul_eq_zero (S : Subgroup G) A q (h p S) x
  exact S.not_dvd_index (hpdiv.trans (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hzero))

end PhilipponGroupCohomologyIndex
end

end


section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open IntermediateField
open PhilipponGaloisUnitsRepresentation

namespace PhilipponC1FiniteGaloisCohomology

universe u

/-- Units have vanishing positive cohomology in every finite Galois extension
when the polynomial zero property holds over every finite extension of the base. -/
theorem subsingleton_groupCohomology_units
    (K : Type u) [Field K]
    (hC1 : ∀ (F : Type u) [Field F] [Algebra K F] [Module.Finite K F]
      (n : ℕ) (P : MvPolynomial (Fin n) F), P.totalDegree < n →
      MvPolynomial.constantCoeff P = 0 →
      ∃ x : Fin n → F, x ≠ 0 ∧ MvPolynomial.eval x P = 0)
    (L : Type u) [Field L] [Algebra K L] [Module.Finite K L] [IsGalois K L] (q : ℕ) :
    Subsingleton (groupCohomology (unitsRep K L) (q + 1)) := by
  apply PhilipponGroupCohomologyIndex.subsingleton_cohomology_of_sylow
  intro p _ S
  let N : Subgroup (L ≃ₐ[K] L) := S
  let F := fixedField N
  have hC1F (E : Type u) [Field E] [Algebra F E] [Module.Finite F E]
      (n : ℕ) (P : MvPolynomial (Fin n) E) (hdeg : P.totalDegree < n)
      (hc : MvPolynomial.constantCoeff P = 0) :
      ∃ x : Fin n → E, x ≠ 0 ∧ MvPolynomial.eval x P = 0 := by
    let : Algebra K E := ((algebraMap F E).comp (algebraMap K F)).toAlgebra
    let : IsScalarTower K F E := IsScalarTower.of_algebraMap_eq' rfl
    let : Module.Finite K E := Module.Finite.trans F E
    exact hC1 E n P hdeg hc
  have hP : IsPGroup p (L ≃ₐ[F] L) :=
    S.isPGroup'.of_equiv (subgroupEquivAlgEquiv N)
  let : Subsingleton (groupCohomology (unitsRep F L) (q + 1)) :=
    PhilipponC1PGroupCohomology.subsingleton_groupCohomology_units F hC1F p L hP q
  exact (PhilipponGaloisUnitsFixedField.cohomologyRestrictIso N
    (q + 1)).toLinearEquiv.injective.subsingleton

end PhilipponC1FiniteGaloisCohomology
end


section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open PhilipponAmitsur PhilipponGaloisTensorPower
open PhilipponGaloisUnitsRepresentation
open CategoryTheory

noncomputable section

namespace PhilipponGaloisUnitsCochains

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- The alternating differential on units of the tensor powers of a field
extension. -/
def differential (n : ℕ) :
    Additive (Terms K L (n + 1))ˣ →+ Additive (Terms K L (n + 2))ˣ :=
  ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) •
    (Units.map (insertOneAlg (A := K) (B := L) i).toMonoidHom).toAdditive

variable [Module.Finite K L] [IsGalois K L]

/-- Étale units on a Galois tensor power give a unit-valued function of the
successive automorphisms. -/
def cochainsEquiv (n : ℕ) : Additive (Terms K L (n + 1))ˣ ≃+ (Indices K L n → Additive Lˣ) :=
  (((Units.mapEquiv (split (K := K) (L := L) n).toMulEquiv).trans
      MulEquiv.piUnits).toAdditive).trans
    { toFun := fun f a => f (vertices n a)
      invFun := fun f a => f ((vertices n).symm a)
      left_inv := fun f => funext fun a => congrArg f ((vertices n).apply_symm_apply a)
      right_inv := fun f => funext fun a => congrArg f ((vertices n).symm_apply_apply a)
      map_add' := fun _ _ => rfl }

theorem cochainsEquiv_apply (n : ℕ) (f : Additive (Terms K L (n + 1))ˣ) (a : Indices K L n) :
    cochainsEquiv n f a =
      Additive.ofMul (Units.map (component (vertices n a)).toMonoidHom f.toMul) := by
  apply Units.ext
  rfl

/-- Inhomogeneous group coboundary on unit-valued functions, written with
integer coefficients. -/
def coboundary (n : ℕ) (f : Indices K L n → Additive Lˣ) (a : Indices K L (n + 1)) : Additive Lˣ :=
  Additive.ofMul (Units.map (a 0).toMonoidHom (f (Fin.tail a)).toMul) +
    ∑ i : Fin (n + 1), ((-1 : ℤ) ^ ((i : ℕ) + 1)) • f (Fin.contractNth i (· * ·) a)

/-- The tensor-power equivalence identifies the units differential with
the inhomogeneous group coboundary. -/
theorem cochainsEquiv_differential (n : ℕ) (f : Additive (Terms K L (n + 1))ˣ) :
    cochainsEquiv (n + 1) (differential n f) = coboundary n (cochainsEquiv n f) := by
  funext a
  let t (i : Fin (n + 2)) : Additive (Terms K L (n + 2))ˣ :=
    Additive.ofMul (Units.map (insertOneAlg i).toMonoidHom f.toMul)
  have hD : differential n f = ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) • t i := by
    unfold differential
    rw [AddMonoidHom.finsetSum_apply]
    rfl
  rw [hD, map_sum, Finset.sum_apply, Fin.sum_univ_succ]
  simp only [coboundary, map_zsmul, Pi.smul_apply, Fin.val_zero, Fin.val_succ, pow_zero, one_zsmul]
  congr 1
  · rw [cochainsEquiv_apply, cochainsEquiv_apply]
    apply Units.ext
    exact component_insertOne_zero a (f.toMul : Terms K L (n + 1))
  · apply Finset.sum_congr rfl
    intro i _
    congr 1
    rw [cochainsEquiv_apply, cochainsEquiv_apply]
    apply Units.ext
    exact component_insertOne_succ i a (f.toMul : Terms K L (n + 1))

end PhilipponGaloisUnitsCochains


namespace PhilipponGaloisUnitsCochains

universe u

variable {K L : Type u} [Field K] [Field L] [Algebra K L]

private theorem coboundary_exact (n : ℕ)
    (h : Subsingleton (groupCohomology (unitsRep K L) (n + 1))) :
    Function.Exact (coboundary (K := K) (L := L) n) (coboundary (n + 1)) := by
  let A := unitsRep K L
  let C := groupCohomology.inhomogeneousCochains A
  have hC : C.ExactAt (n + 1) :=
    (HomologicalComplex.exactAt_iff_isZero_homology C (n + 1)).mpr
      (ModuleCat.isZero_iff_subsingleton.mpr h)
  have hSC := (C.exactAt_iff' n (n + 1) (n + 2) (by simp) (by simp)).mp hC
  have hx := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hSC
  change Function.Exact (C.d n (n + 1)) (C.d (n + 1) (n + 2)) at hx
  rw [groupCohomology.inhomogeneousCochains.d_def, groupCohomology.inhomogeneousCochains.d_def] at hx
  exact hx

variable [Module.Finite K L] [IsGalois K L]

/-- The units differential on a finite Galois Čech cover is exact in positive
degrees when every finite extension of the base has the polynomial zero property. -/
theorem differential_exact (n : ℕ)
    (hC1 : ∀ (F : Type u) [Field F] [Algebra K F] [Module.Finite K F]
      (m : ℕ) (P : MvPolynomial (Fin m) F), P.totalDegree < m →
      MvPolynomial.constantCoeff P = 0 →
      ∃ x : Fin m → F, x ≠ 0 ∧ MvPolynomial.eval x P = 0) :
    Function.Exact (differential (K := K) (L := L) n) (differential (n + 1)) := by
  have h := coboundary_exact n
    (PhilipponC1FiniteGaloisCohomology.subsingleton_groupCohomology_units K hC1 L n)
  intro y
  constructor
  · intro hy
    have hy' : coboundary (n + 1) (cochainsEquiv (n + 1) y) = 0 := by
      rw [← cochainsEquiv_differential, hy, map_zero]
    obtain ⟨x, hx⟩ := (h _).mp hy'
    refine ⟨(cochainsEquiv n).symm x, (cochainsEquiv (n + 1)).injective ?_⟩
    rw [cochainsEquiv_differential, AddEquiv.apply_symm_apply, hx]
  · rintro ⟨x, rfl⟩
    apply (cochainsEquiv (n + 2)).injective
    rw [cochainsEquiv_differential, cochainsEquiv_differential, map_zero]
    exact (h _).mpr ⟨_, rfl⟩

end PhilipponGaloisUnitsCochains
end

end


section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 350000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open PhilipponAmitsur PhilipponKummerSequence
open scoped Simplicial

namespace PhilipponEtaleGaloisUnitsCech

noncomputable section

universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L] [Module.Finite K L] [IsGalois K L]
  {X : Scheme.{u}} (g : Spec (.of K) ⟶ X) [Etale g]

private def tensorSectionsEquiv (j : ℕ) :
    Additive (Terms K L (j + 1))ˣ ≃+ (units X).obj.obj (op (siteTensor (B := L) g (j + 1))) :=
  (Units.mapEquiv (Scheme.ΓSpecIso (.of (Terms K L (j + 1)))).symm.commRingCatIsoToRingEquiv.toMulEquiv).toAdditive

private def sectionsEquiv (j : ℕ) :
    Additive (Terms K L (j + 1))ˣ ≃+
      (units X).obj.obj (op ((Arrow.mk (PhilipponEtaleGaloisCover.siteArrow g L)).cechNerve.obj (op ⦋j⦌))) :=
  (tensorSectionsEquiv (L := L) g j).trans
    (((units X).obj.mapIso (siteNerveTensorIso (B := L) g j).op).addCommGroupIsoToAddEquiv)

private theorem tensorSectionsEquiv_map (j : ℕ) (i : Fin (j + 2)) (x : Additive (Terms K L (j + 1))ˣ) :
    (units X).obj.map (siteTensorDelete (B := L) g i).op (tensorSectionsEquiv g j x) =
      tensorSectionsEquiv g (j + 1)
        (Additive.ofMul (Units.map (insertOneAlg i).toMonoidHom x.toMul)) := by
  apply Units.ext
  exact (ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (insertOneAlg (A := K) (B := L) i).toRingHom))
    (x.toMul : Terms K L (j + 1))).symm

private theorem sectionsEquiv_face (j : ℕ) (i : Fin (j + 2)) (x : Additive (Terms K L (j + 1))ˣ) :
    (units X).obj.map ((Arrow.mk (PhilipponEtaleGaloisCover.siteArrow g L)).cechNerve.δ i).op
        (sectionsEquiv g j x) =
      sectionsEquiv g (j + 1) (Additive.ofMul (Units.map (insertOneAlg i).toMonoidHom x.toMul)) := by
  let P := (units X).obj
  have h := congrArg (fun k => P.map k.op) (siteNerveTensorIso_face (B := L) g j i)
  rw [op_comp, op_comp, P.map_comp, P.map_comp] at h
  have hc := ConcreteCategory.congr_hom h (tensorSectionsEquiv g j x)
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, tensorSectionsEquiv_map] at hc
  exact hc.symm

private theorem sectionsEquiv_differential (j : ℕ) :
    (PhilipponCech.sectionCechD (PhilipponEtaleGaloisCover.siteArrow g L) X.smallEtaleTopology (units X) j).comp
        (sectionsEquiv g j).toAddMonoidHom =
      (sectionsEquiv g (j + 1)).toAddMonoidHom.comp (PhilipponGaloisUnitsCochains.differential j) := by
  ext x
  change PhilipponCech.sectionCechD (PhilipponEtaleGaloisCover.siteArrow g L) X.smallEtaleTopology
      (units X) j (sectionsEquiv g j x) =
    sectionsEquiv g (j + 1) (PhilipponGaloisUnitsCochains.differential j x)
  simp only [PhilipponCech.sectionCechD, PhilipponGaloisUnitsCochains.differential,
    AddMonoidHom.finsetSum_apply, AddMonoidHom.zsmul_apply, map_sum, map_zsmul]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  exact sectionsEquiv_face g j i x

/-- Exactness of the units cochains on the Galois tensor powers carries over
to the actual Čech nerve on the small étale site. -/
theorem sectionCechD_exact (j : ℕ)
    (he : Function.Exact (PhilipponGaloisUnitsCochains.differential (K := K) (L := L) j)
      (PhilipponGaloisUnitsCochains.differential (j + 1))) :
    Function.Exact
      (PhilipponCech.sectionCechD (PhilipponEtaleGaloisCover.siteArrow g L) X.smallEtaleTopology (units X) j)
      (PhilipponCech.sectionCechD (PhilipponEtaleGaloisCover.siteArrow g L) X.smallEtaleTopology (units X) (j + 1)) := by
  let D := PhilipponGaloisUnitsCochains.differential (K := K) (L := L)
  let E := PhilipponCech.sectionCechD (PhilipponEtaleGaloisCover.siteArrow g L)
    X.smallEtaleTopology (units X)
  let e := sectionsEquiv (L := L) g
  exact (AddMonoidHom.exact_iff_of_surjective_of_bijective_of_injective
    (D j) (D (j + 1)) (E j) (E (j + 1))
    (e j).toAddMonoidHom (e (j + 1)).toAddMonoidHom (e (j + 2)).toAddMonoidHom
    (sectionsEquiv_differential (L := L) g j) (sectionsEquiv_differential (L := L) g (j + 1))
    (e j).surjective (e (j + 1)).bijective (e (j + 2)).injective).mp he

end

end PhilipponEtaleGaloisUnitsCech
end


section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open PhilipponEtaleGaloisCover PhilipponKummerSequence

namespace PhilipponEtaleFieldGaloisAcyclicity

universe u

/-- Positive-degree exactness of Galois units cochains over every finite
extension of the field. -/
def FiniteGaloisUnitsExact (K : Type u) [Field K] : Prop :=
  ∀ (F : Type u) [Field F] [Algebra K F] [Module.Finite K F]
    (L : Type u) [Field L] [Algebra F L] [Module.Finite F L] [IsGalois F L] (j : ℕ),
    Function.Exact (PhilipponGaloisUnitsCochains.differential (K := F) (L := L) j)
      (PhilipponGaloisUnitsCochains.differential (j + 1))

/-- Exact Galois units cochains imply vanishing of positive étale units
cohomology. The proof kills a class on a finite Galois cover and uses
induction on its degree on the terms of the Čech nerve. -/
theorem subsingleton_of_finiteGaloisUnitsExact (K : Type u) [Field K]
    (hExact : FiniteGaloisUnitsExact K) (q : ℕ) :
    Subsingleton ((units (Spec (.of K))).H (q + 1)) := by
  let X := Spec (.of K)
  let G := units X
  have hObject (n : ℕ) : ∀ (F : Type u) [Field F] [Algebra K F] [Module.Finite K F]
      (g : Spec (.of F) ⟶ X) [Etale g], Subsingleton (G.H' (n + 1) (Scheme.Etale.mk g)) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro F _ _ _ g _
      refine subsingleton_of_forall_eq 0 fun z => ?_
      obtain ⟨L, _, _, _, _, hz⟩ := exists_galois_cover_killing_class g G n z
      let : Algebra K L := ((algebraMap F L).comp (algebraMap K F)).toAlgebra
      let : IsScalarTower K F L := IsScalarTower.of_algebraMap_eq' rfl
      let : Module.Finite K L := Module.Finite.trans F L
      apply PhilipponCech.class_eq_zero_of_cech_exact (siteArrow g L) X.smallEtaleTopology
        (siteArrow_cover g L) G n ?_ (fun j => PhilipponEtaleGaloisUnitsCech.sectionCechD_exact g j
          (hExact F L j)) z hz
      intro j m hm hmn
      cases m with
      | zero => exact (Nat.not_lt_zero _ hm).elim
      | succ m =>
        exact PhilipponEtaleGaloisNerveCohomology.subsingleton_nerve g G j (m + 1)
          (ih m (Nat.lt_of_succ_le hmn) L (fieldMap L ≫ g))
  let T := Scheme.Etale.mk (𝟙 X)
  let hT : IsTerminal T := IsTerminal.isTerminalOfObj (Scheme.Etale.forget X) _ Over.mkIdTerminal
  let e := PhilipponSheafCohomology.terminalComparison X.smallEtaleTopology hT G (q + 1)
  let : Subsingleton (G.H' (q + 1) T) := hObject q K (𝟙 X)
  exact e.injective.subsingleton

/-- Positive étale cohomology of units vanishes if every finite extension
of the field has the polynomial zero property. -/
theorem subsingleton_of_finiteExtension_polynomialZero (K : Type u) [Field K]
    (hC1 : ∀ (F : Type u) [Field F] [Algebra K F] [Module.Finite K F]
      (n : ℕ) (P : MvPolynomial (Fin n) F), P.totalDegree < n →
      MvPolynomial.constantCoeff P = 0 →
      ∃ x : Fin n → F, x ≠ 0 ∧ MvPolynomial.eval x P = 0)
    (q : ℕ) : Subsingleton ((units (Spec (.of K))).H (q + 1)) := by
  apply subsingleton_of_finiteGaloisUnitsExact K _ q
  intro F _ _ _ L _ _ _ _ j
  apply PhilipponGaloisUnitsCochains.differential_exact j
  intro E _ _ _ n P hdeg hconst
  let : Algebra K E := ((algebraMap F E).comp (algebraMap K F)).toAlgebra
  let : IsScalarTower K F E := IsScalarTower.of_algebraMap_eq' rfl
  let : Module.Finite K E := Module.Finite.trans F E
  exact hC1 E n P hdeg hconst

end PhilipponEtaleFieldGaloisAcyclicity
end


end



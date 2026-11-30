-- Prove2me | Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
-- name    : Spinor_OrthogonalAction
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T06:00:19.799777+00:00
-- url     : https://prove2.me/theorems/eedc58c3-1aa1-5e40-a83b-ca4b36e62b6b
-- title:
--   Orthogonal Action
-- statement:
--   Definitions and structural lemmas for Orthogonal Action, from Arthur742Ramos (see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned SpinorLean: Real and Complex Spinor Representations and Split-Levi Spin Isometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean

import Definitions.hex_3d.hex_cc.Def_Spinor_SpinRep
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.Finset.NoncommProd
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Transvection.Basic
import Theorems.hex_3e.hex_30.Thm_QuadraticForm_IsMaximalTotallyIsotropic_map
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
import Theorems.hex_d4.hex_d5.Thm_Spinor_spinRepresentation_apply
import Theorems.hex_20.hex_1e.Thm_Spinor_spinRepresentation_eq_one_iff
attribute [local simp] QuadraticForm.isTotallyIsotropic_bot
attribute [local simp] Spinor.spinRepresentation_apply
attribute [local simp] Spinor.spinRepresentation_eq_one_iff


set_option autoImplicit false
namespace QuadraticMap
namespace IsometryEquiv
variable {R M N : Type*}
variable [CommSemiring R]
variable [AddCommMonoid M] [AddCommMonoid N]
variable [Module R M] [Module R N]
@[ext]
theorem ext {Q₁ : QuadraticMap R M N} {Q₂ : QuadraticMap R M N} {f g : Q₁.IsometryEquiv Q₂}
    (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext _ _ h
instance instGroup (Q : QuadraticMap R M N) : Group (Q.IsometryEquiv Q) where
  mul f g := g.trans f
  one := refl Q
  inv f := f.symm
  mul_assoc _ _ _ := by apply DFunLike.ext; intro x; rfl
  mul_one _ := by apply DFunLike.ext; intro x; rfl
  one_mul _ := by apply DFunLike.ext; intro x; rfl
  inv_mul_cancel f := by apply DFunLike.ext; intro x; exact f.symm_apply_apply x
@[simp]
lemma coe_one (Q : QuadraticMap R M N) : ⇑(1 : Q.IsometryEquiv Q) = id := rfl
@[simp]
lemma coe_inv {Q : QuadraticMap R M N} (f : Q.IsometryEquiv Q) : ⇑f⁻¹ = ⇑f.symm := rfl
@[simp]
lemma one_apply (Q : QuadraticMap R M N) (x : M) : (1 : Q.IsometryEquiv Q) x = x := rfl
@[simp]
lemma mul_apply {Q : QuadraticMap R M N} (f g : Q.IsometryEquiv Q) (x : M) :
    (f * g) x = f (g x) := rfl
@[simp]
lemma toLinearEquiv_one (Q : QuadraticMap R M N) :
    ((1 : Q.IsometryEquiv Q) : M ≃ₗ[R] M) = LinearEquiv.refl R M := rfl
@[simp]
lemma toLinearEquiv_mul {Q : QuadraticMap R M N} (f g : Q.IsometryEquiv Q) :
    ((f * g : Q.IsometryEquiv Q) : M ≃ₗ[R] M) = (f : M ≃ₗ[R] M) * (g : M ≃ₗ[R] M) := rfl
@[simp]
lemma toLinearEquiv_inv {Q : QuadraticMap R M N} (f : Q.IsometryEquiv Q) :
    ((f⁻¹ : Q.IsometryEquiv Q) : M ≃ₗ[R] M) = (f : M ≃ₗ[R] M)⁻¹ := rfl
end IsometryEquiv
end QuadraticMap
namespace QuadraticForm
variable {R M : Type*}
variable [CommRing R]
variable [AddCommGroup M] [Module R M]
variable [Module.Free R M] [Module.Finite R M]
def specialOrthogonalGroup (Q : QuadraticForm R M) : Subgroup (Q.IsometryEquiv Q) where
  carrier := {f | LinearEquiv.det (f : M ≃ₗ[R] M) = 1}
  one_mem' := by
    simp [QuadraticMap.IsometryEquiv.toLinearEquiv_one]
  mul_mem' {f} {g} hf hg := by
    have hf' : LinearEquiv.det (f : M ≃ₗ[R] M) = 1 := hf
    have hg' : LinearEquiv.det (g : M ≃ₗ[R] M) = 1 := hg
    have hmul :
        LinearEquiv.det ((f : M ≃ₗ[R] M) * (g : M ≃ₗ[R] M)) =
          LinearEquiv.det (f : M ≃ₗ[R] M) * LinearEquiv.det (g : M ≃ₗ[R] M) :=
      map_mul (LinearEquiv.det : (M ≃ₗ[R] M) →* Rˣ) (f : M ≃ₗ[R] M) (g : M ≃ₗ[R] M)
    calc
      LinearEquiv.det ((f * g : Q.IsometryEquiv Q) : M ≃ₗ[R] M) =
          LinearEquiv.det (f : M ≃ₗ[R] M) * LinearEquiv.det (g : M ≃ₗ[R] M) := by
            rw [QuadraticMap.IsometryEquiv.toLinearEquiv_mul]
            exact hmul
      _ = 1 := by
            rw [hf', hg']
            simp
  inv_mem' {f} hf := by
    have hf' : LinearEquiv.det (f : M ≃ₗ[R] M) = 1 := hf
    calc
      LinearEquiv.det ((f⁻¹ : Q.IsometryEquiv Q) : M ≃ₗ[R] M) =
          (LinearEquiv.det (f : M ≃ₗ[R] M))⁻¹ := by
            rw [QuadraticMap.IsometryEquiv.toLinearEquiv_inv]
            exact map_inv (LinearEquiv.det : (M ≃ₗ[R] M) →* Rˣ) (f : M ≃ₗ[R] M)
      _ = 1 := by
            rw [hf']
            simp
omit [Module.Free R M] [Module.Finite R M] in
@[simp]
theorem mem_specialOrthogonalGroup_iff (Q : QuadraticForm R M) (f : Q.IsometryEquiv Q) :
    f ∈ Q.specialOrthogonalGroup ↔ LinearEquiv.det (f : M ≃ₗ[R] M) = 1 :=
  Iff.rfl
omit [Module.Free R M] [Module.Finite R M] in
@[simp]
theorem det_eq_one (Q : QuadraticForm R M) (f : Q.specialOrthogonalGroup) :
    LinearEquiv.det ((f : Q.IsometryEquiv Q) : M ≃ₗ[R] M) = 1 :=
  f.2
end QuadraticForm
namespace Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M) [Invertible (2 : R)]
theorem cliffordIota_injective : Function.Injective (CliffordAlgebra.ι Q) := by
  intro m₁ m₂ h
  have h' : ExteriorAlgebra.ι R m₁ = ExteriorAlgebra.ι R m₂ := by
    simpa [CliffordAlgebra.equivExterior] using congrArg (CliffordAlgebra.equivExterior Q) h
  exact (ExteriorAlgebra.ι_inj R _ _).mp h'
theorem cliffordAlgebraMap_injective : Function.Injective (algebraMap R (CliffordAlgebra Q)) := by
  intro r s h
  have h' : algebraMap R (ExteriorAlgebra R M) r = algebraMap R (ExteriorAlgebra R M) s := by
    simpa [CliffordAlgebra.equivExterior] using congrArg (CliffordAlgebra.equivExterior Q) h
  exact (ExteriorAlgebra.algebraMap_leftInverse (R := R) M).injective h'
noncomputable def cliffordIotaRangeEquiv :
    M ≃ₗ[R] LinearMap.range (CliffordAlgebra.ι Q) :=
  LinearEquiv.ofInjective (CliffordAlgebra.ι Q) (cliffordIota_injective (Q := Q))
@[simp]
theorem cliffordIotaRangeEquiv_apply (m : M) :
    ((cliffordIotaRangeEquiv (Q := Q)) m : CliffordAlgebra Q) = CliffordAlgebra.ι Q m := rfl
@[simp]
theorem cliffordIotaRangeEquiv_symm_apply (x : LinearMap.range (CliffordAlgebra.ι Q)) :
    CliffordAlgebra.ι Q ((cliffordIotaRangeEquiv (Q := Q)).symm x) = x := by
  exact congrArg Subtype.val ((cliffordIotaRangeEquiv (Q := Q)).apply_symm_apply x)
noncomputable def spinGroupToPinGroup : spinGroup Q →* pinGroup Q where
  toFun x := ⟨x, spinGroup.mem_pin x.prop⟩
  map_one' := rfl
  map_mul' _ _ := rfl
omit [Invertible (2 : R)] in
@[simp]
theorem coe_spinGroupToPinGroup (x : spinGroup Q) :
    ((spinGroupToPinGroup (Q := Q) x : pinGroup Q) : CliffordAlgebra Q) = x := rfl
noncomputable def lipschitzConjAlgEquiv (x : lipschitzGroup Q) :
    CliffordAlgebra Q ≃ₐ[R] CliffordAlgebra Q :=
  MulSemiringAction.toAlgEquiv R (CliffordAlgebra Q)
    (ConjAct.toConjAct (x : (CliffordAlgebra Q)ˣ))
omit [Invertible (2 : R)] in
@[simp]
theorem lipschitzConjAlgEquiv_apply (x : lipschitzGroup Q) (a : CliffordAlgebra Q) :
    lipschitzConjAlgEquiv (Q := Q) x a =
      ConjAct.toConjAct (x : (CliffordAlgebra Q)ˣ) • a := rfl
noncomputable def lipschitzRangeAction (x : lipschitzGroup Q) :
    LinearMap.range (CliffordAlgebra.ι Q) →ₗ[R] LinearMap.range (CliffordAlgebra.ι Q) where
  toFun y := by
    let z := lipschitzConjAlgEquiv (Q := Q) x y
    refine ⟨z, ?_⟩
    let m : M := Classical.choose y.property
    have hm : CliffordAlgebra.ι Q m = (y : CliffordAlgebra Q) := Classical.choose_spec y.property
    exact by
      simpa [z, hm] using lipschitzGroup.conjAct_smul_ι_mem_range_ι
        (Q := Q) (x := (x : (CliffordAlgebra Q)ˣ)) x.property m
  map_add' y z := by
    apply Subtype.ext
    simp [lipschitzConjAlgEquiv]
  map_smul' a y := by
    apply Subtype.ext
    simp [lipschitzConjAlgEquiv]
@[simp]
theorem lipschitzRangeAction_apply (x : lipschitzGroup Q)
    (y : LinearMap.range (CliffordAlgebra.ι Q)) :
    ((lipschitzRangeAction (Q := Q) x y : LinearMap.range (CliffordAlgebra.ι Q)) :
        CliffordAlgebra Q) =
      lipschitzConjAlgEquiv (Q := Q) x y := rfl
noncomputable def lipschitzVectorAction (x : lipschitzGroup Q) : M →ₗ[R] M :=
  (cliffordIotaRangeEquiv (Q := Q)).symm.toLinearMap.comp
    ((lipschitzRangeAction (Q := Q) x).comp (cliffordIotaRangeEquiv (Q := Q)).toLinearMap)
@[simp]
theorem lipschitzVectorAction_ι (x : lipschitzGroup Q) (m : M) :
    CliffordAlgebra.ι Q (lipschitzVectorAction (Q := Q) x m) =
      ConjAct.toConjAct (x : (CliffordAlgebra Q)ˣ) • CliffordAlgebra.ι Q m := by
  simp [lipschitzVectorAction, lipschitzConjAlgEquiv]
noncomputable def lipschitzLinearEquiv (x : lipschitzGroup Q) : M ≃ₗ[R] M :=
  { lipschitzVectorAction (Q := Q) x with
    invFun := lipschitzVectorAction (Q := Q) x⁻¹
    left_inv := by
      intro m
      apply cliffordIota_injective (Q := Q)
      simp [lipschitzVectorAction_ι]
    right_inv := by
      intro m
      apply cliffordIota_injective (Q := Q)
      simp [lipschitzVectorAction_ι] }
@[simp]
theorem lipschitzLinearEquiv_apply (x : lipschitzGroup Q) (m : M) :
    lipschitzLinearEquiv (Q := Q) x m = lipschitzVectorAction (Q := Q) x m := rfl
@[simp]
theorem lipschitzLinearEquiv_ι (x : lipschitzGroup Q) (m : M) :
    CliffordAlgebra.ι Q (lipschitzLinearEquiv (Q := Q) x m) =
      ConjAct.toConjAct (x : (CliffordAlgebra Q)ˣ) • CliffordAlgebra.ι Q m :=
  lipschitzVectorAction_ι (Q := Q) x m
noncomputable def lipschitzLinearRepresentation : lipschitzGroup Q →* (M ≃ₗ[R] M) where
  toFun := lipschitzLinearEquiv (Q := Q)
  map_one' := by
    ext m
    apply cliffordIota_injective (Q := Q)
    simp
  map_mul' x y := by
    ext m
    apply cliffordIota_injective (Q := Q)
    simp [LinearEquiv.mul_apply, mul_smul]
@[simp]
theorem lipschitzLinearRepresentation_apply (x : lipschitzGroup Q) :
    lipschitzLinearRepresentation (Q := Q) x = lipschitzLinearEquiv (Q := Q) x := rfl
noncomputable def pinConjAlgEquiv (x : pinGroup Q) : CliffordAlgebra Q ≃ₐ[R] CliffordAlgebra Q :=
  MulSemiringAction.toAlgEquiv R (CliffordAlgebra Q) (ConjAct.toConjAct (pinGroup.toUnits x))
omit [Invertible (2 : R)] in
@[simp]
theorem pinConjAlgEquiv_apply (x : pinGroup Q) (a : CliffordAlgebra Q) :
    pinConjAlgEquiv (Q := Q) x a =
      ConjAct.toConjAct (pinGroup.toUnits x) • a := rfl
noncomputable def pinRangeAction (x : pinGroup Q) :
    LinearMap.range (CliffordAlgebra.ι Q) →ₗ[R] LinearMap.range (CliffordAlgebra.ι Q) where
  toFun y := by
    let z := pinConjAlgEquiv (Q := Q) x y
    refine ⟨z, ?_⟩
    let m : M := Classical.choose y.property
    have hm : CliffordAlgebra.ι Q m = (y : CliffordAlgebra Q) := Classical.choose_spec y.property
    exact by
      simpa [z, hm] using pinGroup.conjAct_smul_ι_mem_range_ι
        (Q := Q) (x := pinGroup.toUnits x) x.prop m
  map_add' y z := by
    apply Subtype.ext
    simp [pinConjAlgEquiv]
  map_smul' a y := by
    apply Subtype.ext
    simp [pinConjAlgEquiv]
@[simp]
theorem pinRangeAction_apply (x : pinGroup Q) (y : LinearMap.range (CliffordAlgebra.ι Q)) :
    ((pinRangeAction (Q := Q) x y : LinearMap.range (CliffordAlgebra.ι Q)) : CliffordAlgebra Q) =
      pinConjAlgEquiv (Q := Q) x y := rfl
noncomputable def pinVectorAction (x : pinGroup Q) : M →ₗ[R] M :=
  (cliffordIotaRangeEquiv (Q := Q)).symm.toLinearMap.comp
    ((pinRangeAction (Q := Q) x).comp (cliffordIotaRangeEquiv (Q := Q)).toLinearMap)
@[simp]
theorem pinVectorAction_ι (x : pinGroup Q) (m : M) :
    CliffordAlgebra.ι Q (pinVectorAction (Q := Q) x m) =
      ConjAct.toConjAct (pinGroup.toUnits x) • CliffordAlgebra.ι Q m := by
  simp [pinVectorAction, pinConjAlgEquiv]
noncomputable def pinLinearEquiv (x : pinGroup Q) : M ≃ₗ[R] M :=
  { pinVectorAction (Q := Q) x with
    invFun := pinVectorAction (Q := Q) x⁻¹
    left_inv := by
      intro m
      apply cliffordIota_injective (Q := Q)
      simp [pinVectorAction_ι]
    right_inv := by
      intro m
      apply cliffordIota_injective (Q := Q)
      simp [pinVectorAction_ι] }
@[simp]
theorem pinLinearEquiv_apply (x : pinGroup Q) (m : M) :
    pinLinearEquiv (Q := Q) x m = pinVectorAction (Q := Q) x m := rfl
@[simp]
theorem pinLinearEquiv_ι (x : pinGroup Q) (m : M) :
    CliffordAlgebra.ι Q (pinLinearEquiv (Q := Q) x m) =
      ConjAct.toConjAct (pinGroup.toUnits x) • CliffordAlgebra.ι Q m :=
  pinVectorAction_ι (Q := Q) x m
noncomputable def pinLinearRepresentation : pinGroup Q →* (M ≃ₗ[R] M) where
  toFun := pinLinearEquiv (Q := Q)
  map_one' := by
    ext m
    apply cliffordIota_injective (Q := Q)
    simp
  map_mul' x y := by
    ext m
    apply cliffordIota_injective (Q := Q)
    simp [LinearEquiv.mul_apply, mul_smul]
@[simp]
theorem pinLinearRepresentation_apply (x : pinGroup Q) :
    pinLinearRepresentation (Q := Q) x = pinLinearEquiv (Q := Q) x := rfl
noncomputable instance : MulAction (pinGroup Q) M :=
  MulAction.compHom M (pinLinearRepresentation (Q := Q))
@[simp]
theorem pinVector_smul_def (x : pinGroup Q) (m : M) :
    x • m = pinLinearRepresentation (Q := Q) x m := rfl
theorem pinVector_preserves_quadratic (x : pinGroup Q) (m : M) :
    Q (pinLinearRepresentation (Q := Q) x m) = Q m := by
  have hsquare :
      CliffordAlgebra.ι Q (pinLinearRepresentation (Q := Q) x m) *
          CliffordAlgebra.ι Q (pinLinearRepresentation (Q := Q) x m) =
        algebraMap R (CliffordAlgebra Q) (Q m) := by
    calc
      CliffordAlgebra.ι Q (pinLinearRepresentation (Q := Q) x m) *
          CliffordAlgebra.ι Q (pinLinearRepresentation (Q := Q) x m) =
          pinConjAlgEquiv (Q := Q) x (CliffordAlgebra.ι Q m) *
            pinConjAlgEquiv (Q := Q) x (CliffordAlgebra.ι Q m) := by
              rw [pinLinearRepresentation_apply, pinLinearEquiv_ι (Q := Q) x m]
              simp [pinConjAlgEquiv]
      _ = pinConjAlgEquiv (Q := Q) x
            (CliffordAlgebra.ι Q m * CliffordAlgebra.ι Q m) := by
              symm
              exact (pinConjAlgEquiv (Q := Q) x).map_mul _ _
      _ = pinConjAlgEquiv (Q := Q) x (algebraMap R (CliffordAlgebra Q) (Q m)) := by
              rw [CliffordAlgebra.ι_sq_scalar (Q := Q)]
      _ = algebraMap R (CliffordAlgebra Q) (Q m) := by
              simp [pinConjAlgEquiv]
  have hsquare' :
      CliffordAlgebra.ι Q (pinLinearRepresentation (Q := Q) x m) *
          CliffordAlgebra.ι Q (pinLinearRepresentation (Q := Q) x m) =
        algebraMap R (CliffordAlgebra Q) (Q (pinLinearRepresentation (Q := Q) x m)) :=
    CliffordAlgebra.ι_sq_scalar (Q := Q) _
  apply cliffordAlgebraMap_injective (Q := Q)
  exact hsquare'.symm.trans hsquare
noncomputable def pinIsometryEquiv (x : pinGroup Q) : Q.IsometryEquiv Q where
  toLinearEquiv := pinLinearRepresentation (Q := Q) x
  map_app' := pinVector_preserves_quadratic (Q := Q) x
@[simp]
theorem pinIsometryEquiv_apply (x : pinGroup Q) (m : M) :
    pinIsometryEquiv (Q := Q) x m = pinLinearRepresentation (Q := Q) x m := rfl
noncomputable def pinIsometryRepresentation : pinGroup Q →* Q.IsometryEquiv Q where
  toFun := pinIsometryEquiv (Q := Q)
  map_one' := by
    apply DFunLike.ext
    intro m
    simpa [pinIsometryEquiv_apply] using
      congrArg (fun e : M ≃ₗ[R] M => e m) (pinLinearRepresentation (Q := Q)).map_one
  map_mul' x y := by
    apply DFunLike.ext
    intro m
    simpa [pinIsometryEquiv_apply, QuadraticMap.IsometryEquiv.mul_apply, LinearEquiv.mul_apply] using
      congrArg (fun e : M ≃ₗ[R] M => e m) ((pinLinearRepresentation (Q := Q)).map_mul x y)
@[simp]
theorem pinIsometryRepresentation_apply (x : pinGroup Q) :
    pinIsometryRepresentation (Q := Q) x = pinIsometryEquiv (Q := Q) x := rfl
@[simp]
theorem pinIsometryRepresentation_toLinearEquiv (x : pinGroup Q) :
    ((pinIsometryRepresentation (Q := Q) x : Q.IsometryEquiv Q) : M ≃ₗ[R] M) =
      pinLinearRepresentation (Q := Q) x := rfl
noncomputable def spinConjAlgEquiv (x : spinGroup Q) : CliffordAlgebra Q ≃ₐ[R] CliffordAlgebra Q :=
  MulSemiringAction.toAlgEquiv R (CliffordAlgebra Q) (ConjAct.toConjAct (spinGroup.toUnits x))
omit [Invertible (2 : R)] in
@[simp]
theorem spinConjAlgEquiv_apply (x : spinGroup Q) (a : CliffordAlgebra Q) :
    spinConjAlgEquiv (Q := Q) x a =
      ConjAct.toConjAct (spinGroup.toUnits x) • a := rfl
noncomputable def spinRangeAction (x : spinGroup Q) :
    LinearMap.range (CliffordAlgebra.ι Q) →ₗ[R] LinearMap.range (CliffordAlgebra.ι Q) where
  toFun y := by
    let z := spinConjAlgEquiv (Q := Q) x y
    refine ⟨z, ?_⟩
    let m : M := Classical.choose y.property
    have hm : CliffordAlgebra.ι Q m = (y : CliffordAlgebra Q) := Classical.choose_spec y.property
    exact by
      simpa [z, hm] using spinGroup.conjAct_smul_ι_mem_range_ι
        (Q := Q) (x := spinGroup.toUnits x) x.prop m
  map_add' y z := by
    apply Subtype.ext
    simp [spinConjAlgEquiv]
  map_smul' a y := by
    apply Subtype.ext
    simp [spinConjAlgEquiv]
@[simp]
theorem spinRangeAction_apply (x : spinGroup Q) (y : LinearMap.range (CliffordAlgebra.ι Q)) :
    ((spinRangeAction (Q := Q) x y : LinearMap.range (CliffordAlgebra.ι Q)) : CliffordAlgebra Q) =
      spinConjAlgEquiv (Q := Q) x y := rfl
noncomputable def spinVectorAction (x : spinGroup Q) : M →ₗ[R] M :=
  (cliffordIotaRangeEquiv (Q := Q)).symm.toLinearMap.comp
    ((spinRangeAction (Q := Q) x).comp (cliffordIotaRangeEquiv (Q := Q)).toLinearMap)
@[simp]
theorem spinVectorAction_ι (x : spinGroup Q) (m : M) :
    CliffordAlgebra.ι Q (spinVectorAction (Q := Q) x m) =
      ConjAct.toConjAct (spinGroup.toUnits x) • CliffordAlgebra.ι Q m := by
  simp [spinVectorAction, spinConjAlgEquiv]
noncomputable def spinLinearEquiv (x : spinGroup Q) : M ≃ₗ[R] M :=
  { spinVectorAction (Q := Q) x with
    invFun := spinVectorAction (Q := Q) x⁻¹
    left_inv := by
      intro m
      apply cliffordIota_injective (Q := Q)
      simp [spinVectorAction_ι]
    right_inv := by
      intro m
      apply cliffordIota_injective (Q := Q)
      simp [spinVectorAction_ι] }
@[simp]
theorem spinLinearEquiv_apply (x : spinGroup Q) (m : M) :
    spinLinearEquiv (Q := Q) x m = spinVectorAction (Q := Q) x m := rfl
@[simp]
theorem spinLinearEquiv_ι (x : spinGroup Q) (m : M) :
    CliffordAlgebra.ι Q (spinLinearEquiv (Q := Q) x m) =
      ConjAct.toConjAct (spinGroup.toUnits x) • CliffordAlgebra.ι Q m :=
  spinVectorAction_ι (Q := Q) x m
noncomputable def spinLinearRepresentation : spinGroup Q →* (M ≃ₗ[R] M) where
  toFun := spinLinearEquiv (Q := Q)
  map_one' := by
    ext m
    apply cliffordIota_injective (Q := Q)
    simp
  map_mul' x y := by
    ext m
    apply cliffordIota_injective (Q := Q)
    simp [LinearEquiv.mul_apply, mul_smul]
@[simp]
theorem spinLinearRepresentation_apply (x : spinGroup Q) :
    spinLinearRepresentation (Q := Q) x = spinLinearEquiv (Q := Q) x := rfl
noncomputable instance : MulAction (spinGroup Q) M :=
  MulAction.compHom M (spinLinearRepresentation (Q := Q))
@[simp]
theorem spinVector_smul_def (x : spinGroup Q) (m : M) :
    x • m = spinLinearRepresentation (Q := Q) x m := rfl
theorem spinVector_preserves_quadratic (x : spinGroup Q) (m : M) :
    Q (spinLinearRepresentation (Q := Q) x m) = Q m := by
  have hsquare :
      CliffordAlgebra.ι Q (spinLinearRepresentation (Q := Q) x m) *
          CliffordAlgebra.ι Q (spinLinearRepresentation (Q := Q) x m) =
        algebraMap R (CliffordAlgebra Q) (Q m) := by
    calc
      CliffordAlgebra.ι Q (spinLinearRepresentation (Q := Q) x m) *
          CliffordAlgebra.ι Q (spinLinearRepresentation (Q := Q) x m) =
          spinConjAlgEquiv (Q := Q) x (CliffordAlgebra.ι Q m) *
            spinConjAlgEquiv (Q := Q) x (CliffordAlgebra.ι Q m) := by
              rw [spinLinearRepresentation_apply, spinLinearEquiv_ι (Q := Q) x m]
              simp [spinConjAlgEquiv]
      _ = spinConjAlgEquiv (Q := Q) x
            (CliffordAlgebra.ι Q m * CliffordAlgebra.ι Q m) := by
              symm
              exact (spinConjAlgEquiv (Q := Q) x).map_mul _ _
      _ = spinConjAlgEquiv (Q := Q) x (algebraMap R (CliffordAlgebra Q) (Q m)) := by
              rw [CliffordAlgebra.ι_sq_scalar (Q := Q)]
      _ = algebraMap R (CliffordAlgebra Q) (Q m) := by
              simp [spinConjAlgEquiv]
  have hsquare' :
      CliffordAlgebra.ι Q (spinLinearRepresentation (Q := Q) x m) *
          CliffordAlgebra.ι Q (spinLinearRepresentation (Q := Q) x m) =
        algebraMap R (CliffordAlgebra Q) (Q (spinLinearRepresentation (Q := Q) x m)) :=
    CliffordAlgebra.ι_sq_scalar (Q := Q) _
  apply cliffordAlgebraMap_injective (Q := Q)
  exact hsquare'.symm.trans hsquare
noncomputable def spinIsometryEquiv (x : spinGroup Q) : Q.IsometryEquiv Q where
  toLinearEquiv := spinLinearRepresentation (Q := Q) x
  map_app' := spinVector_preserves_quadratic (Q := Q) x
@[simp]
theorem spinIsometryEquiv_apply (x : spinGroup Q) (m : M) :
    spinIsometryEquiv (Q := Q) x m = spinLinearRepresentation (Q := Q) x m := rfl
noncomputable def spinIsometryRepresentation : spinGroup Q →* Q.IsometryEquiv Q where
  toFun := spinIsometryEquiv (Q := Q)
  map_one' := by
    apply DFunLike.ext
    intro m
    simpa [spinIsometryEquiv_apply] using
      congrArg (fun e : M ≃ₗ[R] M => e m) (spinLinearRepresentation (Q := Q)).map_one
  map_mul' x y := by
    apply DFunLike.ext
    intro m
    simpa [spinIsometryEquiv_apply, QuadraticMap.IsometryEquiv.mul_apply, LinearEquiv.mul_apply] using
      congrArg (fun e : M ≃ₗ[R] M => e m) ((spinLinearRepresentation (Q := Q)).map_mul x y)
@[simp]
theorem spinIsometryRepresentation_apply (x : spinGroup Q) :
    spinIsometryRepresentation (Q := Q) x = spinIsometryEquiv (Q := Q) x := rfl
@[simp]
theorem spinIsometryRepresentation_toLinearEquiv (x : spinGroup Q) :
    ((spinIsometryRepresentation (Q := Q) x : Q.IsometryEquiv Q) : M ≃ₗ[R] M) =
      spinLinearRepresentation (Q := Q) x := rfl
@[simp]
theorem pinLinearRepresentation_spinGroupToPinGroup (x : spinGroup Q) :
    pinLinearRepresentation (Q := Q) (spinGroupToPinGroup (Q := Q) x) =
      spinLinearRepresentation (Q := Q) x := by
  ext m
  apply cliffordIota_injective (Q := Q)
  have hUnits : pinGroup.toUnits (spinGroupToPinGroup (Q := Q) x) = spinGroup.toUnits x := by
    ext
    rfl
  rw [pinLinearRepresentation_apply, spinLinearRepresentation_apply,
    pinLinearEquiv_ι, spinLinearEquiv_ι, hUnits]
@[simp]
theorem lipschitzLinearRepresentation_toUnits_spinGroup (x : spinGroup Q) :
    lipschitzLinearRepresentation (Q := Q)
        ⟨spinGroup.toUnits x, spinGroup.units_mem_lipschitzGroup x.prop⟩ =
      spinLinearRepresentation (Q := Q) x := by
  ext m
  apply cliffordIota_injective (Q := Q)
  simp
@[simp]
theorem pinIsometryRepresentation_comp_spinGroupToPinGroup :
    (pinIsometryRepresentation (Q := Q)).comp (spinGroupToPinGroup (Q := Q)) =
      spinIsometryRepresentation (Q := Q) := by
  ext x m
  exact congrArg (fun e : M ≃ₗ[R] M => e m)
    (pinLinearRepresentation_spinGroupToPinGroup (Q := Q) x)
section SpecialOrthogonal
noncomputable def spinSpecialOrthogonalRepresentation
    [Module.Free R M] [Module.Finite R M]
    (hdet : ∀ x : spinGroup Q, LinearEquiv.det (spinLinearRepresentation (Q := Q) x) = 1) :
    spinGroup Q →* Q.specialOrthogonalGroup where
  toFun x := ⟨spinIsometryRepresentation (Q := Q) x,
    by
      rw [QuadraticForm.mem_specialOrthogonalGroup_iff, spinIsometryRepresentation_toLinearEquiv]
      exact hdet x⟩
  map_one' := by
    apply Subtype.ext
    exact (spinIsometryRepresentation (Q := Q)).map_one
  map_mul' x y := by
    apply Subtype.ext
    exact (spinIsometryRepresentation (Q := Q)).map_mul x y
@[simp]
theorem coe_spinSpecialOrthogonalRepresentation
    [Module.Free R M] [Module.Finite R M]
    (hdet : ∀ x : spinGroup Q, LinearEquiv.det (spinLinearRepresentation (Q := Q) x) = 1)
    (x : spinGroup Q) :
    ↑(spinSpecialOrthogonalRepresentation (Q := Q) hdet x) =
      spinIsometryRepresentation (Q := Q) x := rfl
@[simp]
theorem spinSpecialOrthogonalRepresentation_comp_subtype
    [Module.Free R M] [Module.Finite R M]
    (hdet : ∀ x : spinGroup Q, LinearEquiv.det (spinLinearRepresentation (Q := Q) x) = 1) :
    (Q.specialOrthogonalGroup.subtype).comp
        (spinSpecialOrthogonalRepresentation (Q := Q) hdet) =
      spinIsometryRepresentation (Q := Q) := by
  ext x
  rfl
end SpecialOrthogonal
noncomputable def cliffordIotaUnit (a : M) [Invertible (Q a)] : (CliffordAlgebra Q)ˣ :=
  (CliffordAlgebra.isUnit_ι_of_isUnit (Q := Q) (isUnit_of_invertible (Q a))).unit
omit [Invertible (2 : R)] in
@[simp]
theorem coe_cliffordIotaUnit (a : M) [Invertible (Q a)] :
    ((cliffordIotaUnit (Q := Q) a : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) =
      CliffordAlgebra.ι Q a :=
  IsUnit.unit_spec <| CliffordAlgebra.isUnit_ι_of_isUnit (Q := Q) (isUnit_of_invertible (Q a))
noncomputable def cliffordIotaLipschitz (a : M) [Invertible (Q a)] : lipschitzGroup Q :=
  ⟨cliffordIotaUnit (Q := Q) a, by
    unfold lipschitzGroup
    exact Subgroup.subset_closure <| by
      change (((cliffordIotaUnit (Q := Q) a : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) ∈
        Set.range (CliffordAlgebra.ι Q)
      exact ⟨a, coe_cliffordIotaUnit (Q := Q) a⟩⟩
omit [Invertible (2 : R)] in
@[simp]
theorem coe_cliffordIotaLipschitz (a : M) [Invertible (Q a)] :
    (((cliffordIotaLipschitz (Q := Q) a : lipschitzGroup Q) : (CliffordAlgebra Q)ˣ) :
        CliffordAlgebra Q) =
      CliffordAlgebra.ι Q a :=
  coe_cliffordIotaUnit (Q := Q) a
theorem lipschitzLinearRepresentation_apply_cliffordIota
    (a b : M) [Invertible (Q a)] :
    lipschitzLinearRepresentation (Q := Q) (cliffordIotaLipschitz (Q := Q) a) b =
      (⅟(Q a) * QuadraticMap.polar Q a b) • a - b := by
  let x : lipschitzGroup Q := cliffordIotaLipschitz (Q := Q) a
  letI : Invertible (CliffordAlgebra.ι Q a) := (cliffordIotaUnit (Q := Q) a).invertible
  apply cliffordIota_injective (Q := Q)
  rw [lipschitzLinearRepresentation_apply, lipschitzLinearEquiv_ι, ConjAct.units_smul_def,
    ConjAct.ofConjAct_toConjAct]
  change (((x : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * CliffordAlgebra.ι Q b *
      ↑((x : (CliffordAlgebra Q)ˣ)⁻¹)) =
    CliffordAlgebra.ι Q ((⅟(Q a) * QuadraticMap.polar Q a b) • a - b)
  simp [x, cliffordIotaLipschitz]
  rw [← invOf_units (cliffordIotaUnit (Q := Q) a)]
  simpa [cliffordIotaLipschitz, cliffordIotaUnit] using
    (CliffordAlgebra.ι_mul_ι_mul_invOf_ι (Q := Q) a b)
theorem lipschitzLinearRepresentation_apply_cliffordIota_self
    (a : M) [Invertible (Q a)] :
    lipschitzLinearRepresentation (Q := Q) (cliffordIotaLipschitz (Q := Q) a) a = a := by
  rw [lipschitzLinearRepresentation_apply_cliffordIota (Q := Q) a a]
  have hcoef : (⅟(Q a) * QuadraticMap.polar Q a a : R) = 2 := by
    have hq1 : (⅟(Q a) * Q a : R) = 1 := invOf_mul_self (Q a)
    rw [QuadraticMap.polar_self, two_smul, mul_add, hq1]
    simpa using (two_mul (1 : R)).symm
  rw [hcoef]
  simp [two_smul, sub_eq_add_neg, add_assoc]
theorem lipschitzLinearRepresentation_mem_span_singleton_cliffordIota
    (a b : M) [Invertible (Q a)] (hb : b ∈ R ∙ a) :
    lipschitzLinearRepresentation (Q := Q) (cliffordIotaLipschitz (Q := Q) a) b ∈ R ∙ a := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hb
  rw [map_smul, lipschitzLinearRepresentation_apply_cliffordIota_self (Q := Q) a]
  exact Submodule.mem_span_singleton.mpr ⟨c, rfl⟩
theorem lipschitzLinearRepresentation_add_self_mem_span_singleton_cliffordIota
    (a b : M) [Invertible (Q a)] :
    lipschitzLinearRepresentation (Q := Q) (cliffordIotaLipschitz (Q := Q) a) b + b ∈ R ∙ a := by
  rw [lipschitzLinearRepresentation_apply_cliffordIota (Q := Q) a b]
  simpa [sub_eq_add_neg, add_assoc] using
    (Submodule.smul_mem (R ∙ a) (⅟(Q a) * QuadraticMap.polar Q a b)
      (Submodule.mem_span_singleton_self a))
theorem lipschitzLinearRepresentation_span_singleton_le_comap_cliffordIota
    (a : M) [Invertible (Q a)] :
    (R ∙ a) ≤ (R ∙ a).comap
      (((lipschitzLinearRepresentation (Q := Q) (cliffordIotaLipschitz (Q := Q) a)) :
          M ≃ₗ[R] M) : M →ₗ[R] M) := by
  intro b hb
  exact lipschitzLinearRepresentation_mem_span_singleton_cliffordIota (Q := Q) a b hb
theorem lipschitzLinearRepresentation_mapQ_span_singleton_eq_neg_id_cliffordIota
    (a : M) [Invertible (Q a)] :
    (R ∙ a).mapQ (R ∙ a)
      ((((lipschitzLinearRepresentation (Q := Q) (cliffordIotaLipschitz (Q := Q) a)) :
          M ≃ₗ[R] M) : M →ₗ[R] M))
      (lipschitzLinearRepresentation_span_singleton_le_comap_cliffordIota (Q := Q) a) =
      (-1 : R) • LinearMap.id := by
  ext b
  apply (Submodule.Quotient.eq (R ∙ a)).mpr
  simpa [sub_eq_add_neg, add_assoc] using
    lipschitzLinearRepresentation_add_self_mem_span_singleton_cliffordIota (Q := Q) a b
theorem lipschitzLinearRepresentation_restrict_span_singleton_eq_id_cliffordIota
    (a : M) [Invertible (Q a)] :
    ((((lipschitzLinearRepresentation (Q := Q) (cliffordIotaLipschitz (Q := Q) a)) :
        M ≃ₗ[R] M) : M →ₗ[R] M).restrict
      (lipschitzLinearRepresentation_span_singleton_le_comap_cliffordIota (Q := Q) a)) =
      LinearMap.id := by
  ext b
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp b.2
  have hc_mem : c • a ∈ R ∙ a := Submodule.smul_mem _ c (Submodule.mem_span_singleton_self a)
  have hb : b = ⟨c • a, hc_mem⟩ := by
    apply Subtype.ext
    simpa using hc.symm
  rw [hb]
  simpa [LinearMap.restrict_apply, map_smul, lipschitzLinearRepresentation_apply,
    lipschitzLinearEquiv_apply] using
    congrArg (fun m => c • m)
      (lipschitzLinearRepresentation_apply_cliffordIota_self (Q := Q) a)
omit [Invertible (2 : R)] in
/-- A vector of quadratic norm `-1` defines a pin element. -/
theorem iota_mem_pinGroup_of_quadratic_eq_neg_one (m : M) (hq : Q m = -1) :
    CliffordAlgebra.ι Q m ∈ pinGroup Q := by
  let u : (CliffordAlgebra Q)ˣ :=
    (CliffordAlgebra.isUnit_ι_of_isUnit (Q := Q) (by rw [hq]; exact isUnit_neg_one)).unit
  have hu : (u : CliffordAlgebra Q) = CliffordAlgebra.ι Q m := by
    exact IsUnit.unit_spec <|
      CliffordAlgebra.isUnit_ι_of_isUnit (Q := Q) (by rw [hq]; exact isUnit_neg_one)
  have huPin : (u : CliffordAlgebra Q) ∈ pinGroup Q := by
    rw [pinGroup.units_mem_iff]
    constructor
    · unfold lipschitzGroup
      exact Subgroup.subset_closure <| by
        change (u : CliffordAlgebra Q) ∈ Set.range (CliffordAlgebra.ι Q)
        exact ⟨m, hu⟩
    · refine (Unitary.mem_iff).2 ?_
      constructor
      · calc
          star (u : CliffordAlgebra Q) * (u : CliffordAlgebra Q) =
              star (CliffordAlgebra.ι Q m) * CliffordAlgebra.ι Q m := by
                rw [hu]
          _ = (-CliffordAlgebra.ι Q m) * CliffordAlgebra.ι Q m := by
                rw [CliffordAlgebra.star_ι]
          _ = -(CliffordAlgebra.ι Q m * CliffordAlgebra.ι Q m) := by
                rw [neg_mul]
          _ = -algebraMap R (CliffordAlgebra Q) (Q m) := by
                rw [CliffordAlgebra.ι_sq_scalar]
          _ = 1 := by
                rw [hq]
                simp
      · calc
          (u : CliffordAlgebra Q) * star (u : CliffordAlgebra Q) =
              CliffordAlgebra.ι Q m * star (CliffordAlgebra.ι Q m) := by
                rw [hu]
          _ = CliffordAlgebra.ι Q m * (-CliffordAlgebra.ι Q m) := by
                rw [CliffordAlgebra.star_ι]
          _ = -(CliffordAlgebra.ι Q m * CliffordAlgebra.ι Q m) := by
                rw [mul_neg]
          _ = -algebraMap R (CliffordAlgebra Q) (Q m) := by
                rw [CliffordAlgebra.ι_sq_scalar]
          _ = 1 := by
                rw [hq]
                simp
  rw [← hu]
  exact huPin
omit [Invertible (2 : R)] in
/-- The canonical pin element attached to a vector of quadratic norm `-1`. -/
noncomputable def pinIotaOfQuadraticEqNegOne (m : M) (hq : Q m = -1) : pinGroup Q :=
  ⟨CliffordAlgebra.ι Q m, iota_mem_pinGroup_of_quadratic_eq_neg_one (Q := Q) m hq⟩
omit [Invertible (2 : R)] in
@[simp] theorem coe_pinIotaOfQuadraticEqNegOne (m : M) (hq : Q m = -1) :
    ((pinIotaOfQuadraticEqNegOne (Q := Q) m hq : pinGroup Q) : CliffordAlgebra Q) =
      CliffordAlgebra.ι Q m :=
  rfl
omit [Invertible (2 : R)] in
/-- The canonical spin element attached to a pair of vectors of quadratic norm `-1`. -/
noncomputable def spinIotaPairOfQuadraticEqNegOne (a b : M) (ha : Q a = -1) (hb : Q b = -1) :
    spinGroup Q := by
  refine ⟨CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b, ?_⟩
  rw [spinGroup.mem_iff]
  constructor
  · exact (pinGroup Q).mul_mem
      (iota_mem_pinGroup_of_quadratic_eq_neg_one (Q := Q) a ha)
      (iota_mem_pinGroup_of_quadratic_eq_neg_one (Q := Q) b hb)
  · simpa [CliffordAlgebra.even] using CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero (Q := Q) a b
omit [Invertible (2 : R)] in
@[simp] theorem coe_spinIotaPairOfQuadraticEqNegOne (a b : M) (ha : Q a = -1) (hb : Q b = -1) :
    ((spinIotaPairOfQuadraticEqNegOne (Q := Q) a b ha hb : spinGroup Q) : CliffordAlgebra Q) =
      CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b :=
  rfl
theorem pinLinearRepresentation_apply_iota_of_quadratic_eq_neg_one
    (a b : M) (hq : Q a = -1) :
    pinLinearRepresentation (Q := Q)
        ⟨CliffordAlgebra.ι Q a, iota_mem_pinGroup_of_quadratic_eq_neg_one (Q := Q) a hq⟩ b =
      (-(QuadraticMap.polar Q a b)) • a - b := by
  let x : pinGroup Q :=
    ⟨CliffordAlgebra.ι Q a, iota_mem_pinGroup_of_quadratic_eq_neg_one (Q := Q) a hq⟩
  letI : Invertible (Q a) := by
    rw [hq]
    exact isUnit_neg_one.invertible
  letI : Invertible (CliffordAlgebra.ι Q a) := CliffordAlgebra.invertibleιOfInvertible (Q := Q) a
  have hInv : (⅟(Q a) : R) = -1 := by
    apply invOf_eq_right_inv
    rw [hq]
    simp
  apply cliffordIota_injective (Q := Q)
  rw [pinLinearRepresentation_apply, pinLinearEquiv_ι, ConjAct.units_smul_def,
    ConjAct.ofConjAct_toConjAct]
  rw [← invOf_units (pinGroup.toUnits x)]
  simp [x]
  rw [CliffordAlgebra.ι_mul_ι_mul_invOf_ι]
  rw [hInv]
  simp
theorem pinLinearRepresentation_apply_iota_of_quadratic_eq_neg_one_self
    (a : M) (hq : Q a = -1) :
    pinLinearRepresentation (Q := Q)
        ⟨CliffordAlgebra.ι Q a, iota_mem_pinGroup_of_quadratic_eq_neg_one (Q := Q) a hq⟩ a = a := by
  rw [pinLinearRepresentation_apply_iota_of_quadratic_eq_neg_one (Q := Q) a a hq]
  rw [QuadraticMap.polar_self, hq]
  have htwo : -(2 • (-1 : R)) = (2 : R) := by norm_num
  rw [htwo]
  simp [two_smul, sub_eq_add_neg, add_assoc]
theorem pinLinearRepresentation_mem_span_singleton_of_quadratic_eq_neg_one
    (a b : M) (hq : Q a = -1) (hb : b ∈ R ∙ a) :
    pinLinearRepresentation (Q := Q)
        ⟨CliffordAlgebra.ι Q a, iota_mem_pinGroup_of_quadratic_eq_neg_one (Q := Q) a hq⟩ b ∈ R ∙ a := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hb
  rw [map_smul, pinLinearRepresentation_apply_iota_of_quadratic_eq_neg_one_self (Q := Q) a hq]
  exact Submodule.mem_span_singleton.mpr ⟨c, rfl⟩
theorem pinLinearRepresentation_span_singleton_le_comap_of_quadratic_eq_neg_one
    (a : M) (hq : Q a = -1) :
    (R ∙ a) ≤ (R ∙ a).comap
      (((pinLinearRepresentation (Q := Q)
          ⟨CliffordAlgebra.ι Q a, iota_mem_pinGroup_of_quadratic_eq_neg_one (Q := Q) a hq⟩) :
            M ≃ₗ[R] M) : M →ₗ[R] M) := by
  intro b hb
  exact pinLinearRepresentation_mem_span_singleton_of_quadratic_eq_neg_one (Q := Q) a b hq hb
section DualProd
variable {K : Type*} [CommRing K]
variable {W : Type*} [AddCommGroup W] [Module K W]
variable [Invertible (2 : K)]
end DualProd
section Field
variable {K : Type*} [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V]
variable (Q : QuadraticForm K V) [Invertible (2 : K)] [FiniteDimensional K V]
theorem lipschitzLinearRepresentation_det_toLinearMap_cliffordIota
    (a : V) [Invertible (Q a)] :
    LinearMap.det
        ((((lipschitzLinearRepresentation (Q := Q) (cliffordIotaLipschitz (Q := Q) a)) :
            V ≃ₗ[K] V) : V →ₗ[K] V)) =
      (-1 : K) ^ (Module.finrank K V - 1) := by
  let f : V →ₗ[K] V :=
    (((lipschitzLinearRepresentation (Q := Q) (cliffordIotaLipschitz (Q := Q) a)) :
        V ≃ₗ[K] V) : V →ₗ[K] V)
  let p : Submodule K V := K ∙ a
  change LinearMap.det f = (-1 : K) ^ (Module.finrank K V - 1)
  have hp : p ≤ p.comap f := by
    simpa [p, f] using
      lipschitzLinearRepresentation_span_singleton_le_comap_cliffordIota (Q := Q) a
  have hrestrict : f.restrict hp = LinearMap.id := by
    simpa [p, f] using
      lipschitzLinearRepresentation_restrict_span_singleton_eq_id_cliffordIota (Q := Q) a
  have hmapQ : p.mapQ p f hp = (-1 : K) • LinearMap.id := by
    simpa [p, f] using
      lipschitzLinearRepresentation_mapQ_span_singleton_eq_neg_id_cliffordIota (Q := Q) a
  have ha : a ≠ 0 := by
    intro ha
    exact (isUnit_of_invertible (Q a)).ne_zero (by simp [ha])
  have hfin : Module.finrank K (V ⧸ p) = Module.finrank K V - 1 := by
    have hdim : Module.finrank K (V ⧸ p) + 1 = Module.finrank K V := by
      simpa [p, finrank_span_singleton ha] using p.finrank_quotient_add_finrank
    exact Nat.eq_sub_of_add_eq hdim
  calc
    LinearMap.det f = LinearMap.det (f.restrict hp) * LinearMap.det (p.mapQ p f hp) := by
      simpa [p, f] using LinearMap.det_eq_det_mul_det (W := p) f hp
    _ = 1 * LinearMap.det ((-1 : K) • (LinearMap.id : (V ⧸ p) →ₗ[K] (V ⧸ p))) := by
      simp [hrestrict, hmapQ]
    _ = (-1 : K) ^ Module.finrank K (V ⧸ p) := by
      rw [LinearMap.det_smul, LinearMap.det_id]
      simp
    _ = (-1 : K) ^ (Module.finrank K V - 1) := by rw [hfin]
theorem lipschitzLinearRepresentation_det_cliffordIota
    (a : V) [Invertible (Q a)] :
    LinearEquiv.det (lipschitzLinearRepresentation (Q := Q) (cliffordIotaLipschitz (Q := Q) a)) =
      (-1 : Kˣ) ^ (Module.finrank K V - 1) := by
  apply Units.ext
  rw [LinearEquiv.coe_det]
  simpa using lipschitzLinearRepresentation_det_toLinearMap_cliffordIota (Q := Q) a
def lipschitzVal (x : lipschitzGroup Q) : CliffordAlgebra Q :=
  ((x : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)
def lipschitzLinearRepresentationDetParity (x : lipschitzGroup Q) : Prop :=
  (CliffordAlgebra.involute (Q := Q) (lipschitzVal (Q := Q) x) = lipschitzVal (Q := Q) x ∧
      LinearEquiv.det (lipschitzLinearRepresentation (Q := Q) x) = 1)
    ∨
  (CliffordAlgebra.involute (Q := Q) (lipschitzVal (Q := Q) x) = -(lipschitzVal (Q := Q) x) ∧
      LinearEquiv.det (lipschitzLinearRepresentation (Q := Q) x) =
        (-1 : Kˣ) ^ (Module.finrank K V - 1))
theorem lipschitzLinearRepresentationDetParity_cliffordIota
    (a : V) [Invertible (Q a)] :
    lipschitzLinearRepresentationDetParity (Q := Q) (cliffordIotaLipschitz (Q := Q) a) := by
  right
  constructor
  · change CliffordAlgebra.involute (Q := Q) (CliffordAlgebra.ι Q a) = -CliffordAlgebra.ι Q a
    simp
  · exact lipschitzLinearRepresentation_det_cliffordIota (Q := Q) a
omit [Invertible (2 : K)] [FiniteDimensional K V] in
@[simp]
theorem coe_cliffordIotaLipschitz_inv (a : V) [Invertible (Q a)] :
    lipschitzVal (Q := Q) ((cliffordIotaLipschitz (Q := Q) a)⁻¹) =
      (⅟(Q a)) • CliffordAlgebra.ι Q a := by
  letI : Invertible (CliffordAlgebra.ι Q a) := (cliffordIotaUnit (Q := Q) a).invertible
  change (⅟(CliffordAlgebra.ι Q a) : CliffordAlgebra Q) = _
  simpa using (CliffordAlgebra.invOf_ι (Q := Q) a)
theorem lipschitzLinearRepresentationDetParity_inv_cliffordIota
    (a : V) [Invertible (Q a)] :
    lipschitzLinearRepresentationDetParity (Q := Q) ((cliffordIotaLipschitz (Q := Q) a)⁻¹) := by
  right
  constructor
  · rw [coe_cliffordIotaLipschitz_inv (Q := Q) a]
    simp [CliffordAlgebra.involute_ι, map_smul]
  · have hdetInv :
        LinearEquiv.det
            (lipschitzLinearRepresentation (Q := Q) ((cliffordIotaLipschitz (Q := Q) a)⁻¹)) =
          (LinearEquiv.det
            (lipschitzLinearRepresentation (Q := Q) (cliffordIotaLipschitz (Q := Q) a)))⁻¹ := by
      rw [(lipschitzLinearRepresentation (Q := Q)).map_inv]
      exact map_inv (LinearEquiv.det : (V ≃ₗ[K] V) →* Kˣ)
        (lipschitzLinearRepresentation (Q := Q) (cliffordIotaLipschitz (Q := Q) a))
    rw [hdetInv, lipschitzLinearRepresentation_det_cliffordIota (Q := Q) a]
    let n : ℕ := Module.finrank K V - 1
    have hsq : ((-1 : Kˣ) ^ n) * ((-1 : Kˣ) ^ n) = 1 := by
      apply Units.ext
      change (((-1 : K) ^ n) * ((-1 : K) ^ n)) = 1
      rw [← pow_add, ← two_mul n, pow_mul]
      simp
    exact inv_eq_of_mul_eq_one_left hsq
omit [FiniteDimensional K V] in
theorem lipschitzLinearRepresentationDetParity_mul {x y : lipschitzGroup Q}
    (hx : lipschitzLinearRepresentationDetParity (Q := Q) x)
    (hy : lipschitzLinearRepresentationDetParity (Q := Q) y) :
    lipschitzLinearRepresentationDetParity (Q := Q) (x * y) := by
  have hinvoluteMul :
      CliffordAlgebra.involute (Q := Q) (lipschitzVal (Q := Q) (x * y)) =
        CliffordAlgebra.involute (Q := Q) (lipschitzVal (Q := Q) x) *
          CliffordAlgebra.involute (Q := Q) (lipschitzVal (Q := Q) y) := by
    change CliffordAlgebra.involute (Q := Q)
        (lipschitzVal (Q := Q) x * lipschitzVal (Q := Q) y) = _
    exact map_mul (CliffordAlgebra.involute (Q := Q))
      (lipschitzVal (Q := Q) x) (lipschitzVal (Q := Q) y)
  have hdetMul :
      LinearEquiv.det (lipschitzLinearRepresentation (Q := Q) (x * y)) =
        LinearEquiv.det (lipschitzLinearRepresentation (Q := Q) x) *
          LinearEquiv.det (lipschitzLinearRepresentation (Q := Q) y) := by
    rw [(lipschitzLinearRepresentation (Q := Q)).map_mul]
    exact map_mul (LinearEquiv.det : (V ≃ₗ[K] V) →* Kˣ)
      (lipschitzLinearRepresentation (Q := Q) x) (lipschitzLinearRepresentation (Q := Q) y)
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · left
    constructor
    · calc
        CliffordAlgebra.involute (Q := Q) (lipschitzVal (Q := Q) (x * y)) =
            CliffordAlgebra.involute (Q := Q) (lipschitzVal (Q := Q) x) *
              CliffordAlgebra.involute (Q := Q) (lipschitzVal (Q := Q) y) := hinvoluteMul
        _ = lipschitzVal (Q := Q) x * lipschitzVal (Q := Q) y := by rw [hx.1, hy.1]
        _ = lipschitzVal (Q := Q) (x * y) := by rfl
    · rw [hdetMul, hx.2, hy.2]
      simp
  · right
    constructor
    · calc
        CliffordAlgebra.involute (Q := Q) (lipschitzVal (Q := Q) (x * y)) =
            CliffordAlgebra.involute (Q := Q) (lipschitzVal (Q := Q) x) *
              CliffordAlgebra.involute (Q := Q) (lipschitzVal (Q := Q) y) := hinvoluteMul
        _ = lipschitzVal (Q := Q) x * (-(lipschitzVal (Q := Q) y)) := by rw [hx.1, hy.1]
        _ = -(lipschitzVal (Q := Q) x * lipschitzVal (Q := Q) y) := by rw [mul_neg]
        _ = -(lipschitzVal (Q := Q) (x * y)) := by rfl
    · rw [hdetMul, hx.2, hy.2]
      simp
  · right
    constructor
    · calc
        CliffordAlgebra.involute (Q := Q) (lipschitzVal (Q := Q) (x * y)) =
            CliffordAlgebra.involute (Q := Q) (lipschitzVal (Q := Q) x) *
              CliffordAlgebra.involute (Q := Q) (lipschitzVal (Q := Q) y) := hinvoluteMul
        _ = (-(lipschitzVal (Q := Q) x)) * lipschitzVal (Q := Q) y := by rw [hx.1, hy.1]
        _ = -(lipschitzVal (Q := Q) x * lipschitzVal (Q := Q) y) := by rw [neg_mul]
        _ = -(lipschitzVal (Q := Q) (x * y)) := by rfl
    · rw [hdetMul, hx.2, hy.2]
      simp
  · left
    constructor
    · calc
        CliffordAlgebra.involute (Q := Q) (lipschitzVal (Q := Q) (x * y)) =
            CliffordAlgebra.involute (Q := Q) (lipschitzVal (Q := Q) x) *
              CliffordAlgebra.involute (Q := Q) (lipschitzVal (Q := Q) y) := hinvoluteMul
        _ = (-(lipschitzVal (Q := Q) x)) * (-(lipschitzVal (Q := Q) y)) := by rw [hx.1, hy.1]
        _ = lipschitzVal (Q := Q) x * lipschitzVal (Q := Q) y := by simp
        _ = lipschitzVal (Q := Q) (x * y) := by rfl
    · rw [hdetMul, hx.2, hy.2]
      let n : ℕ := Module.finrank K V - 1
      have hsq : ((-1 : Kˣ) ^ n) * ((-1 : Kˣ) ^ n) = 1 := by
        apply Units.ext
        change (((-1 : K) ^ n) * ((-1 : K) ^ n)) = 1
        rw [← pow_add, ← two_mul n, pow_mul]
        simp
      have hd : (((-1 : Kˣ) ^ n)⁻¹) = (-1 : Kˣ) ^ n :=
        inv_eq_of_mul_eq_one_left hsq
      calc
        (-1 : Kˣ) ^ n * (-1 : Kˣ) ^ n = ((-1 : Kˣ) ^ n)⁻¹ * ((-1 : Kˣ) ^ n) := by rw [hd]
        _ = 1 := by simp
theorem lipschitzLinearRepresentation_detParity (x : lipschitzGroup Q) :
    lipschitzLinearRepresentationDetParity (Q := Q) x := by
  let s : Set (CliffordAlgebra Q)ˣ := ((↑) ⁻¹' Set.range (CliffordAlgebra.ι Q))
  let p : (g : (CliffordAlgebra Q)ˣ) → g ∈ Subgroup.closure s → Prop :=
    fun g hg =>
      lipschitzLinearRepresentationDetParity (Q := Q)
        ⟨g, by simpa [lipschitzGroup, s] using hg⟩
  have hx : ((x : lipschitzGroup Q) : (CliffordAlgebra Q)ˣ) ∈ Subgroup.closure s :=
    x.property
  exact Subgroup.closure_induction'' (s := s) (p := p)
    (fun g hg => by
      obtain ⟨a, ha⟩ := hg
      letI := g.invertible
      letI : Invertible (CliffordAlgebra.ι Q a) := by rwa [ha]
      letI : Invertible (Q a) := CliffordAlgebra.invertibleOfInvertibleι (Q := Q) a
      have hg' : g = cliffordIotaUnit (Q := Q) a := by
        apply Units.ext
        simpa [cliffordIotaUnit] using ha.symm
      dsimp only [p]
      convert lipschitzLinearRepresentationDetParity_cliffordIota (Q := Q) a using 1
      apply Subtype.ext
      exact hg')
    (fun g hg => by
      obtain ⟨a, ha⟩ := hg
      letI := g.invertible
      letI : Invertible (CliffordAlgebra.ι Q a) := by rwa [ha]
      letI : Invertible (Q a) := CliffordAlgebra.invertibleOfInvertibleι (Q := Q) a
      have hg' : g = cliffordIotaUnit (Q := Q) a := by
        apply Units.ext
        simpa [cliffordIotaUnit] using ha.symm
      dsimp only [p]
      convert lipschitzLinearRepresentationDetParity_inv_cliffordIota (Q := Q) a using 1
      apply Subtype.ext
      exact congrArg Inv.inv hg')
    (by
      left
      constructor
      · simp [lipschitzVal]
      · change LinearEquiv.det (lipschitzLinearRepresentation (Q := Q) (1 : lipschitzGroup Q)) = 1
        rw [(lipschitzLinearRepresentation (Q := Q)).map_one]
        simp)
    (fun g h hg hh hg' hh' => by
      simpa [p] using lipschitzLinearRepresentationDetParity_mul (Q := Q) hg' hh')
    hx
theorem spinLinearRepresentation_det_eq_one (x : spinGroup Q) :
    LinearEquiv.det (spinLinearRepresentation (Q := Q) x) = 1 := by
  let xL : lipschitzGroup Q :=
    ⟨spinGroup.toUnits x, spinGroup.units_mem_lipschitzGroup x.prop⟩
  rcases lipschitzLinearRepresentation_detParity (Q := Q) xL with h | h
  · simpa [xL, lipschitzLinearRepresentation_toUnits_spinGroup (Q := Q) x] using h.2
  · have hx_even : CliffordAlgebra.involute (Q := Q) (x : CliffordAlgebra Q) = x :=
      spinGroup.involute_eq x.prop
    have hx_odd : CliffordAlgebra.involute (Q := Q) (x : CliffordAlgebra Q) = -(x : CliffordAlgebra Q) :=
      h.1
    have hneg : (x : CliffordAlgebra Q) = -(x : CliffordAlgebra Q) := by
      calc
        (x : CliffordAlgebra Q) = CliffordAlgebra.involute (Q := Q) (x : CliffordAlgebra Q) := by
          simpa using hx_even.symm
        _ = -(x : CliffordAlgebra Q) := hx_odd
    have htwo : (2 : K) • (x : CliffordAlgebra Q) = 0 := by
      calc
        (2 : K) • (x : CliffordAlgebra Q) = (x : CliffordAlgebra Q) + x := by simp [two_smul]
        _ = (x : CliffordAlgebra Q) + (-(x : CliffordAlgebra Q)) := by
              exact congrArg (fun t : CliffordAlgebra Q => (x : CliffordAlgebra Q) + t) hneg
        _ = 0 := by simp
    have htwo_ne_zero : (2 : K) ≠ 0 := (isUnit_of_invertible (2 : K)).ne_zero
    have hx_zero : (x : CliffordAlgebra Q) = 0 := by
      exact (smul_eq_zero.mp htwo).resolve_left htwo_ne_zero
    exact False.elim ((Units.ne_zero (spinGroup.toUnits x)) (by simpa using hx_zero))
noncomputable def spinSpecialOrthogonalRepresentationFiniteDimensional :
    spinGroup Q →* Q.specialOrthogonalGroup :=
  spinSpecialOrthogonalRepresentation (Q := Q) (spinLinearRepresentation_det_eq_one (Q := Q))
@[simp]
theorem coe_spinSpecialOrthogonalRepresentationFiniteDimensional (x : spinGroup Q) :
    ↑(spinSpecialOrthogonalRepresentationFiniteDimensional (Q := Q) x) =
      spinIsometryRepresentation (Q := Q) x := rfl
@[simp]
theorem spinSpecialOrthogonalRepresentationFiniteDimensional_comp_subtype :
    (Q.specialOrthogonalGroup.subtype).comp
        (spinSpecialOrthogonalRepresentationFiniteDimensional (Q := Q)) =
      spinIsometryRepresentation (Q := Q) := by
  ext x
  rfl
omit [Invertible (2 : K)] [FiniteDimensional K V] in
@[simp]
theorem spinGroupToPinGroup_spinIotaPairOfQuadraticEqNegOne
    (a b : V) (ha : Q a = -1) (hb : Q b = -1) :
    spinGroupToPinGroup (Q := Q) (spinIotaPairOfQuadraticEqNegOne (Q := Q) a b ha hb) =
      pinIotaOfQuadraticEqNegOne (Q := Q) a ha * pinIotaOfQuadraticEqNegOne (Q := Q) b hb := by
  apply Subtype.ext
  rfl
omit [FiniteDimensional K V] in
theorem spinIsometryRepresentation_spinIotaPairOfQuadraticEqNegOne
    (a b : V) (ha : Q a = -1) (hb : Q b = -1) :
    spinIsometryRepresentation (Q := Q) (spinIotaPairOfQuadraticEqNegOne (Q := Q) a b ha hb) =
      pinIsometryRepresentation (Q := Q) (pinIotaOfQuadraticEqNegOne (Q := Q) a ha) *
        pinIsometryRepresentation (Q := Q) (pinIotaOfQuadraticEqNegOne (Q := Q) b hb) := by
  calc
    spinIsometryRepresentation (Q := Q) (spinIotaPairOfQuadraticEqNegOne (Q := Q) a b ha hb) =
        pinIsometryRepresentation (Q := Q)
          ((pinIotaOfQuadraticEqNegOne (Q := Q) a ha) *
            (pinIotaOfQuadraticEqNegOne (Q := Q) b hb)) := by
          ext m
          have hlin :
              pinLinearRepresentation (Q := Q)
                  ((pinIotaOfQuadraticEqNegOne (Q := Q) a ha) *
                    (pinIotaOfQuadraticEqNegOne (Q := Q) b hb)) =
                spinLinearRepresentation (Q := Q)
                  (spinIotaPairOfQuadraticEqNegOne (Q := Q) a b ha hb) := by
            calc
              pinLinearRepresentation (Q := Q)
                  ((pinIotaOfQuadraticEqNegOne (Q := Q) a ha) *
                    (pinIotaOfQuadraticEqNegOne (Q := Q) b hb)) =
                  pinLinearRepresentation (Q := Q)
                    (spinGroupToPinGroup (Q := Q)
                      (spinIotaPairOfQuadraticEqNegOne (Q := Q) a b ha hb)) := by
                        rw [spinGroupToPinGroup_spinIotaPairOfQuadraticEqNegOne (Q := Q)]
              _ = spinLinearRepresentation (Q := Q)
                    (spinIotaPairOfQuadraticEqNegOne (Q := Q) a b ha hb) := by
                      simpa using pinLinearRepresentation_spinGroupToPinGroup (Q := Q)
                        (spinIotaPairOfQuadraticEqNegOne (Q := Q) a b ha hb)
          exact congrArg (fun e : V ≃ₗ[K] V => e m) hlin.symm
    _ = pinIsometryRepresentation (Q := Q) (pinIotaOfQuadraticEqNegOne (Q := Q) a ha) *
          pinIsometryRepresentation (Q := Q) (pinIotaOfQuadraticEqNegOne (Q := Q) b hb) := by
          rw [(pinIsometryRepresentation (Q := Q)).map_mul]
noncomputable def spinSpecialOrthogonalPairGenerator
    (a b : V) (ha : Q a = -1) (hb : Q b = -1) : Q.specialOrthogonalGroup :=
  spinSpecialOrthogonalRepresentationFiniteDimensional (Q := Q)
    (spinIotaPairOfQuadraticEqNegOne (Q := Q) a b ha hb)
@[simp]
theorem coe_spinSpecialOrthogonalPairGenerator
    (a b : V) (ha : Q a = -1) (hb : Q b = -1) :
    ↑(spinSpecialOrthogonalPairGenerator (Q := Q) a b ha hb) =
      pinIsometryRepresentation (Q := Q) (pinIotaOfQuadraticEqNegOne (Q := Q) a ha) *
        pinIsometryRepresentation (Q := Q) (pinIotaOfQuadraticEqNegOne (Q := Q) b hb) := by
  simpa [spinSpecialOrthogonalPairGenerator] using
    spinIsometryRepresentation_spinIotaPairOfQuadraticEqNegOne (Q := Q) a b ha hb
def spinSpecialOrthogonalPairGeneratorSet : Set (Q.specialOrthogonalGroup) :=
  Set.range fun p : {ab : V × V // Q ab.1 = -1 ∧ Q ab.2 = -1} =>
    spinSpecialOrthogonalPairGenerator (Q := Q) p.1.1 p.1.2 p.2.1 p.2.2
section DualProd
variable {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
omit [Invertible (2 : K)] in
/-- Any linear automorphism of `W` induces a determinant-one isometry of the split hyperbolic form
`W* × W`. -/
theorem dualProdIsometry_det_eq_one (e : W ≃ₗ[K] W) :
    LinearEquiv.det
        ((QuadraticForm.dualProdIsometry (R := K) e).toLinearEquiv) = 1 := by
  apply Units.ext
  rw [LinearEquiv.coe_det, QuadraticForm.dualProdIsometry]
  rw [LinearEquiv.coe_prodCongr, LinearMap.det_prodMap]
  calc
    LinearMap.det ((e.dualMap.symm : Module.Dual K W →ₗ[K] Module.Dual K W)) *
        LinearMap.det (e : W →ₗ[K] W) =
      LinearMap.det ((e.dualMap.symm : Module.Dual K W →ₗ[K] Module.Dual K W)) *
        LinearMap.det (e.dualMap : Module.Dual K W →ₗ[K] Module.Dual K W) := by
          have hdet : LinearMap.det (e : W →ₗ[K] W) =
              LinearMap.det (e.dualMap : Module.Dual K W →ₗ[K] Module.Dual K W) := by
            simpa [LinearEquiv.dualMap] using (LinearMap.det_dualMap (e : W →ₗ[K] W)).symm
          rw [hdet]
    _ = 1 := LinearEquiv.det_symm_mul_det (e.dualMap)
omit [Invertible (2 : K)] in
/-- The split hyperbolic transport of a linear automorphism lies in the packaged special orthogonal
group. -/
theorem dualProdIsometry_mem_specialOrthogonalGroup (e : W ≃ₗ[K] W) :
    QuadraticForm.dualProdIsometry (R := K) e ∈
      (QuadraticForm.dualProd K W).specialOrthogonalGroup := by
  rw [QuadraticForm.mem_specialOrthogonalGroup_iff]
  exact dualProdIsometry_det_eq_one (K := K) e
omit [Invertible (2 : K)] in
/-- A linear automorphism of `W` gives a canonical element of the split special orthogonal group on
`W* × W`. -/
noncomputable def dualProdSpecialOrthogonalOfLinearEquiv (e : W ≃ₗ[K] W) :
    (QuadraticForm.dualProd K W).specialOrthogonalGroup :=
  ⟨QuadraticForm.dualProdIsometry (R := K) e,
    dualProdIsometry_mem_specialOrthogonalGroup (K := K) e⟩
omit [Invertible (2 : K)] in
@[simp]
theorem coe_dualProdSpecialOrthogonalOfLinearEquiv (e : W ≃ₗ[K] W) :
    ↑(dualProdSpecialOrthogonalOfLinearEquiv (K := K) e) =
      QuadraticForm.dualProdIsometry (R := K) e := rfl
omit [Invertible (2 : K)] in
/-- The split special-orthogonal transport acts by the inverse dual map on the dual coordinate and
by the original linear automorphism on the primal coordinate. -/
@[simp]
theorem dualProdSpecialOrthogonalOfLinearEquiv_apply (e : W ≃ₗ[K] W)
    (d : Module.Dual K W) (u : W) :
    (dualProdSpecialOrthogonalOfLinearEquiv (K := K) e).1 (d, u) =
      (e.dualMap.symm d, e u) := rfl
omit [Invertible (2 : K)] in
/-- The linear automorphism that scales the distinguished line `K ∙ w` by `t` and fixes
`ker f`, under the normalization `f w = 1`. -/
def lineScalingLinearEquiv (f : Module.Dual K W) (w : W) (hf : f w = 1) (t : Kˣ) :
    W ≃ₗ[K] W where
  toFun u := u + ((((t : K) - 1) * f u) : K) • w
  invFun u := u + ((((t : K)⁻¹ - 1) * f u) : K) • w
  map_add' u v := by
    simp [mul_add, add_smul, add_assoc, add_left_comm, add_comm]
  map_smul' c u := by
    simp [mul_assoc, smul_add, smul_smul, mul_left_comm, mul_comm]
  left_inv u := by
    have hfu :
        f (u + ((((t : K) - 1) * f u) : K) • w) = (t : K) * f u := by
      rw [map_add, map_smul]
      simp [hf]
      ring
    change
      u + ((((t : K) - 1) * f u) : K) • w +
          ((((t : K)⁻¹ - 1) * f (u + ((((t : K) - 1) * f u) : K) • w)) : K) • w = u
    rw [hfu, add_assoc, ← add_smul]
    have hcoef : (((t : K) - 1) * f u) + (((t : K)⁻¹ - 1) * ((t : K) * f u)) = 0 := by
      field_simp [t.ne_zero]
      ring
    rw [hcoef, zero_smul, add_zero]
  right_inv u := by
    have hfu :
        f (u + ((((t : K)⁻¹ - 1) * f u) : K) • w) = ((t : K)⁻¹) * f u := by
      rw [map_add, map_smul]
      simp [hf]
      ring
    change
      u + ((((t : K)⁻¹ - 1) * f u) : K) • w +
          ((((t : K) - 1) * f (u + ((((t : K)⁻¹ - 1) * f u) : K) • w)) : K) • w = u
    rw [hfu, add_assoc, ← add_smul]
    have hcoef : (((t : K)⁻¹ - 1) * f u) + (((t : K) - 1) * (((t : K)⁻¹) * f u)) = 0 := by
      field_simp [t.ne_zero]
      ring
    rw [hcoef, zero_smul, add_zero]
omit [Invertible (2 : K)] in
@[simp]
theorem lineScalingLinearEquiv_apply (f : Module.Dual K W) (w : W) (hf : f w = 1) (t : Kˣ)
    (u : W) :
    lineScalingLinearEquiv (f := f) (w := w) hf t u =
      u + ((((t : K) - 1) * f u) : K) • w := rfl
omit [Invertible (2 : K)] in
@[simp]
theorem lineScalingLinearEquiv_symm_apply (f : Module.Dual K W) (w : W) (hf : f w = 1) (t : Kˣ)
    (u : W) :
    (lineScalingLinearEquiv (f := f) (w := w) hf t).symm u =
      u + ((((t : K)⁻¹ - 1) * f u) : K) • w := rfl
omit [Invertible (2 : K)] in
/-- Transporting the line-scaling automorphism to the split special orthogonal group rescales the
primal line `K ∙ w` by `t` and the dual line `K ∙ f` by `t⁻¹`, fixing the complementary kernels. -/
@[simp]
theorem dualProdSpecialOrthogonalOfLinearEquiv_apply_lineScalingLinearEquiv
    (f : Module.Dual K W) (w : W) (hf : f w = 1) (t : Kˣ)
    (d : Module.Dual K W) (u : W) :
    (dualProdSpecialOrthogonalOfLinearEquiv (K := K)
        (lineScalingLinearEquiv (f := f) (w := w) hf t)).1 (d, u) =
      (d + ((((t : K)⁻¹ - 1) * d w) : K) • f,
        u + ((((t : K) - 1) * f u) : K) • w) := by
  rw [coe_dualProdSpecialOrthogonalOfLinearEquiv]
  change
      (((lineScalingLinearEquiv (f := f) (w := w) hf t).dualMap.symm d),
        lineScalingLinearEquiv (f := f) (w := w) hf t u) =
      (d + ((((t : K)⁻¹ - 1) * d w) : K) • f,
        u + ((((t : K) - 1) * f u) : K) • w)
  apply Prod.ext
  · apply LinearMap.ext
    intro x
    rw [show ((lineScalingLinearEquiv (f := f) (w := w) hf t).dualMap.symm d) x =
        d ((lineScalingLinearEquiv (f := f) (w := w) hf t).symm x) by rfl]
    rw [lineScalingLinearEquiv_symm_apply]
    simp [smul_eq_mul, mul_assoc, mul_left_comm, mul_comm]
  · rfl
omit [Invertible (2 : K)] in
/-- The determinant-one transport of `GL(W)` into `SO(W* × W)` is multiplicative. -/
noncomputable def dualProdSpecialOrthogonalOfLinearEquivHom :
    (W ≃ₗ[K] W) →* (QuadraticForm.dualProd K W).specialOrthogonalGroup where
  toFun e := dualProdSpecialOrthogonalOfLinearEquiv (K := K) e
  map_one' := by
    apply Subtype.ext
    rfl
  map_mul' e f := by
    apply Subtype.ext
    rfl
omit [Invertible (2 : K)] in
@[simp]
theorem dualProdSpecialOrthogonalOfLinearEquivHom_apply (e : W ≃ₗ[K] W) :
    dualProdSpecialOrthogonalOfLinearEquivHom (K := K) (W := W) e =
      dualProdSpecialOrthogonalOfLinearEquiv (K := K) e := rfl
omit [Invertible (2 : K)] in
/-- The split special-orthogonal transport remembers the underlying linear automorphism of `W`. -/
theorem dualProdSpecialOrthogonalOfLinearEquiv_injective :
    Function.Injective (dualProdSpecialOrthogonalOfLinearEquiv (K := K) (W := W)) := by
  intro e f h
  ext u
  have h' := congrArg
    (fun g : (QuadraticForm.dualProd K W).specialOrthogonalGroup =>
      Prod.snd (g.1 (0, u))) h
  exact h'
omit [Invertible (2 : K)] in
theorem dualProdSpecialOrthogonalOfLinearEquivHom_injective :
    Function.Injective (dualProdSpecialOrthogonalOfLinearEquivHom (K := K) (W := W)) :=
  dualProdSpecialOrthogonalOfLinearEquiv_injective (K := K) (W := W)
omit [Invertible (2 : K)] in
/-- The canonical `GL(W)` copy inside the split special orthogonal group of `W* × W`. -/
noncomputable def dualProdLeviSubgroup :
    Subgroup ((QuadraticForm.dualProd K W).specialOrthogonalGroup) :=
  (dualProdSpecialOrthogonalOfLinearEquivHom (K := K) (W := W)).range
omit [Invertible (2 : K)] in
/-- The split Levi subgroup is canonically isomorphic to `GL(W)`. -/
noncomputable def dualProdLeviSubgroupEquivLinearEquiv :
    (W ≃ₗ[K] W) ≃* dualProdLeviSubgroup (K := K) (W := W) :=
  MonoidHom.ofInjective
    (f := dualProdSpecialOrthogonalOfLinearEquivHom (K := K) (W := W))
    (dualProdSpecialOrthogonalOfLinearEquivHom_injective (K := K) (W := W))
omit [Invertible (2 : K)] in
@[simp]
theorem dualProdLeviSubgroupEquivLinearEquiv_apply (e : W ≃ₗ[K] W) :
    dualProdLeviSubgroupEquivLinearEquiv (K := K) (W := W) e =
      ⟨dualProdSpecialOrthogonalOfLinearEquiv (K := K) e, ⟨e, rfl⟩⟩ := by
  apply Subtype.ext
  exact MonoidHom.ofInjective_apply
    (f := dualProdSpecialOrthogonalOfLinearEquivHom (K := K) (W := W))
    (hf := dualProdSpecialOrthogonalOfLinearEquivHom_injective (K := K) (W := W))
    (x := e)
omit [Invertible (2 : K)] in
/-- The split special-orthogonal transport of a primal transvection has the expected block
coordinate formula on `W* × W`. -/
theorem dualProdSpecialOrthogonalOfLinearEquiv_apply_transvection
    (δ : Module.Dual K W) (w : W) (hδ : δ w = 0)
    (d : Module.Dual K W) (u : W) :
    let e : W ≃ₗ[K] W := LinearEquiv.transvection (f := -δ) (v := w) (by simpa using hδ)
    (dualProdSpecialOrthogonalOfLinearEquiv (K := K) e).1 (d, u) =
      (d + (d w : K) • δ, u - (δ u : K) • w) := by
  let e : W ≃ₗ[K] W := LinearEquiv.transvection (f := -δ) (v := w) (by simpa using hδ)
  apply Prod.ext
  · ext x
    change d (e.symm x) = (d + (d w : K) • δ) x
    have hsx : e.symm x = x + (δ x : K) • w := by
      apply e.injective
      simp [e, LinearMap.transvection.apply, hδ, mul_comm]
    rw [hsx]
    simp [mul_comm]
  · change e u = u - (δ u : K) • w
    simp [e, LinearMap.transvection.apply, sub_eq_add_neg]
noncomputable def dualProdTransvectionCliffordUnit
    (δ : Module.Dual K W) (w : W) (hδ : δ w = 0) :
    (CliffordAlgebra (QuadraticForm.dualProd K W))ˣ where
  val := 1 + CliffordAlgebra.ι (QuadraticForm.dualProd K W) (δ, 0) *
      CliffordAlgebra.ι (QuadraticForm.dualProd K W) (0, w)
  inv := 1 - CliffordAlgebra.ι (QuadraticForm.dualProd K W) (δ, 0) *
      CliffordAlgebra.ι (QuadraticForm.dualProd K W) (0, w)
  val_inv := by
    let Qd : QuadraticForm K (Module.Dual K W × W) := QuadraticForm.dualProd K W
    let a : Module.Dual K W × W := (δ, 0)
    let b : Module.Dual K W × W := (0, w)
    let n : CliffordAlgebra Qd := CliffordAlgebra.ι Qd a * CliffordAlgebra.ι Qd b
    have hbab : CliffordAlgebra.ι Qd b * CliffordAlgebra.ι Qd a * CliffordAlgebra.ι Qd b = 0 := by
      rw [CliffordAlgebra.ι_mul_ι_mul_ι]
      rw [show QuadraticMap.polar Qd b a = δ w by simp [QuadraticMap.polar, Qd, a, b]]
      rw [hδ]
      simp [Qd, a, b]
    have hnil : n * n = 0 := by
      calc
        n * n = CliffordAlgebra.ι Qd a *
            (CliffordAlgebra.ι Qd b * CliffordAlgebra.ι Qd a * CliffordAlgebra.ι Qd b) := by
              dsimp [n]
              simp [mul_assoc]
        _ = 0 := by rw [hbab]; simp
    have hnil_assoc :
        CliffordAlgebra.ι Qd a *
            (CliffordAlgebra.ι Qd b * (CliffordAlgebra.ι Qd a * CliffordAlgebra.ι Qd b)) = 0 := by
      simpa [n, mul_assoc] using hnil
    simpa [n, sub_eq_add_neg, add_mul, mul_add, mul_assoc, hnil_assoc,
      add_assoc, add_left_comm, add_comm]
  inv_val := by
    let Qd : QuadraticForm K (Module.Dual K W × W) := QuadraticForm.dualProd K W
    let a : Module.Dual K W × W := (δ, 0)
    let b : Module.Dual K W × W := (0, w)
    let n : CliffordAlgebra Qd := CliffordAlgebra.ι Qd a * CliffordAlgebra.ι Qd b
    have hbab : CliffordAlgebra.ι Qd b * CliffordAlgebra.ι Qd a * CliffordAlgebra.ι Qd b = 0 := by
      rw [CliffordAlgebra.ι_mul_ι_mul_ι]
      rw [show QuadraticMap.polar Qd b a = δ w by simp [QuadraticMap.polar, Qd, a, b]]
      rw [hδ]
      simp [Qd, a, b]
    have hnil : n * n = 0 := by
      calc
        n * n = CliffordAlgebra.ι Qd a *
            (CliffordAlgebra.ι Qd b * CliffordAlgebra.ι Qd a * CliffordAlgebra.ι Qd b) := by
              dsimp [n]
              simp [mul_assoc]
        _ = 0 := by rw [hbab]; simp
    have hnil_assoc :
        CliffordAlgebra.ι Qd a *
            (CliffordAlgebra.ι Qd b * (CliffordAlgebra.ι Qd a * CliffordAlgebra.ι Qd b)) = 0 := by
      simpa [n, mul_assoc] using hnil
    simpa [n, sub_eq_add_neg, add_mul, mul_add, mul_assoc, hnil_assoc,
      add_assoc, add_left_comm, add_comm]
omit [Invertible (2 : K)] in
@[simp]
theorem coe_dualProdTransvectionCliffordUnit
    (δ : Module.Dual K W) (w : W) (hδ : δ w = 0) :
    ((dualProdTransvectionCliffordUnit (K := K) (W := W) δ w hδ :
        (CliffordAlgebra (QuadraticForm.dualProd K W))ˣ) :
      CliffordAlgebra (QuadraticForm.dualProd K W)) =
      1 + CliffordAlgebra.ι (QuadraticForm.dualProd K W) (δ, 0) *
        CliffordAlgebra.ι (QuadraticForm.dualProd K W) (0, w) := rfl
omit [Invertible (2 : K)] in
@[simp]
theorem coe_inv_dualProdTransvectionCliffordUnit
    (δ : Module.Dual K W) (w : W) (hδ : δ w = 0) :
    (((dualProdTransvectionCliffordUnit (K := K) (W := W) δ w hδ)⁻¹ :
        (CliffordAlgebra (QuadraticForm.dualProd K W))ˣ) :
      CliffordAlgebra (QuadraticForm.dualProd K W)) =
      1 - CliffordAlgebra.ι (QuadraticForm.dualProd K W) (δ, 0) *
        CliffordAlgebra.ι (QuadraticForm.dualProd K W) (0, w) := rfl
omit [Invertible (2 : K)] in
@[simp]
theorem dualProdTransvectionCliffordUnit_inv_eq
    (δ : Module.Dual K W) (w : W) (hδ : δ w = 0) :
    (dualProdTransvectionCliffordUnit (K := K) (W := W) δ w hδ)⁻¹ =
      dualProdTransvectionCliffordUnit (K := K) (W := W) (-δ) w (by simpa using hδ) := by
  ext
  change 1 -
      CliffordAlgebra.ι (QuadraticForm.dualProd K W) (δ, 0) *
        CliffordAlgebra.ι (QuadraticForm.dualProd K W) (0, w) =
    1 + CliffordAlgebra.ι (QuadraticForm.dualProd K W) (-δ, 0) *
      CliffordAlgebra.ι (QuadraticForm.dualProd K W) (0, w)
  have hneg :
      CliffordAlgebra.ι (QuadraticForm.dualProd K W) (-δ, 0) *
          CliffordAlgebra.ι (QuadraticForm.dualProd K W) (0, w) =
        -(CliffordAlgebra.ι (QuadraticForm.dualProd K W) (δ, 0) *
          CliffordAlgebra.ι (QuadraticForm.dualProd K W) (0, w)) := by
    have hpair : ((-δ, 0) : Module.Dual K W × W) = -(δ, 0) := by
      ext <;> simp
    rw [hpair, map_neg]
    simp [neg_mul]
  rw [hneg]
  simp [sub_eq_add_neg]
omit [Invertible (2 : K)] in
@[simp]
theorem star_coe_dualProdTransvectionCliffordUnit
    (δ : Module.Dual K W) (w : W) (hδ : δ w = 0) :
    star (((dualProdTransvectionCliffordUnit (K := K) (W := W) δ w hδ :
        (CliffordAlgebra (QuadraticForm.dualProd K W))ˣ) :
      CliffordAlgebra (QuadraticForm.dualProd K W))) =
      (((dualProdTransvectionCliffordUnit (K := K) (W := W) δ w hδ)⁻¹ :
          (CliffordAlgebra (QuadraticForm.dualProd K W))ˣ) :
        CliffordAlgebra (QuadraticForm.dualProd K W)) := by
  let Qd : QuadraticForm K (Module.Dual K W × W) := QuadraticForm.dualProd K W
  let a : Module.Dual K W × W := (δ, 0)
  let b : Module.Dual K W × W := (0, w)
  rw [coe_dualProdTransvectionCliffordUnit, coe_inv_dualProdTransvectionCliffordUnit]
  change star (1 + CliffordAlgebra.ι Qd a * CliffordAlgebra.ι Qd b) =
      1 - CliffordAlgebra.ι Qd a * CliffordAlgebra.ι Qd b
  simp [CliffordAlgebra.star_ι]
  rw [CliffordAlgebra.ι_mul_ι_comm (Q := Qd) b a]
  rw [show QuadraticMap.polar Qd b a = δ w by simp [QuadraticMap.polar, Qd, a, b]]
  rw [hδ]
  simpa [sub_eq_add_neg]
omit [Invertible (2 : K)] in
/-- The explicit transvection unit is unitary: its Clifford star is its inverse. -/
theorem dualProdTransvectionCliffordUnit_mem_unitary
    (δ : Module.Dual K W) (w : W) (hδ : δ w = 0) :
    (((dualProdTransvectionCliffordUnit (K := K) (W := W) δ w hδ :
        (CliffordAlgebra (QuadraticForm.dualProd K W))ˣ) :
      CliffordAlgebra (QuadraticForm.dualProd K W))) ∈
        unitary (CliffordAlgebra (QuadraticForm.dualProd K W)) := by
  let x : CliffordAlgebra (QuadraticForm.dualProd K W) :=
    ((dualProdTransvectionCliffordUnit (K := K) (W := W) δ w hδ :
        (CliffordAlgebra (QuadraticForm.dualProd K W))ˣ) :
      CliffordAlgebra (QuadraticForm.dualProd K W))
  have hx : IsUnit x := (dualProdTransvectionCliffordUnit (K := K) (W := W) δ w hδ).isUnit
  rw [hx.mem_unitary_iff_star_mul_self]
  rw [show x =
      (((dualProdTransvectionCliffordUnit (K := K) (W := W) δ w hδ :
          (CliffordAlgebra (QuadraticForm.dualProd K W))ˣ) :
        CliffordAlgebra (QuadraticForm.dualProd K W))) by rfl]
  rw [star_coe_dualProdTransvectionCliffordUnit]
  simpa using
    (dualProdTransvectionCliffordUnit (K := K) (W := W) δ w hδ).inv_val
omit [Invertible (2 : K)] in
/-- The explicit transvection unit lies in the even Clifford subalgebra. -/
theorem dualProdTransvectionCliffordUnit_mem_even
    (δ : Module.Dual K W) (w : W) (hδ : δ w = 0) :
    (((dualProdTransvectionCliffordUnit (K := K) (W := W) δ w hδ :
        (CliffordAlgebra (QuadraticForm.dualProd K W))ˣ) :
      CliffordAlgebra (QuadraticForm.dualProd K W))) ∈
        CliffordAlgebra.even (QuadraticForm.dualProd K W) := by
  refine (CliffordAlgebra.even (QuadraticForm.dualProd K W)).add_mem ?_ ?_
  · exact (CliffordAlgebra.even (QuadraticForm.dualProd K W)).one_mem
  · change CliffordAlgebra.ι (QuadraticForm.dualProd K W) (δ, 0) *
        CliffordAlgebra.ι (QuadraticForm.dualProd K W) (0, w) ∈
          Subalgebra.toSubmodule (CliffordAlgebra.even (QuadraticForm.dualProd K W))
    simpa [CliffordAlgebra.even_toSubmodule] using
      (CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero
        (QuadraticForm.dualProd K W) (δ, 0) (0, w))
section BasisScaling
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [Invertible (2 : K)] in
/-- The basis transvection attached to a matrix transvection structure. It sends the distinguished
basis line `b t.j` to itself plus `t.c` times `b t.i`, fixing the remaining basis lines. -/
noncomputable def basisTransvectionLinearEquiv
    (b : Module.Basis ι K W) (t : Matrix.TransvectionStruct ι K) : W ≃ₗ[K] W :=
  LinearEquiv.transvection (f := (t.c : K) • b.coord t.j) (v := b t.i) (by
    simp [Module.Basis.coord_apply, t.hij])
omit [Invertible (2 : K)] in
@[simp] theorem basisTransvectionLinearEquiv_toMatrix
    (b : Module.Basis ι K W) (t : Matrix.TransvectionStruct ι K) :
    LinearMap.toMatrix b b
        ((basisTransvectionLinearEquiv (K := K) (W := W) b t : W ≃ₗ[K] W) : W →ₗ[K] W) =
      t.toMatrix := by
  ext i j
  rw [LinearMap.toMatrix_apply, Matrix.TransvectionStruct.toMatrix, Matrix.transvection]
  by_cases hij : i = t.i
  · subst hij
    by_cases hjj : j = t.j
    · subst hjj
      simp [basisTransvectionLinearEquiv, LinearMap.transvection.apply, Module.Basis.coord_apply,
        t.hij]
    · by_cases hji : j = t.i
      · subst hji
        have hneq : t.j ≠ t.i := by
          intro h
          exact t.hij h.symm
        simpa [basisTransvectionLinearEquiv, LinearMap.transvection.apply,
          Module.Basis.coord_apply, Matrix.single_apply, Finsupp.single_apply, hneq, t.hij]
      · simpa [basisTransvectionLinearEquiv, LinearMap.transvection.apply,
          Module.Basis.coord_apply, Matrix.one_apply, Matrix.single_apply, Finsupp.single_apply,
          hjj, hji, eq_comm]
  · by_cases hjj : j = t.j
    · subst hjj
      simpa [basisTransvectionLinearEquiv, LinearMap.transvection.apply,
        Module.Basis.coord_apply, Matrix.one_apply, Matrix.single_apply, Finsupp.single_apply,
        hij, eq_comm]
    · simpa [basisTransvectionLinearEquiv, LinearMap.transvection.apply,
        Module.Basis.coord_apply, Matrix.one_apply, Matrix.single_apply, Finsupp.single_apply,
        hij, hjj, eq_comm]
omit [Invertible (2 : K)] in
@[simp] theorem dualProdSpecialOrthogonalOfLinearEquiv_apply_basisTransvectionLinearEquiv
    (b : Module.Basis ι K W) (t : Matrix.TransvectionStruct ι K)
    (d : Module.Dual K W) (u : W) :
    (dualProdSpecialOrthogonalOfLinearEquiv (K := K)
        (basisTransvectionLinearEquiv (K := K) (W := W) b t)).1 (d, u) =
      (d - (d (b t.i) : K) • ((t.c : K) • b.coord t.j),
        u + (((t.c : K) • b.coord t.j) u : K) • b t.i) := by
  simpa [basisTransvectionLinearEquiv, sub_eq_add_neg] using
    (dualProdSpecialOrthogonalOfLinearEquiv_apply_transvection (K := K) (W := W)
      (δ := -((t.c : K) • b.coord t.j)) (w := b t.i) (by
        simp [Module.Basis.coord_apply, t.hij]) d u)
omit [Invertible (2 : K)] in
/-- The explicit Clifford unit candidate attached to a basis transvection. Its conjugation realizes
the transported basis transvection on `W* × W`. -/
noncomputable def basisTransvectionCliffordUnit
    (b : Module.Basis ι K W) (t : Matrix.TransvectionStruct ι K) :
    (CliffordAlgebra (QuadraticForm.dualProd K W))ˣ :=
  dualProdTransvectionCliffordUnit (K := K) (W := W) (-((t.c : K) • b.coord t.j)) (b t.i) (by
    simp [Module.Basis.coord_apply, t.hij])
omit [Invertible (2 : K)] in
@[simp] theorem coe_basisTransvectionCliffordUnit
    (b : Module.Basis ι K W) (t : Matrix.TransvectionStruct ι K) :
    ((basisTransvectionCliffordUnit (K := K) (W := W) b t :
        (CliffordAlgebra (QuadraticForm.dualProd K W))ˣ) :
      CliffordAlgebra (QuadraticForm.dualProd K W)) =
      1 - CliffordAlgebra.ι (QuadraticForm.dualProd K W) (((t.c : K) • b.coord t.j), 0) *
        CliffordAlgebra.ι (QuadraticForm.dualProd K W) (0, b t.i) := by
  rw [basisTransvectionCliffordUnit, coe_dualProdTransvectionCliffordUnit]
  have hpair :
      ((-((t.c : K) • b.coord t.j), 0) : Module.Dual K W × W) =
        -((((t.c : K) • b.coord t.j), 0) : Module.Dual K W × W) := by
    ext <;> simp
  rw [hpair, map_neg]
  simp [sub_eq_add_neg, neg_mul]
noncomputable def basisScalingLinearEquiv (b : Module.Basis ι K W) (t : ι → Kˣ) : W ≃ₗ[K] W :=
  ((b.equivFun).trans (LinearEquiv.piCongrRight fun i => LinearEquiv.smulOfUnit (t i))).trans
    b.equivFun.symm
omit [Invertible (2 : K)] in
@[simp] theorem basisScalingLinearEquiv_apply_basis
    (b : Module.Basis ι K W) (t : ι → Kˣ) (i : ι) :
    basisScalingLinearEquiv (K := K) (W := W) b t (b i) = (t i : K) • b i := by
  classical
  change b.equivFun.symm
      ((LinearEquiv.piCongrRight fun j => LinearEquiv.smulOfUnit (t j)) (b.equivFun (b i))) =
    (t i : K) • b i
  rw [Module.Basis.equivFun_symm_apply]
  rw [Finset.sum_eq_single i]
  · simpa [LinearEquiv.smulOfUnit, Units.smul_def]
  · intro j hj hji
    simp [Finsupp.single_apply, hji, LinearEquiv.smulOfUnit, Units.smul_def]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim
omit [Invertible (2 : K)] in
@[simp] theorem basisScalingLinearEquiv_toMatrix
    (b : Module.Basis ι K W) (t : ι → Kˣ) :
    LinearMap.toMatrix b b
        ((basisScalingLinearEquiv (K := K) (W := W) b t : W ≃ₗ[K] W) : W →ₗ[K] W) =
      Matrix.diagonal fun i => (t i : K) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simpa [LinearMap.toMatrix_apply, Matrix.diagonal, Finsupp.single_apply, eq_comm] using
      congrArg (fun x => b.coord j x)
        (basisScalingLinearEquiv_apply_basis (K := K) (W := W) (b := b) (t := t) (i := j))
  · simpa [LinearMap.toMatrix_apply, Matrix.diagonal, Finsupp.single_apply, hij, eq_comm] using
      congrArg (fun x => b.coord i x)
        (basisScalingLinearEquiv_apply_basis (K := K) (W := W) (b := b) (t := t) (i := j))
omit [Invertible (2 : K)] in
@[simp] theorem basisScalingLinearEquiv_det
    (b : Module.Basis ι K W) (t : ι → Kˣ) :
    LinearEquiv.det (basisScalingLinearEquiv (K := K) (W := W) b t) = ∏ i, t i := by
  apply Units.ext
  calc
    (LinearEquiv.det (basisScalingLinearEquiv (K := K) (W := W) b t) : K) =
        LinearMap.det
          ((basisScalingLinearEquiv (K := K) (W := W) b t : W ≃ₗ[K] W) : W →ₗ[K] W) := by
          simp [LinearEquiv.coe_det]
    _ = Matrix.det
          (LinearMap.toMatrix b b
            ((basisScalingLinearEquiv (K := K) (W := W) b t : W ≃ₗ[K] W) : W →ₗ[K] W)) := by
          rw [LinearMap.det_toMatrix]
    _ = Matrix.det (Matrix.diagonal fun i => (t i : K)) := by
          rw [basisScalingLinearEquiv_toMatrix]
    _ = ∏ i, (t i : K) := by
          rw [Matrix.det_diagonal]
    _ = ((∏ i, t i : Kˣ) : K) := by
          simp
omit [Invertible (2 : K)] in
@[simp] theorem basisScalingLinearEquiv_det_update
    (b : Module.Basis ι K W) (i : ι) (a : Kˣ) :
    LinearEquiv.det
        (basisScalingLinearEquiv (K := K) (W := W) b (Function.update (1 : ι → Kˣ) i a)) =
      a := by
  rw [basisScalingLinearEquiv_det]
  apply Units.ext
  rw [Fintype.prod_eq_single i]
  · simp
  · intro j hji
    simp [Function.update, hji]
omit [Invertible (2 : K)] in
@[simp] theorem list_prod_basisTransvectionLinearEquiv_toMatrix
    (b : Module.Basis ι K W) (L : List (Matrix.TransvectionStruct ι K)) :
    LinearMap.toMatrix b b
        (((L.map (basisTransvectionLinearEquiv (K := K) (W := W) b)).prod : W ≃ₗ[K] W) :
          W →ₗ[K] W) =
      (L.map Matrix.TransvectionStruct.toMatrix).prod := by
  induction L with
  | nil => simp
  | cons t L IH =>
      simp [LinearMap.toMatrix_mul, IH]
omit [Invertible (2 : K)] in
@[simp] theorem basisScalingLinearEquiv_one
    (b : Module.Basis ι K W) :
    basisScalingLinearEquiv (K := K) (W := W) b (1 : ι → Kˣ) = 1 := by
  apply b.ext'
  intro i
  rw [basisScalingLinearEquiv_apply_basis]
  simp
omit [Invertible (2 : K)] in
@[simp] theorem basisScalingLinearEquiv_mul
    (b : Module.Basis ι K W) (t s : ι → Kˣ) :
    basisScalingLinearEquiv (K := K) (W := W) b (t * s) =
      basisScalingLinearEquiv (K := K) (W := W) b t *
        basisScalingLinearEquiv (K := K) (W := W) b s := by
  apply b.ext'
  intro i
  rw [LinearEquiv.mul_apply, basisScalingLinearEquiv_apply_basis, basisScalingLinearEquiv_apply_basis]
  rw [map_smul, basisScalingLinearEquiv_apply_basis]
  simpa [Pi.mul_apply, smul_smul] using
    congrArg (fun c : K => c • b i) (mul_comm (t i : K) (s i : K))
omit [Invertible (2 : K)] in
noncomputable def basisScalingLinearEquivHom
    (b : Module.Basis ι K W) :
    (ι → Kˣ) →* (W ≃ₗ[K] W) where
  toFun t := basisScalingLinearEquiv (K := K) (W := W) b t
  map_one' := basisScalingLinearEquiv_one (K := K) (W := W) b
  map_mul' t s := basisScalingLinearEquiv_mul (K := K) (W := W) b t s
omit [Invertible (2 : K)] in
theorem basisScalingLinearEquiv_two_update_pairwise
    (b : Module.Basis ι K W) (i : ι) (t : ι → Kˣ) :
    (Finset.univ.erase i : Set ι).Pairwise fun j k =>
      Commute
        (basisScalingLinearEquiv (K := K) (W := W) b
          (Function.update (Function.update (1 : ι → Kˣ) j (t j)) i (t j)⁻¹))
        (basisScalingLinearEquiv (K := K) (W := W) b
          (Function.update (Function.update (1 : ι → Kˣ) k (t k)) i (t k)⁻¹)) := by
  intro j hj k hk hjk
  exact
    (Commute.all
      (Function.update (Function.update (1 : ι → Kˣ) j (t j)) i (t j)⁻¹)
      (Function.update (Function.update (1 : ι → Kˣ) k (t k)) i (t k)⁻¹)).map
      (basisScalingLinearEquivHom (K := K) (W := W) b)
end BasisScaling
end DualProd
end Field
section DualProdLine
variable {K : Type*} [Field K] [Invertible (2 : K)]
omit [Invertible (2 : K)] in
theorem dualMap_eq_smul_id (d : Module.Dual K K) :
    d = (d 1) • (LinearMap.id : Module.Dual K K) := by
  apply LinearMap.ext
  intro y
  calc
    d y = d (y • (1 : K)) := by simp
    _ = y • d 1 := by rw [d.map_smul]
    _ = d 1 * y := by simp [smul_eq_mul, mul_comm]
omit [Invertible (2 : K)] in
noncomputable def dualLineCoordEquiv : Module.Dual K K ≃ₗ[K] K where
  toFun d := d 1
  invFun a := a • (LinearMap.id : Module.Dual K K)
  left_inv d := by
    simpa using (dualMap_eq_smul_id (K := K) d).symm
  right_inv a := by
    simp
  map_add' d e := by
    simp
  map_smul' a d := by
    simp [smul_eq_mul, mul_comm]
omit [Invertible (2 : K)] in
noncomputable def dualProdLineCoordEquiv :
    (Module.Dual K K × K) ≃ₗ[K] (K × K) :=
  LinearEquiv.prodCongr (dualLineCoordEquiv (K := K)) (LinearEquiv.refl K K)
theorem dualProdSpecialOrthogonalOfLinearEquiv_apply_smulOfUnit
    (a : Kˣ) (d : Module.Dual K K) (u : K) :
    (dualProdSpecialOrthogonalOfLinearEquiv (K := K) (W := K) (LinearEquiv.smulOfUnit a)).1 (d, u) =
      (((a : K)⁻¹) • d, (a : K) * u) := by
  rw [coe_dualProdSpecialOrthogonalOfLinearEquiv]
  change (((LinearEquiv.smulOfUnit a).dualMap.symm d), (LinearEquiv.smulOfUnit a u)) =
    (((a : K)⁻¹) • d, (a : K) * u)
  apply Prod.ext
  · apply LinearMap.ext
    intro y
    rw [show ((LinearEquiv.smulOfUnit a).dualMap.symm d) y = d ((↑a)⁻¹ * y) by
      simp [LinearEquiv.smulOfUnit, Units.smul_def, Units.val_inv_eq_inv_val]]
    rw [show ((((a : K)⁻¹) • d) y) = (↑a)⁻¹ * d y by
      simp [smul_eq_mul]]
    simpa [smul_eq_mul] using d.map_smul ((↑a)⁻¹) y
  · rfl
noncomputable def dualProdLineScalingHom :
    Kˣ →* (QuadraticForm.dualProd K K).specialOrthogonalGroup where
  toFun t :=
    dualProdSpecialOrthogonalOfLinearEquiv (K := K) (W := K) (LinearEquiv.smulOfUnit t)
  map_one' := by
    apply Subtype.ext
    apply DFunLike.ext
    intro x
    rcases x with ⟨d, u⟩
    rw [dualProdSpecialOrthogonalOfLinearEquiv_apply_smulOfUnit (K := K) (a := 1) (d := d) (u := u)]
    simp
  map_mul' t s := by
    apply Subtype.ext
    apply DFunLike.ext
    intro x
    rcases x with ⟨d, u⟩
    change (dualProdSpecialOrthogonalOfLinearEquiv (K := K) (W := K)
        (LinearEquiv.smulOfUnit (t * s))).1 (d, u) =
      ((dualProdSpecialOrthogonalOfLinearEquiv (K := K) (W := K) (LinearEquiv.smulOfUnit t)).1 *
        (dualProdSpecialOrthogonalOfLinearEquiv (K := K) (W := K) (LinearEquiv.smulOfUnit s)).1)
        (d, u)
    rw [QuadraticMap.IsometryEquiv.mul_apply]
    rw [dualProdSpecialOrthogonalOfLinearEquiv_apply_smulOfUnit (K := K) (a := s) (d := d) (u := u)]
    rw [dualProdSpecialOrthogonalOfLinearEquiv_apply_smulOfUnit (K := K) (a := t)
      (d := ((↑s : K)⁻¹) • d) (u := (s : K) * u)]
    rw [dualProdSpecialOrthogonalOfLinearEquiv_apply_smulOfUnit (K := K) (a := t * s)
      (d := d) (u := u)]
    apply Prod.ext
    · apply LinearMap.ext
      intro y
      simp [smul_eq_mul, mul_assoc, mul_comm, mul_left_comm]
    · simp [mul_assoc, mul_comm, mul_left_comm]
noncomputable def dualProdLineSquareScalingSubgroup :
    Subgroup ((QuadraticForm.dualProd K K).specialOrthogonalGroup) :=
  MonoidHom.range ((dualProdLineScalingHom (K := K)).comp (powMonoidHom (α := Kˣ) 2))
end DualProdLine
omit [Invertible (2 : R)] in
/-- If the quadratic form represents `-1`, then the scalar `-1` lies in the spin group. -/
theorem neg_one_mem_spinGroup_of_quadratic_eq_neg_one (m : M) (hq : Q m = -1) :
    (-1 : CliffordAlgebra Q) ∈ spinGroup Q := by
  rw [spinGroup.mem_iff]
  constructor
  · have hm : CliffordAlgebra.ι Q m ∈ pinGroup Q :=
      iota_mem_pinGroup_of_quadratic_eq_neg_one (Q := Q) m hq
    have hmul : CliffordAlgebra.ι Q m * CliffordAlgebra.ι Q m ∈ pinGroup Q :=
      (pinGroup Q).mul_mem hm hm
    simpa using (show algebraMap R (CliffordAlgebra Q) (-1) ∈ pinGroup Q by
      rw [← hq, ← CliffordAlgebra.ι_sq_scalar]
      exact hmul)
  · convert (CliffordAlgebra.even Q).algebraMap_mem (-1 : R) using 1
    · simp
omit [Invertible (2 : R)] in
/-- If `a` is isotropic and orthogonal to a norm-`-1` vector `c`, then
`1 + ι(a)ι(c)` is already a spin element. Algebraically it is
`-(ι(c-a)ι(c))`, a product of two norm-`-1` vector factors up to the scalar
spin element `-1`. -/
theorem one_add_iota_mul_iota_mem_spinGroup_of_isotropic_ortho_norm_neg_one
    (a c : M) (ha : Q a = 0) (hc : Q c = -1)
    (hac : QuadraticMap.polar Q a c = 0) :
    (1 + CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q c : CliffordAlgebra Q) ∈
      spinGroup Q := by
  have hcsub : Q (c - a) = -1 := by
    have hca : QuadraticMap.polar Q c a = 0 := by
      rw [QuadraticMap.polar_comm]
      exact hac
    rw [sub_eq_add_neg]
    rw [QuadraticMap.map_add Q c (-a)]
    rw [QuadraticMap.map_neg]
    rw [QuadraticMap.polar_neg_right]
    simp [hc, ha, hca]
  have hspinPair :
      (CliffordAlgebra.ι Q (c - a) * CliffordAlgebra.ι Q c : CliffordAlgebra Q) ∈
        spinGroup Q := by
    exact (spinIotaPairOfQuadraticEqNegOne (Q := Q) (c - a) c hcsub hc).prop
  have hneg : (-1 : CliffordAlgebra Q) ∈ spinGroup Q :=
    neg_one_mem_spinGroup_of_quadratic_eq_neg_one (Q := Q) c hc
  have hprod :
      (-1 : CliffordAlgebra Q) *
          (CliffordAlgebra.ι Q (c - a) * CliffordAlgebra.ι Q c) ∈ spinGroup Q := by
    exact (spinGroup Q).mul_mem hneg hspinPair
  convert hprod using 1
  rw [map_sub, sub_mul, CliffordAlgebra.ι_sq_scalar]
  simp [hc, sub_eq_add_neg, add_comm]
theorem commutator_square_zero {A : Type*} [Ring A] (x y : A)
    (hx : x * x = 0) (hy : y * y = 0)
    (hxyx : x * y * x = 0) (hyxy : y * x * y = 0) :
    (1 + x) * (1 + y) * (1 - x) * (1 - y) = 1 + (x * y - y * x) := by
  simp [sub_eq_add_neg, mul_add, add_mul, hx, hy, hxyx, hyxy, mul_assoc]
  abel
theorem one_add_iota_mul_iota_mem_spinGroup_of_common_orthogonal_norm_neg_one
    {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (Q : QuadraticForm K M) [Invertible (2 : K)]
    (a b c : M) (ha : Q a = 0) (hb : Q b = 0) (hc : Q c = -1)
    (hab : QuadraticMap.polar Q a b = 0)
    (hac : QuadraticMap.polar Q a c = 0)
    (hbc : QuadraticMap.polar Q b c = 0) :
    (1 + CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b : CliffordAlgebra Q) ∈
      spinGroup Q := by
  let A : CliffordAlgebra Q := CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q c
  let B : CliffordAlgebra Q := ((2 : K)⁻¹) •
    (CliffordAlgebra.ι Q b * CliffordAlgebra.ι Q c)
  have hrootA : (1 + A : CliffordAlgebra Q) ∈ spinGroup Q := by
    dsimp [A]
    exact one_add_iota_mul_iota_mem_spinGroup_of_isotropic_ortho_norm_neg_one
      (Q := Q) a c ha hc hac
  have hrootB : (1 + B : CliffordAlgebra Q) ∈ spinGroup Q := by
    dsimp [B]
    simpa [map_smul, Algebra.smul_def, mul_assoc] using
      one_add_iota_mul_iota_mem_spinGroup_of_isotropic_ortho_norm_neg_one
        (Q := Q) (((2 : K)⁻¹) • b) c
        (by simp [QuadraticMap.map_smul, hb]) hc
        (by simp [QuadraticMap.polar_smul_left, hbc])
  have hrootAneg : (1 - A : CliffordAlgebra Q) ∈ spinGroup Q := by
    dsimp [A]
    simpa [sub_eq_add_neg, map_neg, neg_mul] using
      one_add_iota_mul_iota_mem_spinGroup_of_isotropic_ortho_norm_neg_one
        (Q := Q) (-a) c (by simp [QuadraticMap.map_neg, ha]) hc
        (by simp [QuadraticMap.polar_neg_left, hac])
  have hrootBneg : (1 - B : CliffordAlgebra Q) ∈ spinGroup Q := by
    dsimp [B]
    simpa [sub_eq_add_neg, map_smul, Algebra.smul_def, mul_assoc] using
      one_add_iota_mul_iota_mem_spinGroup_of_isotropic_ortho_norm_neg_one
        (Q := Q) (-(((2 : K)⁻¹) • b)) c
        (by simp [QuadraticMap.map_neg, QuadraticMap.map_smul, hb]) hc
        (by simp [QuadraticMap.polar_neg_left, QuadraticMap.polar_smul_left, hbc])
  have hprod :
      ((1 + A) * (1 + B) * (1 - A) * (1 - B) : CliffordAlgebra Q) ∈ spinGroup Q := by
    exact (spinGroup Q).mul_mem
      ((spinGroup Q).mul_mem ((spinGroup Q).mul_mem hrootA hrootB) hrootAneg) hrootBneg
  have hA2 : A * A = 0 := by
    dsimp [A]
    calc
      (CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q c) *
          (CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q c) =
          CliffordAlgebra.ι Q a *
            ((CliffordAlgebra.ι Q c * CliffordAlgebra.ι Q a) * CliffordAlgebra.ι Q c) := by
            simp only [mul_assoc]
      _ = CliffordAlgebra.ι Q a *
            ((-CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q c) * CliffordAlgebra.ι Q c) := by
            rw [CliffordAlgebra.ι_mul_ι_comm (Q := Q) c a]
            rw [show QuadraticMap.polar Q c a = 0 by
              simpa [QuadraticMap.polar_comm] using hac]
            simp
      _ = -((CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q a) *
            (CliffordAlgebra.ι Q c * CliffordAlgebra.ι Q c)) := by
            simp only [mul_assoc, neg_mul, mul_neg]
      _ = 0 := by
            rw [CliffordAlgebra.ι_sq_scalar (Q := Q) a]
            simp [ha]
  have hBcore2 :
      (CliffordAlgebra.ι Q b * CliffordAlgebra.ι Q c) *
          (CliffordAlgebra.ι Q b * CliffordAlgebra.ι Q c) = 0 := by
    calc
      (CliffordAlgebra.ι Q b * CliffordAlgebra.ι Q c) *
          (CliffordAlgebra.ι Q b * CliffordAlgebra.ι Q c) =
          CliffordAlgebra.ι Q b *
            ((CliffordAlgebra.ι Q c * CliffordAlgebra.ι Q b) * CliffordAlgebra.ι Q c) := by
            simp only [mul_assoc]
      _ = CliffordAlgebra.ι Q b *
            ((-CliffordAlgebra.ι Q b * CliffordAlgebra.ι Q c) * CliffordAlgebra.ι Q c) := by
            rw [CliffordAlgebra.ι_mul_ι_comm (Q := Q) c b]
            rw [show QuadraticMap.polar Q c b = 0 by
              simpa [QuadraticMap.polar_comm] using hbc]
            simp
      _ = -((CliffordAlgebra.ι Q b * CliffordAlgebra.ι Q b) *
            (CliffordAlgebra.ι Q c * CliffordAlgebra.ι Q c)) := by
            simp only [mul_assoc, neg_mul, mul_neg]
      _ = 0 := by
            rw [CliffordAlgebra.ι_sq_scalar (Q := Q) b]
            simp [hb]
  have hB2 : B * B = 0 := by
    dsimp [B]
    simp [hBcore2]
  have hAB :
      A * B = ((2 : K)⁻¹) • (CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b) := by
    dsimp [A, B]
    rw [mul_smul_comm]
    congr 1
    calc
      (CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q c) *
          (CliffordAlgebra.ι Q b * CliffordAlgebra.ι Q c) =
        CliffordAlgebra.ι Q a *
          ((CliffordAlgebra.ι Q c * CliffordAlgebra.ι Q b) * CliffordAlgebra.ι Q c) := by
          simp [mul_assoc]
      _ = CliffordAlgebra.ι Q a *
          ((-CliffordAlgebra.ι Q b * CliffordAlgebra.ι Q c) * CliffordAlgebra.ι Q c) := by
          rw [CliffordAlgebra.ι_mul_ι_comm (Q := Q) c b]
          rw [show QuadraticMap.polar Q c b = 0 by
            simpa [QuadraticMap.polar_comm] using hbc]
          simp
      _ = -(CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b) *
          (CliffordAlgebra.ι Q c * CliffordAlgebra.ι Q c) := by
          simp [mul_assoc]
      _ = CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b := by
          rw [CliffordAlgebra.ι_sq_scalar, hc]
          simp
  have hBA :
      B * A = -(((2 : K)⁻¹) • (CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b)) := by
    dsimp [A, B]
    rw [smul_mul_assoc]
    rw [show (CliffordAlgebra.ι Q b * CliffordAlgebra.ι Q c) *
          (CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q c) =
        -(CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b) by
      calc
        (CliffordAlgebra.ι Q b * CliffordAlgebra.ι Q c) *
            (CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q c) =
          CliffordAlgebra.ι Q b *
            ((CliffordAlgebra.ι Q c * CliffordAlgebra.ι Q a) * CliffordAlgebra.ι Q c) := by
            simp [mul_assoc]
        _ = CliffordAlgebra.ι Q b *
            ((-CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q c) * CliffordAlgebra.ι Q c) := by
            rw [CliffordAlgebra.ι_mul_ι_comm (Q := Q) c a]
            rw [show QuadraticMap.polar Q c a = 0 by
              simpa [QuadraticMap.polar_comm] using hac]
            simp
        _ = -(CliffordAlgebra.ι Q b * CliffordAlgebra.ι Q a) *
            (CliffordAlgebra.ι Q c * CliffordAlgebra.ι Q c) := by
            simp [mul_assoc]
        _ = CliffordAlgebra.ι Q b * CliffordAlgebra.ι Q a := by
            rw [CliffordAlgebra.ι_sq_scalar, hc]
            simp
        _ = -(CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b) := by
            rw [CliffordAlgebra.ι_mul_ι_comm (Q := Q) b a]
            rw [show QuadraticMap.polar Q b a = 0 by
              simpa [QuadraticMap.polar_comm] using hab]
            simp]
    simp
  have hcoreA : (CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b) * A = 0 := by
    dsimp [A]
    calc
      (CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b) *
          (CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q c) =
        CliffordAlgebra.ι Q a *
          ((CliffordAlgebra.ι Q b * CliffordAlgebra.ι Q a) * CliffordAlgebra.ι Q c) := by
          simp only [mul_assoc]
      _ = CliffordAlgebra.ι Q a *
          ((-CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b) * CliffordAlgebra.ι Q c) := by
          rw [CliffordAlgebra.ι_mul_ι_comm (Q := Q) b a]
          rw [show QuadraticMap.polar Q b a = 0 by
            simpa [QuadraticMap.polar_comm] using hab]
          simp
      _ = -((CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q a) *
          (CliffordAlgebra.ι Q b * CliffordAlgebra.ι Q c)) := by
          simp only [mul_assoc, neg_mul, mul_neg]
      _ = 0 := by
          rw [CliffordAlgebra.ι_sq_scalar (Q := Q) a]
          simp [ha]
  have hABA : A * B * A = 0 := by
    rw [hAB]
    rw [smul_mul_assoc]
    simp [hcoreA]
  have hcoreB : (CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b) * B = 0 := by
    dsimp [B]
    rw [mul_smul_comm]
    simp only [smul_eq_zero]
    right
    calc
      (CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b) *
          (CliffordAlgebra.ι Q b * CliffordAlgebra.ι Q c) =
        CliffordAlgebra.ι Q a *
          ((CliffordAlgebra.ι Q b * CliffordAlgebra.ι Q b) * CliffordAlgebra.ι Q c) := by
          simp only [mul_assoc]
      _ = 0 := by
          rw [CliffordAlgebra.ι_sq_scalar (Q := Q) b]
          simp [hb]
  have hBAB : B * A * B = 0 := by
    rw [hBA]
    rw [neg_mul, smul_mul_assoc]
    simp [hcoreB]
  have hdiff : A * B - B * A = CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b := by
    rw [hAB, hBA]
    rw [sub_eq_add_neg, neg_neg, ← add_smul]
    have hhalf : ((2 : K)⁻¹ + (2 : K)⁻¹ : K) = 1 := by
      field_simp [(isUnit_of_invertible (2 : K)).ne_zero]
      ring
    simp [hhalf]
  have heq :
      (1 + A) * (1 + B) * (1 - A) * (1 - B) =
        1 + CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b := by
    rw [commutator_square_zero A B hA2 hB2 hABA hBAB, hdiff]
  simpa [heq] using hprod
theorem four_vector_product_eq_one_add_of_relations
    {K A : Type*} [Field K] [Ring A] [Algebra K A] [Invertible (2 : K)]
    (a d b : A)
    (ha2 : a * a = 0) (hd2 : d * d = 0) (hb2 : b * b = 0)
    (had : a * d = -d * a) (hdb : d * b = -b * d)
    (hab : a * b + b * a = 1) :
    (a - d + b) * (a + b) * (a + (2 : K) • b) *
        (((2 : K)⁻¹) • a - d + b) =
      1 + d * b := by
  have hBA : b * a = 1 - a * b := by
    rw [← hab]
    abel
  have hDA : d * a = -a * d := by
    simpa using (congrArg Neg.neg had).symm
  have hBD : b * d = -d * b := by
    simpa using (congrArg Neg.neg hdb).symm
  have hp12 : (a - d + b) * (a + b) = 1 + a * d - d * b := by
    simp [sub_eq_add_neg, add_mul, mul_add, ha2, hb2, hBA, hDA, hdb]
    abel
  have had_a : a * d * a = 0 := by
    calc
      a * d * a = a * (d * a) := by rw [mul_assoc]
      _ = a * (-(a * d)) := by simpa [mul_neg] using congrArg (fun x => a * x) hDA
      _ = 0 := by rw [mul_neg, ← mul_assoc, ha2]; simp
  have hdb_b : d * b * b = 0 := by
    rw [mul_assoc, hb2]
    simp
  have hdb_a : d * b * a = d + a * d * b := by
    calc
      d * b * a = d * (b * a) := by rw [mul_assoc]
      _ = d * (1 - a * b) := by rw [hBA]
      _ = d - d * (a * b) := by simp [mul_sub]
      _ = d - (d * a) * b := by rw [mul_assoc]
      _ = d - (-(a * d)) * b := by
        simpa [neg_mul] using congrArg (fun x => d - x * b) hDA
      _ = d + a * d * b := by rw [neg_mul]; simp [mul_assoc, sub_eq_add_neg]
  have hp123 :
      (a - d + b) * (a + b) * (a + (2 : K) • b) =
        a + (2 : K) • b - d + a * d * b := by
    have h_ad_mul : (a * d) * (a + (2 : K) • b) = (2 : K) • (a * d * b) := by
      rw [mul_add, had_a, zero_add]
      rw [mul_smul_comm]
    have h_db_mul : (d * b) * (a + (2 : K) • b) = d + a * d * b := by
      have hdb_two : d * b * ((2 : K) • b) = 0 := by
        rw [mul_smul_comm, hdb_b, smul_zero]
      rw [mul_add, hdb_a, hdb_two, add_zero]
    rw [hp12]
    rw [sub_eq_add_neg]
    rw [add_mul, add_mul, one_mul]
    rw [h_ad_mul]
    rw [neg_mul, h_db_mul]
    module
  have hadb_a : a * d * b * a = a * d := by
    calc
      a * d * b * a = a * (d * b * a) := by simp [mul_assoc]
      _ = a * (d + a * d * b) := by rw [hdb_a]
      _ = a * d + a * (a * d * b) := by rw [mul_add]
      _ = a * d := by
        have haa : a * (a * d * b) = 0 := by
          calc
            a * (a * d * b) = (a * a) * d * b := by simp [mul_assoc]
            _ = 0 := by rw [ha2]; simp
        rw [haa, add_zero]
  have hadb_d : a * d * b * d = 0 := by
    calc
      a * d * b * d = a * d * (b * d) := by simp [mul_assoc]
      _ = a * d * (-(d * b)) := by
        simpa [mul_neg] using congrArg (fun x => a * d * x) hBD
      _ = -(a * d * (d * b)) := by rw [mul_neg]
      _ = 0 := by
        have hdd : a * d * (d * b) = 0 := by
          calc
            a * d * (d * b) = a * (d * d) * b := by simp [mul_assoc]
            _ = 0 := by rw [hd2]; simp
        rw [hdd, neg_zero]
  have hadb_b : a * d * b * b = 0 := by
    calc
      a * d * b * b = a * d * (b * b) := by simp [mul_assoc]
      _ = 0 := by rw [hb2, mul_zero]
  have ha_V : a * (((2 : K)⁻¹) • a - d + b) = -(a * d) + a * b := by
    simp [sub_eq_add_neg, mul_add, mul_smul_comm, ha2]
  have hb_V : ((2 : K) • b) * (((2 : K)⁻¹) • a - d + b) =
      b * a - (2 : K) • (b * d) := by
    simp [sub_eq_add_neg, mul_add, smul_mul_assoc, hb2, smul_smul, mul_comm,
      mul_left_comm, mul_assoc]
  have hd_V : d * (((2 : K)⁻¹) • a - d + b) =
      -(((2 : K)⁻¹) • (a * d)) + d * b := by
    simp [sub_eq_add_neg, mul_add, mul_smul_comm, hd2, hDA, smul_smul, mul_comm,
      mul_left_comm, mul_assoc]
  have hadb_V : (a * d * b) * (((2 : K)⁻¹) • a - d + b) =
      ((2 : K)⁻¹) • (a * d) := by
    have h1 : (a * d * b) * (((2 : K)⁻¹) • a) = ((2 : K)⁻¹) • (a * d) := by
      rw [mul_smul_comm, hadb_a]
    have h2neg : (a * d * b) * (-d) = 0 := by
      rw [mul_neg, hadb_d, neg_zero]
    have h3 : (a * d * b) * b = 0 := hadb_b
    rw [sub_eq_add_neg, mul_add, mul_add]
    rw [h1, h2neg, h3]
    simp
  rw [hp123]
  rw [sub_eq_add_neg]
  rw [add_mul, add_mul, add_mul]
  rw [ha_V, hb_V]
  rw [neg_mul, hd_V, hadb_V]
  rw [hBA, hBD]
  simp
  have hhalf : ((2 : K)⁻¹ + (2 : K)⁻¹ : K) = 1 := by
    field_simp [(isUnit_of_invertible (2 : K)).ne_zero]
    ring
  have hAD : -(a * d) + (2 : K)⁻¹ • (a * d) + (2 : K)⁻¹ • (a * d) = 0 := by
    calc
      -(a * d) + (2 : K)⁻¹ • (a * d) + (2 : K)⁻¹ • (a * d)
          = (-1 + ((2 : K)⁻¹ + (2 : K)⁻¹)) • (a * d) := by module
      _ = 0 := by rw [hhalf]; simp
  have hDB : (2 : K) • (d * b) + -(d * b) = d * b := by
    calc
      (2 : K) • (d * b) + -(d * b) = ((2 : K) + -1) • (d * b) := by module
      _ = d * b := by norm_num
  calc
    -(a * d) + a * b + (1 - a * b + (2 : K) • (d * b)) +
          (-(d * b) + (2 : K)⁻¹ • (a * d)) + (2 : K)⁻¹ • (a * d)
        =
        (a * b + (1 - a * b)) + ((2 : K) • (d * b) + -(d * b)) +
          (-(a * d) + (2 : K)⁻¹ • (a * d) + (2 : K)⁻¹ • (a * d)) := by
          abel
    _ = 1 + d * b := by rw [hAD, hDB]; simp
theorem dualProdTransvectionCliffordUnit_mem_spinGroup_of_common_orthogonal_norm_neg_one
    {K W : Type*} [Field K] [AddCommGroup W] [Module K W] [Invertible (2 : K)]
    (δ : Module.Dual K W) (w : W) (hδ : δ w = 0)
    (c : Module.Dual K W × W)
    (hc : QuadraticForm.dualProd K W c = -1)
    (hac : QuadraticMap.polar (QuadraticForm.dualProd K W) (δ, 0) c = 0)
    (hbc : QuadraticMap.polar (QuadraticForm.dualProd K W) (0, w) c = 0) :
    (((dualProdTransvectionCliffordUnit (K := K) (W := W) δ w hδ :
        (CliffordAlgebra (QuadraticForm.dualProd K W))ˣ) :
      CliffordAlgebra (QuadraticForm.dualProd K W))) ∈
        spinGroup (QuadraticForm.dualProd K W) := by
  exact
    (one_add_iota_mul_iota_mem_spinGroup_of_common_orthogonal_norm_neg_one
      (Q := QuadraticForm.dualProd K W)
      (a := (δ, 0)) (b := (0, w)) (c := c)
      (by simp [QuadraticForm.dualProd])
      (by simp [QuadraticForm.dualProd]) hc
      (by simpa [QuadraticForm.dualProd, QuadraticMap.polar] using hδ)
      hac hbc)
theorem dualProdTransvectionCliffordUnit_mem_spinGroup_of_dual_apply_eq_one
    {K W : Type*} [Field K] [AddCommGroup W] [Module K W] [Invertible (2 : K)]
    [FiniteDimensional K W]
    (δ f : Module.Dual K W) (w : W) (hδ : δ w = 0) (hf : f w = 1) :
    (((dualProdTransvectionCliffordUnit (K := K) (W := W) δ w hδ :
        (CliffordAlgebra (QuadraticForm.dualProd K W))ˣ) :
      CliffordAlgebra (QuadraticForm.dualProd K W))) ∈
        spinGroup (QuadraticForm.dualProd K W) := by
  let Qd : QuadraticForm K (Module.Dual K W × W) := QuadraticForm.dualProd K W
  let A : Module.Dual K W × W := (f, 0)
  let D : Module.Dual K W × W := (δ, 0)
  let B : Module.Dual K W × W := (0, w)
  let v1 : Module.Dual K W × W := A - D + B
  let v2 : Module.Dual K W × W := A + B
  let v3 : Module.Dual K W × W := A + (2 : K) • B
  let v4 : Module.Dual K W × W := ((2 : K)⁻¹) • A - D + B
  let u1 : (CliffordAlgebra Qd)ˣ :=
    (CliffordAlgebra.isUnit_ι_of_isUnit (Q := Qd) (m := v1) (by
      change IsUnit (Qd v1)
      rw [show Qd v1 = 1 by simp [Qd, v1, A, D, B, QuadraticForm.dualProd, hδ, hf]]
      exact isUnit_one)).unit
  let u2 : (CliffordAlgebra Qd)ˣ :=
    (CliffordAlgebra.isUnit_ι_of_isUnit (Q := Qd) (m := v2) (by
      change IsUnit (Qd v2)
      rw [show Qd v2 = 1 by simp [Qd, v2, A, B, QuadraticForm.dualProd, hf]]
      exact isUnit_one)).unit
  let u3 : (CliffordAlgebra Qd)ˣ :=
    (CliffordAlgebra.isUnit_ι_of_isUnit (Q := Qd) (m := v3) (by
      change IsUnit (Qd v3)
      rw [show Qd v3 = 2 by simp [Qd, v3, A, B, QuadraticForm.dualProd, hf]]
      exact isUnit_of_invertible (2 : K))).unit
  let u4 : (CliffordAlgebra Qd)ˣ :=
    (CliffordAlgebra.isUnit_ι_of_isUnit (Q := Qd) (m := v4) (by
      change IsUnit (Qd v4)
      rw [show Qd v4 = (2 : K)⁻¹ by
        simp [Qd, v4, A, D, B, QuadraticForm.dualProd, hδ, hf]]
      exact IsUnit.inv (isUnit_of_invertible (2 : K)))).unit
  have hu1 : (u1 : CliffordAlgebra Qd) = CliffordAlgebra.ι Qd v1 := by
    exact IsUnit.unit_spec
      (CliffordAlgebra.isUnit_ι_of_isUnit (Q := Qd) (m := v1) (by
        change IsUnit (Qd v1)
        rw [show Qd v1 = 1 by simp [Qd, v1, A, D, B, QuadraticForm.dualProd, hδ, hf]]
        exact isUnit_one))
  have hu2 : (u2 : CliffordAlgebra Qd) = CliffordAlgebra.ι Qd v2 := by
    exact IsUnit.unit_spec
      (CliffordAlgebra.isUnit_ι_of_isUnit (Q := Qd) (m := v2) (by
        change IsUnit (Qd v2)
        rw [show Qd v2 = 1 by simp [Qd, v2, A, B, QuadraticForm.dualProd, hf]]
        exact isUnit_one))
  have hu3 : (u3 : CliffordAlgebra Qd) = CliffordAlgebra.ι Qd v3 := by
    exact IsUnit.unit_spec
      (CliffordAlgebra.isUnit_ι_of_isUnit (Q := Qd) (m := v3) (by
        change IsUnit (Qd v3)
        rw [show Qd v3 = 2 by simp [Qd, v3, A, B, QuadraticForm.dualProd, hf]]
        exact isUnit_of_invertible (2 : K)))
  have hu4 : (u4 : CliffordAlgebra Qd) = CliffordAlgebra.ι Qd v4 := by
    exact IsUnit.unit_spec
      (CliffordAlgebra.isUnit_ι_of_isUnit (Q := Qd) (m := v4) (by
        change IsUnit (Qd v4)
        rw [show Qd v4 = (2 : K)⁻¹ by
          simp [Qd, v4, A, D, B, QuadraticForm.dualProd, hδ, hf]]
        exact IsUnit.inv (isUnit_of_invertible (2 : K))))
  have hu_lip : u1 * u2 * u3 * u4 ∈ lipschitzGroup Qd := by
    refine (lipschitzGroup Qd).mul_mem
      ((lipschitzGroup Qd).mul_mem ((lipschitzGroup Qd).mul_mem ?_ ?_) ?_) ?_
    · exact Subgroup.subset_closure ⟨v1, hu1⟩
    · exact Subgroup.subset_closure ⟨v2, hu2⟩
    · exact Subgroup.subset_closure ⟨v3, hu3⟩
    · exact Subgroup.subset_closure ⟨v4, hu4⟩
  have hfactor :
      (CliffordAlgebra.ι Qd v1 * CliffordAlgebra.ι Qd v2 *
            CliffordAlgebra.ι Qd v3 * CliffordAlgebra.ι Qd v4) =
        (1 + CliffordAlgebra.ι Qd D * CliffordAlgebra.ι Qd B) := by
    have ha2 : CliffordAlgebra.ι Qd A * CliffordAlgebra.ι Qd A = 0 := by
      rw [CliffordAlgebra.ι_sq_scalar]
      have hQA : Qd A = 0 := by simp [Qd, A, QuadraticForm.dualProd]
      rw [hQA]
      simp
    have hd2 : CliffordAlgebra.ι Qd D * CliffordAlgebra.ι Qd D = 0 := by
      rw [CliffordAlgebra.ι_sq_scalar]
      have hQD : Qd D = 0 := by simp [Qd, D, QuadraticForm.dualProd]
      rw [hQD]
      simp
    have hb2 : CliffordAlgebra.ι Qd B * CliffordAlgebra.ι Qd B = 0 := by
      rw [CliffordAlgebra.ι_sq_scalar]
      have hQB : Qd B = 0 := by simp [Qd, B, QuadraticForm.dualProd]
      rw [hQB]
      simp
    have had :
        CliffordAlgebra.ι Qd A * CliffordAlgebra.ι Qd D =
          -CliffordAlgebra.ι Qd D * CliffordAlgebra.ι Qd A := by
      rw [CliffordAlgebra.ι_mul_ι_comm (Q := Qd) A D]
      have hpolar : QuadraticMap.polar Qd A D = 0 := by
        simp [Qd, A, D, QuadraticMap.polar, QuadraticForm.dualProd]
      rw [hpolar]
      simp
    have hdb :
        CliffordAlgebra.ι Qd D * CliffordAlgebra.ι Qd B =
          -CliffordAlgebra.ι Qd B * CliffordAlgebra.ι Qd D := by
      rw [CliffordAlgebra.ι_mul_ι_comm (Q := Qd) D B]
      have hpolar : QuadraticMap.polar Qd D B = 0 := by
        simp [Qd, D, B, QuadraticMap.polar, QuadraticForm.dualProd, hδ]
      rw [hpolar]
      simp
    have hab :
        CliffordAlgebra.ι Qd A * CliffordAlgebra.ι Qd B +
            CliffordAlgebra.ι Qd B * CliffordAlgebra.ι Qd A = 1 := by
      rw [CliffordAlgebra.ι_mul_ι_comm (Q := Qd) B A]
      have hpolar : QuadraticMap.polar Qd B A = 1 := by
        simp [Qd, A, B, QuadraticMap.polar, QuadraticForm.dualProd, hf]
      rw [hpolar]
      simp
    simpa [v1, v2, v3, v4, map_add, map_sub, map_smul] using
      (four_vector_product_eq_one_add_of_relations
        (K := K) (A := CliffordAlgebra Qd)
        (a := CliffordAlgebra.ι Qd A) (d := CliffordAlgebra.ι Qd D)
        (b := CliffordAlgebra.ι Qd B) ha2 hd2 hb2 had hdb hab)
  rw [spinGroup.mem_iff]
  constructor
  · rw [pinGroup.mem_iff]
    constructor
    · refine ⟨u1 * u2 * u3 * u4, hu_lip, ?_⟩
      change
        (u1 : CliffordAlgebra Qd) * (u2 : CliffordAlgebra Qd) *
            (u3 : CliffordAlgebra Qd) * (u4 : CliffordAlgebra Qd) =
          ((dualProdTransvectionCliffordUnit (K := K) (W := W) δ w hδ :
            (CliffordAlgebra Qd)ˣ) : CliffordAlgebra Qd)
      rw [hu1, hu2, hu3, hu4]
      rw [hfactor]
      rw [coe_dualProdTransvectionCliffordUnit]
    · simpa [Qd] using
        dualProdTransvectionCliffordUnit_mem_unitary (K := K) (W := W) δ w hδ
  · simpa [Qd] using
      dualProdTransvectionCliffordUnit_mem_even (K := K) (W := W) δ w hδ
theorem basisTransvectionCliffordUnit_mem_spinGroup
    {K W ι : Type*} [Field K] [AddCommGroup W] [Module K W] [Invertible (2 : K)]
    [FiniteDimensional K W] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K W) (t : Matrix.TransvectionStruct ι K) :
    (((basisTransvectionCliffordUnit (K := K) (W := W) b t :
        (CliffordAlgebra (QuadraticForm.dualProd K W))ˣ) :
      CliffordAlgebra (QuadraticForm.dualProd K W))) ∈
        spinGroup (QuadraticForm.dualProd K W) := by
  exact
    (dualProdTransvectionCliffordUnit_mem_spinGroup_of_dual_apply_eq_one
      (K := K) (W := W)
      (δ := -((t.c : K) • b.coord t.j)) (f := b.coord t.i) (w := b t.i)
      (hδ := by simp [Module.Basis.coord_apply, t.hij])
      (hf := by simp [Module.Basis.coord_apply]))
noncomputable def basisTransvectionSpin
    {K W ι : Type*} [Field K] [AddCommGroup W] [Module K W] [Invertible (2 : K)]
    [FiniteDimensional K W] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K W) (t : Matrix.TransvectionStruct ι K) :
    spinGroup (QuadraticForm.dualProd K W) :=
  ⟨(basisTransvectionCliffordUnit (K := K) (W := W) b t :
      (CliffordAlgebra (QuadraticForm.dualProd K W))ˣ),
    basisTransvectionCliffordUnit_mem_spinGroup (K := K) (W := W) b t⟩
@[simp]
theorem coe_basisTransvectionSpin
    {K W ι : Type*} [Field K] [AddCommGroup W] [Module K W] [Invertible (2 : K)]
    [FiniteDimensional K W] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K W) (t : Matrix.TransvectionStruct ι K) :
    ((basisTransvectionSpin (K := K) (W := W) b t :
      spinGroup (QuadraticForm.dualProd K W)) :
      CliffordAlgebra (QuadraticForm.dualProd K W)) =
      basisTransvectionCliffordUnit (K := K) (W := W) b t := rfl
noncomputable def dualProdTransvectionSpinOfCommonOrthogonalNormNegOne
    {K W : Type*} [Field K] [AddCommGroup W] [Module K W] [Invertible (2 : K)]
    (δ : Module.Dual K W) (w : W) (hδ : δ w = 0)
    (c : Module.Dual K W × W)
    (hc : QuadraticForm.dualProd K W c = -1)
    (hac : QuadraticMap.polar (QuadraticForm.dualProd K W) (δ, 0) c = 0)
    (hbc : QuadraticMap.polar (QuadraticForm.dualProd K W) (0, w) c = 0) :
    spinGroup (QuadraticForm.dualProd K W) :=
  ⟨(dualProdTransvectionCliffordUnit (K := K) (W := W) δ w hδ :
      (CliffordAlgebra (QuadraticForm.dualProd K W))ˣ),
    dualProdTransvectionCliffordUnit_mem_spinGroup_of_common_orthogonal_norm_neg_one
      (K := K) (W := W) δ w hδ c hc hac hbc⟩
@[simp]
theorem coe_dualProdTransvectionSpinOfCommonOrthogonalNormNegOne
    {K W : Type*} [Field K] [AddCommGroup W] [Module K W] [Invertible (2 : K)]
    (δ : Module.Dual K W) (w : W) (hδ : δ w = 0)
    (c : Module.Dual K W × W)
    (hc : QuadraticForm.dualProd K W c = -1)
    (hac : QuadraticMap.polar (QuadraticForm.dualProd K W) (δ, 0) c = 0)
    (hbc : QuadraticMap.polar (QuadraticForm.dualProd K W) (0, w) c = 0) :
    ((dualProdTransvectionSpinOfCommonOrthogonalNormNegOne
        (K := K) (W := W) δ w hδ c hc hac hbc :
      spinGroup (QuadraticForm.dualProd K W)) :
      CliffordAlgebra (QuadraticForm.dualProd K W)) =
      dualProdTransvectionCliffordUnit (K := K) (W := W) δ w hδ := rfl
theorem basisTransvectionCliffordUnit_mem_spinGroup_of_distinct_aux
    {K W ι : Type*} [Field K] [AddCommGroup W] [Module K W] [Invertible (2 : K)]
    [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K W) (t : Matrix.TransvectionStruct ι K)
    {k : ι} (hki : k ≠ t.i) (hkj : k ≠ t.j) :
    (((basisTransvectionCliffordUnit (K := K) (W := W) b t :
        (CliffordAlgebra (QuadraticForm.dualProd K W))ˣ) :
      CliffordAlgebra (QuadraticForm.dualProd K W))) ∈
        spinGroup (QuadraticForm.dualProd K W) := by
  let c : Module.Dual K W × W := (-b.coord k, b k)
  simpa [basisTransvectionCliffordUnit, c] using
    (dualProdTransvectionCliffordUnit_mem_spinGroup_of_common_orthogonal_norm_neg_one
      (K := K) (W := W)
      (δ := -((t.c : K) • b.coord t.j)) (w := b t.i)
      (hδ := by simp [Module.Basis.coord_apply, t.hij])
      (c := c)
      (by
        change (-b.coord k) (b k) = -1
        simp [Module.Basis.coord_apply])
      (by
        change
          QuadraticMap.polar (QuadraticForm.dualProd K W)
              (-((t.c : K) • b.coord t.j), 0) (-b.coord k, b k) = 0
        simp [QuadraticMap.polar, QuadraticForm.dualProd, Module.Basis.coord_apply,
          hkj, hkj.symm])
      (by
        change
          QuadraticMap.polar (QuadraticForm.dualProd K W)
              (0, b t.i) (-b.coord k, b k) = 0
        simp [QuadraticMap.polar, QuadraticForm.dualProd, Module.Basis.coord_apply,
          hki, hki.symm]))
noncomputable def basisTransvectionSpinOfDistinctAux
    {K W ι : Type*} [Field K] [AddCommGroup W] [Module K W] [Invertible (2 : K)]
    [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K W) (t : Matrix.TransvectionStruct ι K)
    {k : ι} (hki : k ≠ t.i) (hkj : k ≠ t.j) :
    spinGroup (QuadraticForm.dualProd K W) :=
  ⟨(basisTransvectionCliffordUnit (K := K) (W := W) b t :
      (CliffordAlgebra (QuadraticForm.dualProd K W))ˣ),
    basisTransvectionCliffordUnit_mem_spinGroup_of_distinct_aux
      (K := K) (W := W) b t hki hkj⟩
end Spinor



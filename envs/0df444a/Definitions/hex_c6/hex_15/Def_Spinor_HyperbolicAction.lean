-- Prove2me | Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
-- name    : Spinor_HyperbolicAction
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T06:21:59.250624+00:00
-- url     : https://prove2.me/theorems/c615a23b-c318-541d-aa98-aa0ce326dfd8
-- title:
--   Hyperbolic Action
-- statement:
--   Definitions and structural lemmas for Hyperbolic Action, from Arthur742Ramos (see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned SpinorLean: Real and Complex Spinor Representations and Split-Levi Spin Isometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean

import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.GroupTheory.QuotientGroup.Basic
import Theorems.hex_3e.hex_30.Thm_QuadraticForm_IsMaximalTotallyIsotropic_map
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
import Theorems.hex_1b.hex_84.Thm_Spinor_coe_basisTransvectionSpinOfDistinctAux
import Theorems.hex_a3.hex_0a.Thm_Spinor_dualProdSpecialOrthogonalOfLinearEquiv_mem_spin_range_of_det_eq_sq
import Theorems.hex_df.hex_ba.Thm_Spinor_eq_algebraMap_of_forall_contractionAction_eq_zero
import Theorems.hex_72.hex_1a.Thm_Spinor_eq_smul_exteriorMap_of_map_one_and_wedgeAction
import Theorems.hex_88.hex_52.Thm_Spinor_evenSplitSpin_smul_def
import Theorems.hex_40.hex_d9.Thm_Spinor_oddSplitSpin_smul_def
import Theorems.hex_d4.hex_d5.Thm_Spinor_spinRepresentation_apply
import Theorems.hex_20.hex_1e.Thm_Spinor_spinRepresentation_eq_one_iff
import Theorems.hex_0e.hex_39.Thm_Spinor_topExteriorPairing_splitCliffordAction_reverse_left
attribute [local simp] QuadraticForm.isTotallyIsotropic_bot
attribute [local simp] Spinor.coe_basisTransvectionSpinOfDistinctAux
attribute [local simp] Spinor.evenSplitSpin_smul_def
attribute [local simp] Spinor.oddSplitSpin_smul_def
attribute [local simp] Spinor.spinRepresentation_apply
attribute [local simp] Spinor.spinRepresentation_eq_one_iff


set_option autoImplicit false
namespace Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
section GradingTransport
variable {V₂ : Type*} [AddCommGroup V₂] [Module K V₂]
variable {Q₁ : QuadraticForm K V} {Q₂ : QuadraticForm K V₂}
theorem cliffordMap_mem_evenOdd_zero
    (e : Q₁.IsometryEquiv Q₂)
    {a : CliffordAlgebra Q₁} (ha : a ∈ CliffordAlgebra.evenOdd Q₁ 0) :
    CliffordAlgebra.map e.toIsometry a ∈ CliffordAlgebra.evenOdd Q₂ 0 := by
  refine CliffordAlgebra.even_induction (Q := Q₁) ?_ ?_ ?_ a ha
  · intro r
    simpa using (SetLike.algebraMap_mem_graded (CliffordAlgebra.evenOdd Q₂) r)
  · intro x y hx hy ihx ihy
    simpa [map_add] using Submodule.add_mem _ ihx ihy
  · intro m₁ m₂ x hx ih
    simpa [map_mul, CliffordAlgebra.map_apply_ι, mul_assoc] using
      SetLike.mul_mem_graded
        (CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero (Q := Q₂) (e m₁) (e m₂))
        ih
noncomputable def evenCliffordEquivOfIsometry
    (e : Q₁.IsometryEquiv Q₂) :
    CliffordAlgebra.even Q₁ ≃ₐ[K] CliffordAlgebra.even Q₂ where
  toFun a := ⟨CliffordAlgebra.map e.toIsometry a.1, cliffordMap_mem_evenOdd_zero e a.2⟩
  invFun a := ⟨CliffordAlgebra.map e.symm.toIsometry a.1, cliffordMap_mem_evenOdd_zero e.symm a.2⟩
  left_inv a := by
    ext
    have hleft : e.symm.toIsometry.comp e.toIsometry = QuadraticMap.Isometry.id Q₁ := by
      ext v
      simp [QuadraticMap.Isometry.comp_apply, e.symm_apply_apply]
    have hmap :
        CliffordAlgebra.map e.symm.toIsometry (CliffordAlgebra.map e.toIsometry a.1) =
          CliffordAlgebra.map (e.symm.toIsometry.comp e.toIsometry) a.1 := by
      change
        ((CliffordAlgebra.map e.symm.toIsometry).comp (CliffordAlgebra.map e.toIsometry)) a.1 =
          CliffordAlgebra.map (e.symm.toIsometry.comp e.toIsometry) a.1
      exact congrArg (fun φ => φ a.1)
        (CliffordAlgebra.map_comp_map (f := e.symm.toIsometry) (g := e.toIsometry))
    change CliffordAlgebra.map e.symm.toIsometry (CliffordAlgebra.map e.toIsometry a.1) = a.1
    rw [hmap, hleft, CliffordAlgebra.map_id]
    rfl
  right_inv a := by
    ext
    have hright : e.toIsometry.comp e.symm.toIsometry = QuadraticMap.Isometry.id Q₂ := by
      ext v
      simp [QuadraticMap.Isometry.comp_apply, e.apply_symm_apply]
    have hmap :
        CliffordAlgebra.map e.toIsometry (CliffordAlgebra.map e.symm.toIsometry a.1) =
          CliffordAlgebra.map (e.toIsometry.comp e.symm.toIsometry) a.1 := by
      change
        ((CliffordAlgebra.map e.toIsometry).comp (CliffordAlgebra.map e.symm.toIsometry)) a.1 =
          CliffordAlgebra.map (e.toIsometry.comp e.symm.toIsometry) a.1
      exact congrArg (fun φ => φ a.1)
        (CliffordAlgebra.map_comp_map (f := e.toIsometry) (g := e.symm.toIsometry))
    change CliffordAlgebra.map e.toIsometry (CliffordAlgebra.map e.symm.toIsometry a.1) = a.1
    rw [hmap, hright, CliffordAlgebra.map_id]
    rfl
  map_mul' := by
    intro a b
    ext
    simp [map_mul]
  map_add' := by
    intro a b
    ext
    simp [map_add]
  commutes' := by
    intro r
    ext
    simp
end GradingTransport
section HyperbolicTransport
variable [Invertible (2 : K)]
variable {Q : QuadraticForm K V} {W : Submodule K V}
def hyperbolicCliffordAction (e : Q.IsometryEquiv (QuadraticForm.dualProd K W)) :
    CliffordAlgebra Q →ₐ[K] Module.End K (IsotropicExteriorModel (K := K) W) :=
  (splitCliffordAction (K := K) W).comp (CliffordAlgebra.map e.toIsometry)
@[simp]
theorem hyperbolicCliffordAction_apply
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K W))
    (a : CliffordAlgebra Q) (x : IsotropicExteriorModel (K := K) W) :
    hyperbolicCliffordAction (K := K) (W := W) e a x =
      splitCliffordAction (K := K) W (CliffordAlgebra.map e.toIsometry a) x := by
  rfl
@[simp]
theorem hyperbolicCliffordAction_apply_ι
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K W))
    (v : V) (x : IsotropicExteriorModel (K := K) W) :
    hyperbolicCliffordAction (K := K) (W := W) e (CliffordAlgebra.ι Q v) x =
      splitGeneratorAction (K := K) W (e v) x := by
  simp [hyperbolicCliffordAction]
@[simp]
theorem hyperbolicCliffordAction_ι_sq
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K W)) (v : V) :
    hyperbolicCliffordAction (K := K) (W := W) e (CliffordAlgebra.ι Q v) *
        hyperbolicCliffordAction (K := K) (W := W) e (CliffordAlgebra.ι Q v) =
      algebraMap K (Module.End K (IsotropicExteriorModel (K := K) W)) (Q v) := by
  rw [← map_mul, CliffordAlgebra.ι_sq_scalar, AlgHom.commutes]
@[simp]
theorem hyperbolicCliffordAction_sq_apply
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K W)) (v : V)
    (x : IsotropicExteriorModel (K := K) W) :
    hyperbolicCliffordAction (K := K) (W := W) e (CliffordAlgebra.ι Q v)
        (hyperbolicCliffordAction (K := K) (W := W) e (CliffordAlgebra.ι Q v) x) =
      Q v • x := by
  simpa [hyperbolicCliffordAction_apply_ι, e.map_app v] using
    splitGeneratorAction_sq_apply (K := K) (W := W) (d := (e v).1) (w := (e v).2) (x := x)
theorem hyperbolicCliffordAction_injective [FiniteDimensional K V]
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K W)) :
    Function.Injective (hyperbolicCliffordAction (K := K) (W := W) e) := by
  classical
  let b := Module.finBasis K W
  intro a a' h
  have hmap :
      CliffordAlgebra.map e.toIsometry a = CliffordAlgebra.map e.toIsometry a' := by
    apply splitCliffordAction_injective (K := K) (W := W) b
    simpa [hyperbolicCliffordAction] using h
  have hisom : e.symm.toIsometry.comp e.toIsometry = QuadraticMap.Isometry.id Q := by
    ext v
    exact e.symm_apply_apply v
  have hback0 := congrArg (CliffordAlgebra.map e.symm.toIsometry) hmap
  have hback :
      CliffordAlgebra.map (e.symm.toIsometry.comp e.toIsometry) a =
        CliffordAlgebra.map (e.symm.toIsometry.comp e.toIsometry) a' := by
    change
      ((CliffordAlgebra.map e.symm.toIsometry).comp (CliffordAlgebra.map e.toIsometry)) a =
        ((CliffordAlgebra.map e.symm.toIsometry).comp (CliffordAlgebra.map e.toIsometry)) a' at hback0
    rw [CliffordAlgebra.map_comp_map] at hback0
    exact hback0
  simpa [hisom, CliffordAlgebra.map_id] using hback
abbrev hyperbolicModule (e : Q.IsometryEquiv (QuadraticForm.dualProd K W)) :
    Module (CliffordAlgebra Q) (IsotropicExteriorModel (K := K) W) :=
  Module.compHom (IsotropicExteriorModel (K := K) W)
    (hyperbolicCliffordAction (K := K) (W := W) e).toRingHom
@[simp]
theorem hyperbolicClifford_smul_def (e : Q.IsometryEquiv (QuadraticForm.dualProd K W))
    (a : CliffordAlgebra Q) (x : IsotropicExteriorModel (K := K) W) :
    letI := hyperbolicModule (K := K) (W := W) e
    a • x = hyperbolicCliffordAction (K := K) (W := W) e a x := rfl
theorem hyperbolicCliffordAction_surjective [FiniteDimensional K V]
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K W)) :
    Function.Surjective (hyperbolicCliffordAction (K := K) (W := W) e) := by
  classical
  let b := Module.finBasis K W
  intro f
  obtain ⟨a, ha⟩ := splitCliffordAction_surjective (K := K) (W := W) b f
  refine ⟨CliffordAlgebra.map e.symm.toIsometry a, ?_⟩
  have hright :
      e.toIsometry.comp e.symm.toIsometry =
        QuadraticMap.Isometry.id (QuadraticForm.dualProd K W) := by
    ext v <;> simp [QuadraticMap.Isometry.comp_apply, e.apply_symm_apply]
  have hmap :
      CliffordAlgebra.map e.toIsometry (CliffordAlgebra.map e.symm.toIsometry a) =
        CliffordAlgebra.map (e.toIsometry.comp e.symm.toIsometry) a := by
    change
      ((CliffordAlgebra.map e.toIsometry).comp (CliffordAlgebra.map e.symm.toIsometry)) a =
        CliffordAlgebra.map (e.toIsometry.comp e.symm.toIsometry) a
    exact
      congrArg
        (fun φ : CliffordAlgebra (QuadraticForm.dualProd K W) →ₐ[K]
            CliffordAlgebra (QuadraticForm.dualProd K W) => φ a)
        (CliffordAlgebra.map_comp_map (f := e.toIsometry) (g := e.symm.toIsometry))
  change
    splitCliffordAction (K := K) W
      (CliffordAlgebra.map e.toIsometry (CliffordAlgebra.map e.symm.toIsometry a)) = f
  rw [hmap, hright, CliffordAlgebra.map_id]
  simpa using ha
noncomputable def hyperbolicCliffordEquivEnd [FiniteDimensional K V]
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K W)) :
    CliffordAlgebra Q ≃ₐ[K] Module.End K (IsotropicExteriorModel (K := K) W) :=
  AlgEquiv.ofBijective (hyperbolicCliffordAction (K := K) (Q := Q) (W := W) e)
    ⟨hyperbolicCliffordAction_injective (K := K) (Q := Q) (W := W) e,
      hyperbolicCliffordAction_surjective (K := K) (Q := Q) (W := W) e⟩
@[simp]
theorem hyperbolicCliffordEquivEnd_apply [FiniteDimensional K V]
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K W)) (a : CliffordAlgebra Q) :
    hyperbolicCliffordEquivEnd (K := K) (Q := Q) (W := W) e a =
      hyperbolicCliffordAction (K := K) (Q := Q) (W := W) e a :=
  rfl
noncomputable def evenCliffordMap (e : Q.IsometryEquiv (QuadraticForm.dualProd K W)) :
    CliffordAlgebra.even Q →ₐ[K] CliffordAlgebra.even (QuadraticForm.dualProd K W) where
  toFun a := ⟨CliffordAlgebra.map e.toIsometry a.1,
    cliffordMap_mem_evenOdd_zero (K := K) e a.2⟩
  map_zero' := by
    ext
    simp
  map_add' := by
    intro a b
    ext
    simp [map_add]
  map_one' := by
    ext
    simp
  map_mul' := by
    intro a b
    ext
    simp [map_mul]
  commutes' := by
    intro r
    ext
    simp
omit [Invertible (2 : K)] in
/-- The transported even Clifford map is surjective. -/
theorem evenCliffordMap_surjective (e : Q.IsometryEquiv (QuadraticForm.dualProd K W)) :
    Function.Surjective (evenCliffordMap (K := K) (Q := Q) (W := W) e) := by
  intro a
  refine ⟨⟨CliffordAlgebra.map e.symm.toIsometry a.1,
      cliffordMap_mem_evenOdd_zero (K := K) e.symm a.2⟩, ?_⟩
  ext
  have hright :
      e.toIsometry.comp e.symm.toIsometry =
        QuadraticMap.Isometry.id (QuadraticForm.dualProd K W) := by
    ext v <;> simp [QuadraticMap.Isometry.comp_apply, e.apply_symm_apply]
  have hmap :
      CliffordAlgebra.map e.toIsometry (CliffordAlgebra.map e.symm.toIsometry a.1) =
        CliffordAlgebra.map (e.toIsometry.comp e.symm.toIsometry) a.1 := by
    change
      ((CliffordAlgebra.map e.toIsometry).comp (CliffordAlgebra.map e.symm.toIsometry)) a.1 =
        CliffordAlgebra.map (e.toIsometry.comp e.symm.toIsometry) a.1
    exact congrArg (fun φ => φ a.1) (CliffordAlgebra.map_comp_map (f := e.toIsometry)
      (g := e.symm.toIsometry))
  change
    CliffordAlgebra.map e.toIsometry (CliffordAlgebra.map e.symm.toIsometry a.1) = a.1
  rw [hmap, hright, CliffordAlgebra.map_id]
  rfl
omit [Invertible (2 : K)] in
/-- The transported even Clifford map is injective. -/
theorem evenCliffordMap_injective (e : Q.IsometryEquiv (QuadraticForm.dualProd K W)) :
    Function.Injective (evenCliffordMap (K := K) (Q := Q) (W := W) e) := by
  intro a b h
  apply Subtype.ext
  have hval :
      CliffordAlgebra.map e.toIsometry a.1 = CliffordAlgebra.map e.toIsometry b.1 :=
    congrArg Subtype.val h
  have hback := congrArg (CliffordAlgebra.map e.symm.toIsometry) hval
  have hleft :
      e.symm.toIsometry.comp e.toIsometry = QuadraticMap.Isometry.id Q := by
    ext v
    simp [QuadraticMap.Isometry.comp_apply, e.symm_apply_apply]
  have hmapa :
      CliffordAlgebra.map e.symm.toIsometry (CliffordAlgebra.map e.toIsometry a.1) =
        CliffordAlgebra.map (e.symm.toIsometry.comp e.toIsometry) a.1 := by
    change ((CliffordAlgebra.map e.symm.toIsometry).comp (CliffordAlgebra.map e.toIsometry)) a.1 =
      CliffordAlgebra.map (e.symm.toIsometry.comp e.toIsometry) a.1
    exact congrArg (fun φ => φ a.1)
      (CliffordAlgebra.map_comp_map (f := e.symm.toIsometry) (g := e.toIsometry))
  have hmapb :
      CliffordAlgebra.map e.symm.toIsometry (CliffordAlgebra.map e.toIsometry b.1) =
        CliffordAlgebra.map (e.symm.toIsometry.comp e.toIsometry) b.1 := by
    change ((CliffordAlgebra.map e.symm.toIsometry).comp (CliffordAlgebra.map e.toIsometry)) b.1 =
      CliffordAlgebra.map (e.symm.toIsometry.comp e.toIsometry) b.1
    exact congrArg (fun φ => φ b.1)
      (CliffordAlgebra.map_comp_map (f := e.symm.toIsometry) (g := e.toIsometry))
  rw [hmapa, hmapb, hleft, CliffordAlgebra.map_id] at hback
  exact hback
noncomputable def evenHyperbolicCliffordAction (e : Q.IsometryEquiv (QuadraticForm.dualProd K W)) :
    CliffordAlgebra.even Q →ₐ[K] Module.End K (evenExteriorSubmodule (K := K) W) :=
  (evenSplitCliffordAction (K := K) W).comp (evenCliffordMap (K := K) (Q := Q) (W := W) e)
noncomputable def oddHyperbolicCliffordAction (e : Q.IsometryEquiv (QuadraticForm.dualProd K W)) :
    CliffordAlgebra.even Q →ₐ[K] Module.End K (oddExteriorSubmodule (K := K) W) :=
  (oddSplitCliffordAction (K := K) W).comp (evenCliffordMap (K := K) (Q := Q) (W := W) e)
noncomputable abbrev evenHyperbolicCliffordModule (e : Q.IsometryEquiv (QuadraticForm.dualProd K W)) :
    Module (CliffordAlgebra.even Q) (evenExteriorSubmodule (K := K) W) :=
  Module.compHom (evenExteriorSubmodule (K := K) W)
    (evenHyperbolicCliffordAction (K := K) (Q := Q) (W := W) e).toRingHom
noncomputable abbrev oddHyperbolicCliffordModule (e : Q.IsometryEquiv (QuadraticForm.dualProd K W)) :
    Module (CliffordAlgebra.even Q) (oddExteriorSubmodule (K := K) W) :=
  Module.compHom (oddExteriorSubmodule (K := K) W)
    (oddHyperbolicCliffordAction (K := K) (Q := Q) (W := W) e).toRingHom
noncomputable def evenHyperbolicCliffordActionProd
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K W)) :
    CliffordAlgebra.even Q →ₐ[K]
      Module.End K (evenExteriorSubmodule (K := K) W) ×
        Module.End K (oddExteriorSubmodule (K := K) W) :=
  (evenHyperbolicCliffordAction (K := K) (Q := Q) (W := W) e).prod
    (oddHyperbolicCliffordAction (K := K) (Q := Q) (W := W) e)
@[simp]
theorem evenHyperbolicClifford_smul_def (e : Q.IsometryEquiv (QuadraticForm.dualProd K W))
    (a : CliffordAlgebra.even Q) (x : evenExteriorSubmodule (K := K) W) :
    letI := evenHyperbolicCliffordModule (K := K) (Q := Q) (W := W) e
    a • x = evenHyperbolicCliffordAction (K := K) (Q := Q) (W := W) e a x := rfl
@[simp]
theorem oddHyperbolicClifford_smul_def (e : Q.IsometryEquiv (QuadraticForm.dualProd K W))
    (a : CliffordAlgebra.even Q) (x : oddExteriorSubmodule (K := K) W) :
    letI := oddHyperbolicCliffordModule (K := K) (Q := Q) (W := W) e
    a • x = oddHyperbolicCliffordAction (K := K) (Q := Q) (W := W) e a x := rfl
theorem evenHyperbolicCliffordActionProd_surjective [FiniteDimensional K V]
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K W)) :
    Function.Surjective (evenHyperbolicCliffordActionProd (K := K) (Q := Q) (W := W) e) := by
  intro f
  obtain ⟨aSplit, haSplit⟩ := evenSplitCliffordActionProd_surjective (K := K) (W := W) f
  obtain ⟨a, ha⟩ := evenCliffordMap_surjective (K := K) (Q := Q) (W := W) e aSplit
  have hEven : evenSplitCliffordAction (K := K) W aSplit = f.1 := congrArg Prod.fst haSplit
  have hOdd : oddSplitCliffordAction (K := K) W aSplit = f.2 := congrArg Prod.snd haSplit
  refine ⟨a, Prod.ext ?_ ?_⟩
  · ext x
    simpa [evenHyperbolicCliffordActionProd, evenHyperbolicCliffordAction, ha] using
      congrArg (fun g : Module.End K (evenExteriorSubmodule (K := K) W) => g x) hEven
  · ext x
    simpa [evenHyperbolicCliffordActionProd, oddHyperbolicCliffordAction, ha] using
      congrArg (fun g : Module.End K (oddExteriorSubmodule (K := K) W) => g x) hOdd
theorem evenHyperbolicCliffordActionProd_injective [FiniteDimensional K V]
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K W)) :
    Function.Injective (evenHyperbolicCliffordActionProd (K := K) (Q := Q) (W := W) e) := by
  intro a b h
  apply evenCliffordMap_injective (K := K) (Q := Q) (W := W) e
  apply evenSplitCliffordActionProd_injective (K := K) (W := W)
  refine Prod.ext ?_ ?_
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h
noncomputable def evenHyperbolicCliffordEquivProdEnd [FiniteDimensional K V]
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K W)) :
    CliffordAlgebra.even Q ≃ₐ[K]
      Module.End K (evenExteriorSubmodule (K := K) W) ×
        Module.End K (oddExteriorSubmodule (K := K) W) :=
  AlgEquiv.ofBijective (evenHyperbolicCliffordActionProd (K := K) (Q := Q) (W := W) e)
    ⟨evenHyperbolicCliffordActionProd_injective (K := K) (Q := Q) (W := W) e,
      evenHyperbolicCliffordActionProd_surjective (K := K) (Q := Q) (W := W) e⟩
@[simp]
theorem evenHyperbolicCliffordEquivProdEnd_apply [FiniteDimensional K V]
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K W)) (a : CliffordAlgebra.even Q) :
    evenHyperbolicCliffordEquivProdEnd (K := K) (Q := Q) (W := W) e a =
      evenHyperbolicCliffordActionProd (K := K) (Q := Q) (W := W) e a :=
  rfl
def hyperbolicSpinRepresentation (e : Q.IsometryEquiv (QuadraticForm.dualProd K W)) :
    spinGroup Q →* Module.End K (IsotropicExteriorModel (K := K) W) :=
  (hyperbolicCliffordAction (K := K) (W := W) e).toMonoidHom.comp (SubmonoidClass.subtype (spinGroup Q))
@[simp]
theorem hyperbolicSpinRepresentation_apply
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K W))
    (g : spinGroup Q) :
    hyperbolicSpinRepresentation (K := K) (W := W) e g =
      hyperbolicCliffordAction (K := K) (W := W) e g := rfl
abbrev hyperbolicMulAction (e : Q.IsometryEquiv (QuadraticForm.dualProd K W)) :
    MulAction (spinGroup Q) (IsotropicExteriorModel (K := K) W) :=
  MulAction.compHom (IsotropicExteriorModel (K := K) W)
    (hyperbolicSpinRepresentation (K := K) (W := W) e)
theorem hyperbolicSpinRepresentation_mem_evenExteriorSubmodule
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K W))
    {g : spinGroup Q}
    {x : IsotropicExteriorModel (K := K) W} (hx : x ∈ evenExteriorSubmodule (K := K) W) :
    hyperbolicSpinRepresentation (K := K) (W := W) e g x ∈ evenExteriorSubmodule (K := K) W := by
  simpa [hyperbolicSpinRepresentation, hyperbolicCliffordAction] using
    splitCliffordAction_mem_evenExteriorSubmodule (K := K) (W := W)
      (a := CliffordAlgebra.map e.toIsometry (g : CliffordAlgebra Q))
      (cliffordMap_mem_evenOdd_zero (K := K) e (spinGroup.mem_even g.property)) hx
theorem hyperbolicSpinRepresentation_mem_oddExteriorSubmodule
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K W))
    {g : spinGroup Q}
    {x : IsotropicExteriorModel (K := K) W} (hx : x ∈ oddExteriorSubmodule (K := K) W) :
    hyperbolicSpinRepresentation (K := K) (W := W) e g x ∈ oddExteriorSubmodule (K := K) W := by
  simpa [hyperbolicSpinRepresentation, hyperbolicCliffordAction] using
    splitCliffordAction_mem_oddExteriorSubmodule (K := K) (W := W)
      (a := CliffordAlgebra.map e.toIsometry (g : CliffordAlgebra Q))
      (cliffordMap_mem_evenOdd_zero (K := K) e (spinGroup.mem_even g.property)) hx
noncomputable def evenHyperbolicSpinRepresentation
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K W)) :
    spinGroup Q →* Module.End K (evenExteriorSubmodule (K := K) W) where
  toFun g :=
    LinearMap.restrict (hyperbolicSpinRepresentation (K := K) (W := W) e g)
      (fun x hx => hyperbolicSpinRepresentation_mem_evenExteriorSubmodule (K := K) (W := W) e hx)
  map_one' := by
    ext x
    simp [LinearMap.restrict_apply]
  map_mul' g h := by
    ext x
    simp [LinearMap.restrict_apply]
noncomputable def oddHyperbolicSpinRepresentation
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K W)) :
    spinGroup Q →* Module.End K (oddExteriorSubmodule (K := K) W) where
  toFun g :=
    LinearMap.restrict (hyperbolicSpinRepresentation (K := K) (W := W) e g)
      (fun x hx => hyperbolicSpinRepresentation_mem_oddExteriorSubmodule (K := K) (W := W) e hx)
  map_one' := by
    ext x
    simp [LinearMap.restrict_apply]
  map_mul' g h := by
    ext x
    simp [LinearMap.restrict_apply]
section SplitTransport
variable [FiniteDimensional K V]
variable {U : Submodule K V}
noncomputable def hyperbolicCliffordActionOfIsCompl
    (hQ : Q.Nondegenerate) (hW : Q.IsTotallyIsotropic W)
    (hsplit : Module.finrank K V = 2 * Module.finrank K W) (hWU : IsCompl W U) :
    CliffordAlgebra Q →ₐ[K] Module.End K (IsotropicExteriorModel (K := K) W) :=
  hyperbolicCliffordAction (K := K) (W := W)
    (QuadraticForm.splitIsometryEquivOfIsCompl
      (K := K) (Q := Q) (W := W) (U := U) hQ hW hsplit hWU)
noncomputable abbrev hyperbolicModuleOfIsCompl
    (hQ : Q.Nondegenerate) (hW : Q.IsTotallyIsotropic W)
    (hsplit : Module.finrank K V = 2 * Module.finrank K W) (hWU : IsCompl W U) :
    Module (CliffordAlgebra Q) (IsotropicExteriorModel (K := K) W) :=
  hyperbolicModule (K := K) (W := W)
    (QuadraticForm.splitIsometryEquivOfIsCompl
      (K := K) (Q := Q) (W := W) (U := U) hQ hW hsplit hWU)
noncomputable def hyperbolicSpinRepresentationOfIsCompl
    (hQ : Q.Nondegenerate) (hW : Q.IsTotallyIsotropic W)
    (hsplit : Module.finrank K V = 2 * Module.finrank K W) (hWU : IsCompl W U) :
    spinGroup Q →* Module.End K (IsotropicExteriorModel (K := K) W) :=
  hyperbolicSpinRepresentation (K := K) (W := W)
    (QuadraticForm.splitIsometryEquivOfIsCompl
      (K := K) (Q := Q) (W := W) (U := U) hQ hW hsplit hWU)
noncomputable abbrev hyperbolicMulActionOfIsCompl
    (hQ : Q.Nondegenerate) (hW : Q.IsTotallyIsotropic W)
    (hsplit : Module.finrank K V = 2 * Module.finrank K W) (hWU : IsCompl W U) :
    MulAction (spinGroup Q) (IsotropicExteriorModel (K := K) W) :=
  hyperbolicMulAction (K := K) (W := W)
    (QuadraticForm.splitIsometryEquivOfIsCompl
      (K := K) (Q := Q) (W := W) (U := U) hQ hW hsplit hWU)
@[simp]
theorem hyperbolicCliffordActionOfIsCompl_apply_ι
    (hQ : Q.Nondegenerate) (hW : Q.IsTotallyIsotropic W)
    (hsplit : Module.finrank K V = 2 * Module.finrank K W) (hWU : IsCompl W U)
    (v : V) (x : IsotropicExteriorModel (K := K) W) :
    hyperbolicCliffordActionOfIsCompl (K := K) (Q := Q) (W := W) (U := U)
        hQ hW hsplit hWU (CliffordAlgebra.ι Q v) x =
      splitGeneratorAction (K := K) W
        (QuadraticForm.splitIsometryEquivOfIsCompl
          (K := K) (Q := Q) (W := W) (U := U) hQ hW hsplit hWU v) x := by
  exact hyperbolicCliffordAction_apply_ι
    (K := K) (Q := Q) (W := W)
    (e := QuadraticForm.splitIsometryEquivOfIsCompl
      (K := K) (Q := Q) (W := W) (U := U) hQ hW hsplit hWU)
    v x
@[simp]
theorem hyperbolicCliffordActionOfIsCompl_sq_apply
    (hQ : Q.Nondegenerate) (hW : Q.IsTotallyIsotropic W)
    (hsplit : Module.finrank K V = 2 * Module.finrank K W) (hWU : IsCompl W U)
    (v : V) (x : IsotropicExteriorModel (K := K) W) :
    hyperbolicCliffordActionOfIsCompl (K := K) (Q := Q) (W := W) (U := U)
        hQ hW hsplit hWU (CliffordAlgebra.ι Q v)
        (hyperbolicCliffordActionOfIsCompl (K := K) (Q := Q) (W := W) (U := U)
          hQ hW hsplit hWU (CliffordAlgebra.ι Q v) x) =
      Q v • x := by
  exact hyperbolicCliffordAction_sq_apply
    (K := K) (Q := Q) (W := W)
    (e := QuadraticForm.splitIsometryEquivOfIsCompl
      (K := K) (Q := Q) (W := W) (U := U) hQ hW hsplit hWU)
    v x
theorem splitCliffordAction_eq_smul_exteriorMap_of_spinSpecialOrthogonalRepresentation_eq
    {W : Submodule K V} [FiniteDimensional K W]
    (s : spinGroup (QuadraticForm.dualProd K W)) (g : W ≃ₗ[K] W)
    (hs : spinSpecialOrthogonalRepresentationFiniteDimensional
          (Q := QuadraticForm.dualProd K W) s =
        dualProdSpecialOrthogonalOfLinearEquiv (K := K) g) :
    ∃ c : K,
      splitCliffordAction (K := K) W (s : CliffordAlgebra (QuadraticForm.dualProd K W)) =
        c • (ExteriorAlgebra.map (g : W →ₗ[K] W)).toLinearMap := by
  let Qd : QuadraticForm K (Module.Dual K W × W) := QuadraticForm.dualProd K W
  let A : Module.End K (IsotropicExteriorModel (K := K) W) :=
    splitCliffordAction (K := K) W (s : CliffordAlgebra Qd)
  have hmul (a : CliffordAlgebra Qd) :
      spinConjAlgEquiv (Q := Qd) s a * (s : CliffordAlgebra Qd) =
        (s : CliffordAlgebra Qd) * a := by
    rw [spinConjAlgEquiv_apply, ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct]
    have hunit :
        (((↑((spinGroup.toUnits s)⁻¹) : (CliffordAlgebra Qd)ˣ) : CliffordAlgebra Qd) *
          (s : CliffordAlgebra Qd)) = 1 := by
      change
        ((((spinGroup.toUnits s)⁻¹) * spinGroup.toUnits s : (CliffordAlgebra Qd)ˣ) :
          CliffordAlgebra Qd) = 1
      simp
    calc
      (s : CliffordAlgebra Qd) * a *
            ((↑((spinGroup.toUnits s)⁻¹) : (CliffordAlgebra Qd)ˣ) : CliffordAlgebra Qd) *
              (s : CliffordAlgebra Qd)
          = (s : CliffordAlgebra Qd) * a *
              ((((↑((spinGroup.toUnits s)⁻¹) : (CliffordAlgebra Qd)ˣ) : CliffordAlgebra Qd) *
                (s : CliffordAlgebra Qd))) := by
                  rw [mul_assoc]
      _ = (s : CliffordAlgebra Qd) * a * 1 := by rw [hunit]
      _ = (s : CliffordAlgebra Qd) * a := by simp
  have hsplitdual (d : Module.Dual K W) (y : IsotropicExteriorModel (K := K) W) :
      splitCliffordAction (K := K) W (CliffordAlgebra.ι Qd (d, (0 : W))) y =
        contractionAction (K := K) W d y := by
    simpa [Qd, splitGeneratorAction] using
      (splitCliffordAction_apply_ι (K := K) (W := W) (x := (d, (0 : W))) (y := y))
  have hsplitprimal (w : W) (y : IsotropicExteriorModel (K := K) W) :
      splitCliffordAction (K := K) W (CliffordAlgebra.ι Qd ((0 : Module.Dual K W), w)) y =
        wedgeAction (K := K) W w y := by
    simpa [Qd, splitGeneratorAction] using
      (splitCliffordAction_apply_ι (K := K) (W := W) (x := ((0 : Module.Dual K W), w)) (y := y))
  have hdual :
      ∀ d : Module.Dual K W, contractionAction (K := K) W d (A 1) = 0 := by
    intro d
    have hd_aux :
        (dualProdSpecialOrthogonalOfLinearEquiv (K := K) g).1 (g.dualMap d, (0 : W)) = (d, 0) := by
      rw [dualProdSpecialOrthogonalOfLinearEquiv_apply]
      apply Prod.ext
      · ext x
        simp
      · simp
    have hd :
        spinLinearRepresentation (Q := Qd) s (g.dualMap d, (0 : W)) = (d, 0) := by
      have h :=
        congrArg (fun e : Qd.specialOrthogonalGroup => e.1 (g.dualMap d, (0 : W))) hs
      simpa [Qd, spinLinearRepresentation_apply,
        coe_spinSpecialOrthogonalRepresentationFiniteDimensional,
        spinIsometryRepresentation_apply, spinIsometryEquiv_apply] using h.trans hd_aux
    have hιd :
        spinConjAlgEquiv (Q := Qd) s
            (CliffordAlgebra.ι Qd (g.dualMap d, (0 : W))) =
          CliffordAlgebra.ι Qd (d, (0 : W)) := by
      rw [spinConjAlgEquiv_apply,
        ← spinLinearEquiv_ι (Q := Qd) s (g.dualMap d, (0 : W)),
        ← spinLinearRepresentation_apply (Q := Qd) s, hd]
    calc
      contractionAction (K := K) W d (A 1)
          = splitCliffordAction (K := K) W
              (CliffordAlgebra.ι Qd (d, (0 : W))) (A 1) := by
                rw [hsplitdual]
      _ = splitCliffordAction (K := K) W
            (spinConjAlgEquiv (Q := Qd) s
              (CliffordAlgebra.ι Qd (g.dualMap d, (0 : W)))) (A 1) := by
              rw [hιd]
      _ = splitCliffordAction (K := K) W
            (spinConjAlgEquiv (Q := Qd) s
                (CliffordAlgebra.ι Qd (g.dualMap d, (0 : W))) *
              (s : CliffordAlgebra Qd)) 1 := by
              simp [A, map_mul]
      _ = splitCliffordAction (K := K) W
            ((s : CliffordAlgebra Qd) *
              CliffordAlgebra.ι Qd (g.dualMap d, (0 : W))) 1 := by
              rw [hmul]
      _ = A (splitCliffordAction (K := K) W
            (CliffordAlgebra.ι Qd (g.dualMap d, (0 : W))) 1) := by
              simp [A, map_mul]
      _ = 0 := by
              rw [hsplitdual]
              simpa using congrArg A
                (contractionAction_algebraMap (K := K) (W := W) (d := g.dualMap d)
                  (r := (1 : K)))
  obtain ⟨c, hc⟩ :=
    eq_algebraMap_of_forall_contractionAction_eq_zero
      (K := K) (V := V) (W := W) (x := A 1) hdual
  have hwedge :
      ∀ w x,
        A (wedgeAction (K := K) W w x) =
          wedgeAction (K := K) W (g w) (A x) := by
    intro w x
    have hw_aux :
        (dualProdSpecialOrthogonalOfLinearEquiv (K := K) g).1
          ((0 : Module.Dual K W), w) = (0, g w) := by
      rw [dualProdSpecialOrthogonalOfLinearEquiv_apply]
      simp
    have hw :
        spinLinearRepresentation (Q := Qd) s ((0 : Module.Dual K W), w) = (0, g w) := by
      have h :=
        congrArg (fun e : Qd.specialOrthogonalGroup => e.1 ((0 : Module.Dual K W), w)) hs
      simpa [Qd, spinLinearRepresentation_apply,
        coe_spinSpecialOrthogonalRepresentationFiniteDimensional,
        spinIsometryRepresentation_apply, spinIsometryEquiv_apply] using h.trans hw_aux
    have hιw :
        spinConjAlgEquiv (Q := Qd) s
            (CliffordAlgebra.ι Qd ((0 : Module.Dual K W), w)) =
          CliffordAlgebra.ι Qd (0, g w) := by
      rw [spinConjAlgEquiv_apply,
        ← spinLinearEquiv_ι (Q := Qd) s ((0 : Module.Dual K W), w),
        ← spinLinearRepresentation_apply (Q := Qd) s, hw]
    calc
      A (wedgeAction (K := K) W w x)
          = splitCliffordAction (K := K) W
              ((s : CliffordAlgebra Qd) *
                CliffordAlgebra.ι Qd ((0 : Module.Dual K W), w)) x := by
                  rw [← hsplitprimal]
                  simp [A, map_mul]
      _ = splitCliffordAction (K := K) W
            (spinConjAlgEquiv (Q := Qd) s
                (CliffordAlgebra.ι Qd ((0 : Module.Dual K W), w)) *
              (s : CliffordAlgebra Qd)) x := by
              rw [hmul]
      _ = wedgeAction (K := K) W (g w) (A x) := by
              rw [hιw]
              rw [← hsplitprimal]
              simp [A, map_mul]
  let b := Module.finBasis K W
  refine ⟨c, ?_⟩
  exact eq_smul_exteriorMap_of_map_one_and_wedgeAction
    (K := K) (V := V) (W := W) b (g : W →ₗ[K] W) A c hc hwedge
theorem splitCliffordAction_eq_units_smul_exteriorMap_of_spinSpecialOrthogonalRepresentation_eq
    {W : Submodule K V} [FiniteDimensional K W]
    (s : spinGroup (QuadraticForm.dualProd K W)) (g : W ≃ₗ[K] W)
    (hs : spinSpecialOrthogonalRepresentationFiniteDimensional
          (Q := QuadraticForm.dualProd K W) s =
        dualProdSpecialOrthogonalOfLinearEquiv (K := K) g) :
    ∃ c : Kˣ,
      splitCliffordAction (K := K) W (s : CliffordAlgebra (QuadraticForm.dualProd K W)) =
        (c : K) • (ExteriorAlgebra.map (g : W →ₗ[K] W)).toLinearMap := by
  let Qd : QuadraticForm K (Module.Dual K W × W) := QuadraticForm.dualProd K W
  obtain ⟨c, hc⟩ :=
    splitCliffordAction_eq_smul_exteriorMap_of_spinSpecialOrthogonalRepresentation_eq
      (K := K) (V := V) s g hs
  have haction_ne_zero :
      splitCliffordAction (K := K) W (s : CliffordAlgebra Qd) ≠ 0 := by
    intro hzero
    have hinv :
        splitCliffordAction (K := K) W
              ((((spinGroup.toUnits s)⁻¹ : (CliffordAlgebra Qd)ˣ) :
                CliffordAlgebra Qd)) *
            splitCliffordAction (K := K) W (s : CliffordAlgebra Qd) =
          1 := by
      rw [← map_mul]
      change splitCliffordAction (K := K) W
          ((((spinGroup.toUnits s)⁻¹ * spinGroup.toUnits s : (CliffordAlgebra Qd)ˣ) :
            CliffordAlgebra Qd)) = 1
      simp
    have hzero_one : (0 : Module.End K (IsotropicExteriorModel (K := K) W)) = 1 := by
      simpa [hzero] using hinv
    have hzero_one_apply :
        (0 : IsotropicExteriorModel (K := K) W) = 1 :=
      congrArg (fun f : Module.End K (IsotropicExteriorModel (K := K) W) => f 1) hzero_one
    exact zero_ne_one hzero_one_apply
  have hc_ne : c ≠ 0 := by
    intro hc0
    apply haction_ne_zero
    simpa [Qd, hc0] using hc
  exact ⟨Units.mk0 c hc_ne, by simpa [Qd] using hc⟩
theorem splitCliffordAction_topExteriorCoeff_pairing_of_units_smul_exteriorMap
    {W : Submodule K V} [FiniteDimensional K W]
    (s : spinGroup (QuadraticForm.dualProd K W)) (g : W ≃ₗ[K] W) (c : Kˣ)
    (hc :
      splitCliffordAction (K := K) W
          (s : CliffordAlgebra (QuadraticForm.dualProd K W)) =
        (c : K) • (ExteriorAlgebra.map (g : W →ₗ[K] W)).toLinearMap) :
    (c : K) *
      ExteriorAlgebra.topExteriorCoeff (K := K) (M := W)
        (splitCliffordAction (K := K) W
          (s : CliffordAlgebra (QuadraticForm.dualProd K W))
          (ExteriorAlgebra.topExteriorGenerator (K := K) (M := W))) =
      1 := by
  let Qd : QuadraticForm K (Module.Dual K W × W) := QuadraticForm.dualProd K W
  let ρ := splitCliffordAction (K := K) W
  let top := ExteriorAlgebra.topExteriorGenerator (K := K) (M := W)
  have hstar_reverse :
      star (s : CliffordAlgebra Qd) =
        CliffordAlgebra.reverse (Q := Qd) (s : CliffordAlgebra Qd) := by
    rw [CliffordAlgebra.star_def, spinGroup.involute_eq s.prop]
  have hreverse_mul :
      CliffordAlgebra.reverse (Q := Qd) (s : CliffordAlgebra Qd) *
          (s : CliffordAlgebra Qd) =
        1 := by
    rw [← hstar_reverse]
    exact spinGroup.coe_star_mul_self s
  have hunit_action :
      ρ (CliffordAlgebra.reverse (Q := Qd) (s : CliffordAlgebra Qd))
          (ρ (s : CliffordAlgebra Qd) (1 : IsotropicExteriorModel (K := K) W)) =
        (1 : IsotropicExteriorModel (K := K) W) := by
    calc
      ρ (CliffordAlgebra.reverse (Q := Qd) (s : CliffordAlgebra Qd))
          (ρ (s : CliffordAlgebra Qd) (1 : IsotropicExteriorModel (K := K) W)) =
          ρ (CliffordAlgebra.reverse (Q := Qd) (s : CliffordAlgebra Qd) *
              (s : CliffordAlgebra Qd)) (1 : IsotropicExteriorModel (K := K) W) := by
            simp [ρ, map_mul]
      _ = 1 := by
            rw [hreverse_mul]
            simp [ρ]
  have hpair_unit :
      ExteriorAlgebra.topExteriorPairing (K := K) (M := W)
          (ρ (s : CliffordAlgebra Qd) (1 : IsotropicExteriorModel (K := K) W))
          (ρ (s : CliffordAlgebra Qd) top) =
        1 := by
    calc
      ExteriorAlgebra.topExteriorPairing (K := K) (M := W)
          (ρ (s : CliffordAlgebra Qd) (1 : IsotropicExteriorModel (K := K) W))
          (ρ (s : CliffordAlgebra Qd) top) =
        ExteriorAlgebra.topExteriorPairing (K := K) (M := W)
          (ρ (CliffordAlgebra.reverse (Q := Qd) (s : CliffordAlgebra Qd))
            (ρ (s : CliffordAlgebra Qd) (1 : IsotropicExteriorModel (K := K) W)))
          top := by
            simpa [ρ] using
              (topExteriorPairing_splitCliffordAction_reverse_left
                (K := K) (W := W) (a := (s : CliffordAlgebra Qd))
                (x := ρ (s : CliffordAlgebra Qd)
                  (1 : IsotropicExteriorModel (K := K) W)) (y := top)).symm
      _ = 1 := by
            rw [hunit_action]
            simp [top, ExteriorAlgebra.topExteriorPairing]
  have hbottom :
      ρ (s : CliffordAlgebra Qd) (1 : IsotropicExteriorModel (K := K) W) =
        (c : K) • (1 : IsotropicExteriorModel (K := K) W) := by
    have h := congrArg
      (fun f : Module.End K (IsotropicExteriorModel (K := K) W) =>
        f (1 : IsotropicExteriorModel (K := K) W)) hc
    simpa [ρ, LinearMap.smul_apply] using h
  calc
    (c : K) *
      ExteriorAlgebra.topExteriorCoeff (K := K) (M := W)
        (splitCliffordAction (K := K) W
          (s : CliffordAlgebra (QuadraticForm.dualProd K W))
          (ExteriorAlgebra.topExteriorGenerator (K := K) (M := W))) =
        ExteriorAlgebra.topExteriorPairing (K := K) (M := W)
          ((c : K) • (1 : IsotropicExteriorModel (K := K) W))
          (ρ (s : CliffordAlgebra Qd) top) := by
          symm
          calc
            ExteriorAlgebra.topExteriorPairing (K := K) (M := W)
                ((c : K) • (1 : IsotropicExteriorModel (K := K) W))
                (ρ (s : CliffordAlgebra Qd) top) =
              (c : K) * ExteriorAlgebra.topExteriorPairing (K := K) (M := W)
                (1 : IsotropicExteriorModel (K := K) W) (ρ (s : CliffordAlgebra Qd) top) := by
                  simp
            _ =
              (c : K) *
                ExteriorAlgebra.topExteriorCoeff (K := K) (M := W)
                  (splitCliffordAction (K := K) W
                    (s : CliffordAlgebra (QuadraticForm.dualProd K W))
                    (ExteriorAlgebra.topExteriorGenerator (K := K) (M := W))) := by
                  simp [ExteriorAlgebra.topExteriorPairing, ρ, top]
    _ = ExteriorAlgebra.topExteriorPairing (K := K) (M := W)
          (ρ (s : CliffordAlgebra Qd) (1 : IsotropicExteriorModel (K := K) W))
          (ρ (s : CliffordAlgebra Qd) top) := by
          rw [hbottom]
    _ = 1 := hpair_unit
theorem exists_det_eq_sq_of_spinSpecialOrthogonalRepresentation_eq_of_topExteriorCoeff_pairing
    {W : Submodule K V} [FiniteDimensional K W]
    (s : spinGroup (QuadraticForm.dualProd K W)) (g : W ≃ₗ[K] W)
    (hs : spinSpecialOrthogonalRepresentationFiniteDimensional
          (Q := QuadraticForm.dualProd K W) s =
        dualProdSpecialOrthogonalOfLinearEquiv (K := K) g)
    (hpair :
      ∀ c : Kˣ,
        splitCliffordAction (K := K) W
            (s : CliffordAlgebra (QuadraticForm.dualProd K W)) =
          (c : K) • (ExteriorAlgebra.map (g : W →ₗ[K] W)).toLinearMap →
        (c : K) *
          ExteriorAlgebra.topExteriorCoeff (K := K) (M := W)
            (splitCliffordAction (K := K) W
              (s : CliffordAlgebra (QuadraticForm.dualProd K W))
              (ExteriorAlgebra.topExteriorGenerator (K := K) (M := W))) =
          1) :
    ∃ u : Kˣ, LinearEquiv.det g = u ^ 2 := by
  obtain ⟨c, hc⟩ :=
    splitCliffordAction_eq_units_smul_exteriorMap_of_spinSpecialOrthogonalRepresentation_eq
      (K := K) (V := V) s g hs
  have htop :
      ExteriorAlgebra.topExteriorCoeff (K := K) (M := W)
        (splitCliffordAction (K := K) W
          (s : CliffordAlgebra (QuadraticForm.dualProd K W))
          (ExteriorAlgebra.topExteriorGenerator (K := K) (M := W))) =
        (c : K) * ↑(LinearEquiv.det g) := by
    calc
      ExteriorAlgebra.topExteriorCoeff (K := K) (M := W)
          (splitCliffordAction (K := K) W
            (s : CliffordAlgebra (QuadraticForm.dualProd K W))
            (ExteriorAlgebra.topExteriorGenerator (K := K) (M := W))) =
          ExteriorAlgebra.topExteriorCoeff (K := K) (M := W)
            (((c : K) • (ExteriorAlgebra.map (g : W →ₗ[K] W)).toLinearMap)
              (ExteriorAlgebra.topExteriorGenerator (K := K) (M := W))) := by
            rw [hc]
      _ = (c : K) *
          ExteriorAlgebra.topExteriorCoeff (K := K) (M := W)
            (ExteriorAlgebra.map (g : W →ₗ[K] W)
              (ExteriorAlgebra.topExteriorGenerator (K := K) (M := W))) := by
            simp [LinearMap.smul_apply]
      _ = (c : K) * ↑(LinearEquiv.det g) := by
            rw [ExteriorAlgebra.topExteriorCoeff_map_topExteriorGenerator]
  have hnorm := hpair c hc
  rw [htop] at hnorm
  refine ⟨c⁻¹, ?_⟩
  apply Units.ext
  have hdet :
      ((LinearEquiv.det g : Kˣ) : K) = ((c⁻¹ ^ 2 : Kˣ) : K) := by
    have hc_ne : (c : K) ≠ 0 := c.ne_zero
    have hnorm' : (c : K) ^ 2 * ((LinearEquiv.det g : Kˣ) : K) = 1 := by
      simpa [pow_two, mul_assoc] using hnorm
    calc
      ((LinearEquiv.det g : Kˣ) : K) =
          1 / ((c : K) ^ 2) := by
            rw [eq_div_iff (pow_ne_zero 2 hc_ne)]
            simpa [mul_comm] using hnorm'
      _ = ((c⁻¹ ^ 2 : Kˣ) : K) := by
            simp [pow_two]
  exact hdet
theorem exists_det_eq_sq_of_spinSpecialOrthogonalRepresentation_eq
    {W : Submodule K V} [FiniteDimensional K W]
    (s : spinGroup (QuadraticForm.dualProd K W)) (g : W ≃ₗ[K] W)
    (hs : spinSpecialOrthogonalRepresentationFiniteDimensional
          (Q := QuadraticForm.dualProd K W) s =
        dualProdSpecialOrthogonalOfLinearEquiv (K := K) g) :
    ∃ u : Kˣ, LinearEquiv.det g = u ^ 2 :=
  exists_det_eq_sq_of_spinSpecialOrthogonalRepresentation_eq_of_topExteriorCoeff_pairing
    (K := K) (V := V) s g hs
    (fun c hc =>
      splitCliffordAction_topExteriorCoeff_pairing_of_units_smul_exteriorMap
        (K := K) (V := V) s g c hc)
theorem dualProdSpecialOrthogonalOfLinearEquiv_mem_spin_range_iff_exists_det_eq_sq
    {W : Submodule K V} [FiniteDimensional K W]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K W) (i : ι) (g : W ≃ₗ[K] W) :
    dualProdSpecialOrthogonalOfLinearEquiv (K := K) g ∈
        MonoidHom.range
          (spinSpecialOrthogonalRepresentationFiniteDimensional
            (Q := QuadraticForm.dualProd K W)) ↔
      ∃ u : Kˣ, LinearEquiv.det g = u ^ 2 := by
  constructor
  · intro h
    rcases h with ⟨s, hs⟩
    exact exists_det_eq_sq_of_spinSpecialOrthogonalRepresentation_eq
      (K := K) (V := V) (W := W) s g hs
  · rintro ⟨u, hdet⟩
    exact dualProdSpecialOrthogonalOfLinearEquiv_mem_spin_range_of_det_eq_sq
      (K := K) (W := W) b i g u hdet
omit [FiniteDimensional K V] [Invertible (2 : K)] in
/-- The determinant of `GL(W)`, reduced modulo the subgroup of square units. -/
noncomputable def linearEquivDetSquareClassHom
    {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W] :
    (W ≃ₗ[K] W) →* Kˣ ⧸ MonoidHom.range (powMonoidHom (α := Kˣ) 2) :=
  (QuotientGroup.mk' (MonoidHom.range (powMonoidHom (α := Kˣ) 2))).comp
    (LinearEquiv.det : (W ≃ₗ[K] W) →* Kˣ)
omit [FiniteDimensional K V] [Invertible (2 : K)] in
@[simp]
theorem linearEquivDetSquareClassHom_apply
    {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (g : W ≃ₗ[K] W) :
    linearEquivDetSquareClassHom (K := K) g =
      (LinearEquiv.det g :
        Kˣ ⧸ MonoidHom.range (powMonoidHom (α := Kˣ) 2)) := rfl
omit [FiniteDimensional K V] [Invertible (2 : K)] in
/-- The determinant square class of `g` is trivial exactly when `det g` is a square unit. -/
theorem linearEquivDetSquareClassHom_eq_one_iff_exists_det_eq_sq
    {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (g : W ≃ₗ[K] W) :
    linearEquivDetSquareClassHom (K := K) g = 1 ↔
      ∃ u : Kˣ, LinearEquiv.det g = u ^ 2 := by
  rw [linearEquivDetSquareClassHom_apply, QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨u, by simpa using hu.symm⟩
  · rintro ⟨u, hu⟩
    exact ⟨u, by simpa using hu.symm⟩
theorem linearEquivDetSquareClassHom_eq_one_iff_mem_spin_range
    {W : Submodule K V} [FiniteDimensional K W]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K W) (i : ι) (g : W ≃ₗ[K] W) :
    linearEquivDetSquareClassHom (K := K) g = 1 ↔
      dualProdSpecialOrthogonalOfLinearEquiv (K := K) g ∈
        MonoidHom.range
          (spinSpecialOrthogonalRepresentationFiniteDimensional
            (Q := QuadraticForm.dualProd K W)) := by
  rw [linearEquivDetSquareClassHom_eq_one_iff_exists_det_eq_sq]
  exact
    (dualProdSpecialOrthogonalOfLinearEquiv_mem_spin_range_iff_exists_det_eq_sq
      (K := K) (V := V) b i g).symm
omit [FiniteDimensional K V] [Invertible (2 : K)] in
/-- On a finite free space with a chosen basis vector, the determinant square-class character on
`GL(W)` is onto the square-class quotient. -/
theorem linearEquivDetSquareClassHom_surjective
    {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K W) (i : ι) :
    Function.Surjective (linearEquivDetSquareClassHom (K := K) (W := W)) := by
  intro q
  refine QuotientGroup.induction_on q ?_
  intro u
  refine ⟨basisScalingLinearEquiv (K := K) (W := W) b (Function.update (1 : ι → Kˣ) i u), ?_⟩
  change
    ((LinearEquiv.det
        (basisScalingLinearEquiv (K := K) (W := W) b (Function.update (1 : ι → Kˣ) i u)) :
      Kˣ ⧸ MonoidHom.range (powMonoidHom (α := Kˣ) 2))) = u
  rw [basisScalingLinearEquiv_det_update]
noncomputable def linearEquivSpinImageSubgroup
    {W : Submodule K V} [FiniteDimensional K W]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (_b : Module.Basis ι K W) (_i : ι) :
    Subgroup (W ≃ₗ[K] W) :=
  Subgroup.comap (dualProdSpecialOrthogonalOfLinearEquivHom (K := K) (W := W))
    (MonoidHom.range
      (spinSpecialOrthogonalRepresentationFiniteDimensional
        (Q := QuadraticForm.dualProd K W)))
theorem linearEquivDetSquareClassHom_ker_eq_spin_image_subgroup
    {W : Submodule K V} [FiniteDimensional K W]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K W) (i : ι) :
    MonoidHom.ker (linearEquivDetSquareClassHom (K := K) (W := W)) =
      linearEquivSpinImageSubgroup (K := K) (V := V) b i := by
  rw [linearEquivSpinImageSubgroup]
  ext g
  change
    linearEquivDetSquareClassHom (K := K) g = 1 ↔
      dualProdSpecialOrthogonalOfLinearEquiv (K := K) g ∈
        MonoidHom.range
          (spinSpecialOrthogonalRepresentationFiniteDimensional
            (Q := QuadraticForm.dualProd K W))
  exact linearEquivDetSquareClassHom_eq_one_iff_mem_spin_range (K := K) (V := V) b i g
instance linearEquivSpinImageSubgroup_normal
    {W : Submodule K V} [FiniteDimensional K W]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K W) (i : ι) :
    (linearEquivSpinImageSubgroup (K := K) (V := V) b i).Normal := by
  rw [← linearEquivDetSquareClassHom_ker_eq_spin_image_subgroup (K := K) (V := V) b i]
  infer_instance
noncomputable def linearEquivSpinImageQuotientEquivSquareClass
    {W : Submodule K V} [FiniteDimensional K W]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K W) (i : ι) :
    ((W ≃ₗ[K] W) ⧸ linearEquivSpinImageSubgroup (K := K) (V := V) b i) ≃*
      Kˣ ⧸ MonoidHom.range (powMonoidHom (α := Kˣ) 2) :=
  (QuotientGroup.quotientMulEquivOfEq
      (M := linearEquivSpinImageSubgroup (K := K) (V := V) b i)
      (N := MonoidHom.ker (linearEquivDetSquareClassHom (K := K) (W := W)))
      (linearEquivDetSquareClassHom_ker_eq_spin_image_subgroup
        (K := K) (V := V) b i).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective
      (linearEquivDetSquareClassHom (K := K) (W := W))
      (linearEquivDetSquareClassHom_surjective (K := K) (b := b) i))
@[simp]
theorem linearEquivSpinImageQuotientEquivSquareClass_mk
    {W : Submodule K V} [FiniteDimensional K W]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K W) (i : ι) (g : W ≃ₗ[K] W) :
    linearEquivSpinImageQuotientEquivSquareClass (K := K) (V := V) b i
        (QuotientGroup.mk g) =
      linearEquivDetSquareClassHom (K := K) g := by
  dsimp [linearEquivSpinImageQuotientEquivSquareClass]
  change
    QuotientGroup.kerLift (linearEquivDetSquareClassHom (K := K) (W := W))
        (QuotientGroup.mk g) =
      linearEquivDetSquareClassHom (K := K) (W := W) g
  rw [QuotientGroup.kerLift_mk]
omit [FiniteDimensional K V] [Invertible (2 : K)] in
/-- Split-Levi spinor-norm-facing name for the determinant square-class character on linear
coordinates. This is deliberately only the finite-basis split-Levi character proved in this file,
not a full spinor-norm API for arbitrary orthogonal groups. -/
noncomputable def linearEquivSplitLeviSpinorNormHom
    {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W] :
    (W ≃ₗ[K] W) →* Kˣ ⧸ MonoidHom.range (powMonoidHom (α := Kˣ) 2) :=
  linearEquivDetSquareClassHom (K := K) (W := W)
omit [FiniteDimensional K V] [Invertible (2 : K)] in
@[simp]
theorem linearEquivSplitLeviSpinorNormHom_apply
    {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (g : W ≃ₗ[K] W) :
    linearEquivSplitLeviSpinorNormHom (K := K) g =
      (LinearEquiv.det g :
        Kˣ ⧸ MonoidHom.range (powMonoidHom (α := Kˣ) 2)) := rfl
noncomputable def linearEquivSplitLeviSpinorNormQuotientEquivSquareClass
    {W : Submodule K V} [FiniteDimensional K W]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K W) (i : ι) :
    ((W ≃ₗ[K] W) ⧸ linearEquivSpinImageSubgroup (K := K) (V := V) b i) ≃*
      Kˣ ⧸ MonoidHom.range (powMonoidHom (α := Kˣ) 2) :=
  linearEquivSpinImageQuotientEquivSquareClass (K := K) (V := V) b i
@[simp]
theorem linearEquivSplitLeviSpinorNormQuotientEquivSquareClass_mk
    {W : Submodule K V} [FiniteDimensional K W]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K W) (i : ι) (g : W ≃ₗ[K] W) :
    linearEquivSplitLeviSpinorNormQuotientEquivSquareClass (K := K) (V := V) b i
        (QuotientGroup.mk g) =
      linearEquivSplitLeviSpinorNormHom (K := K) g := by
  simpa [linearEquivSplitLeviSpinorNormQuotientEquivSquareClass,
    linearEquivSplitLeviSpinorNormHom] using
      linearEquivSpinImageQuotientEquivSquareClass_mk (K := K) (V := V) b i g
omit [FiniteDimensional K V] [Invertible (2 : K)] in
/-- The determinant square-class character on the canonical split Levi subgroup. -/
noncomputable def dualProdLeviDetSquareClassHom
    {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W] :
    dualProdLeviSubgroup (K := K) (W := W) →*
      Kˣ ⧸ MonoidHom.range (powMonoidHom (α := Kˣ) 2) :=
  (linearEquivDetSquareClassHom (K := K) (W := W)).comp
    (dualProdLeviSubgroupEquivLinearEquiv (K := K) (W := W)).symm.toMonoidHom
omit [FiniteDimensional K V] [Invertible (2 : K)] in
@[simp]
theorem dualProdLeviDetSquareClassHom_apply_equiv
    {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (g : W ≃ₗ[K] W) :
    dualProdLeviDetSquareClassHom (K := K)
        (dualProdLeviSubgroupEquivLinearEquiv (K := K) (W := W) g) =
      linearEquivDetSquareClassHom (K := K) g := by
  change
    linearEquivDetSquareClassHom (K := K) (W := W)
      ((dualProdLeviSubgroupEquivLinearEquiv (K := K) (W := W)).symm
        ((dualProdLeviSubgroupEquivLinearEquiv (K := K) (W := W)) g)) =
    linearEquivDetSquareClassHom (K := K) g
  rw [MulEquiv.symm_apply_apply]
theorem dualProdLeviDetSquareClassHom_apply_equiv_eq_one_iff_mem_spin_range
    {W : Submodule K V} [FiniteDimensional K W]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K W) (i : ι) (g : W ≃ₗ[K] W) :
    dualProdLeviDetSquareClassHom (K := K)
        (dualProdLeviSubgroupEquivLinearEquiv (K := K) (W := W) g) = 1 ↔
      ((dualProdLeviSubgroupEquivLinearEquiv (K := K) (W := W) g :
          dualProdLeviSubgroup (K := K) (W := W)) :
        (QuadraticForm.dualProd K W).specialOrthogonalGroup) ∈
        MonoidHom.range
          (spinSpecialOrthogonalRepresentationFiniteDimensional
            (Q := QuadraticForm.dualProd K W)) := by
  rw [dualProdLeviDetSquareClassHom_apply_equiv]
  simpa [dualProdLeviSubgroupEquivLinearEquiv_apply] using
    (linearEquivDetSquareClassHom_eq_one_iff_mem_spin_range
      (K := K) (V := V) b i g)
theorem dualProdLeviDetSquareClassHom_ker_eq_spin_image_comap
    {W : Submodule K V} [FiniteDimensional K W]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K W) (i : ι) :
    MonoidHom.ker (dualProdLeviDetSquareClassHom (K := K) (W := W)) =
      Subgroup.comap (dualProdLeviSubgroup (K := K) (W := W)).subtype
        (MonoidHom.range
          (spinSpecialOrthogonalRepresentationFiniteDimensional
            (Q := QuadraticForm.dualProd K W))) := by
  ext x
  let e := dualProdLeviSubgroupEquivLinearEquiv (K := K) (W := W)
  let g := e.symm x
  have hx : x = e g := by
    simp [g, e]
  rw [hx]
  exact dualProdLeviDetSquareClassHom_apply_equiv_eq_one_iff_mem_spin_range
    (K := K) (V := V) b i g
omit [FiniteDimensional K V] [Invertible (2 : K)] in
/-- On a finite free split Levi subgroup with a chosen basis vector, the determinant
square-class character is onto the square-class quotient. -/
theorem dualProdLeviDetSquareClassHom_surjective
    {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K W) (i : ι) :
    Function.Surjective (dualProdLeviDetSquareClassHom (K := K) (W := W)) := by
  intro q
  rcases linearEquivDetSquareClassHom_surjective (K := K) (b := b) i q with ⟨g, hg⟩
  refine ⟨dualProdLeviSubgroupEquivLinearEquiv (K := K) (W := W) g, ?_⟩
  simpa using
    (dualProdLeviDetSquareClassHom_apply_equiv (K := K) (W := W) g).trans hg
noncomputable def dualProdLeviSpinImageSubgroup
    {W : Submodule K V} [FiniteDimensional K W]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (_b : Module.Basis ι K W) (_i : ι) :
    Subgroup (dualProdLeviSubgroup (K := K) (W := W)) :=
  Subgroup.comap (dualProdLeviSubgroup (K := K) (W := W)).subtype
    (MonoidHom.range
      (spinSpecialOrthogonalRepresentationFiniteDimensional
        (Q := QuadraticForm.dualProd K W)))
instance dualProdLeviSpinImageSubgroup_normal
    {W : Submodule K V} [FiniteDimensional K W]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K W) (i : ι) :
    (dualProdLeviSpinImageSubgroup (K := K) (V := V) b i).Normal := by
  rw [dualProdLeviSpinImageSubgroup,
    ← dualProdLeviDetSquareClassHom_ker_eq_spin_image_comap (K := K) (V := V) b i]
  infer_instance
noncomputable def dualProdLeviSpinImageQuotientEquivSquareClass
    {W : Submodule K V} [FiniteDimensional K W]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K W) (i : ι) :
    (dualProdLeviSubgroup (K := K) (W := W) ⧸
        dualProdLeviSpinImageSubgroup (K := K) (V := V) b i) ≃*
      Kˣ ⧸ MonoidHom.range (powMonoidHom (α := Kˣ) 2) :=
  (QuotientGroup.quotientMulEquivOfEq
      (M := dualProdLeviSpinImageSubgroup (K := K) (V := V) b i)
      (N := MonoidHom.ker (dualProdLeviDetSquareClassHom (K := K) (W := W)))
      (by
        rw [dualProdLeviSpinImageSubgroup]
        exact
          (dualProdLeviDetSquareClassHom_ker_eq_spin_image_comap
            (K := K) (V := V) b i).symm)).trans
    (QuotientGroup.quotientKerEquivOfSurjective
      (dualProdLeviDetSquareClassHom (K := K) (W := W))
      (dualProdLeviDetSquareClassHom_surjective (K := K) (b := b) i))
@[simp]
theorem dualProdLeviSpinImageQuotientEquivSquareClass_mk
    {W : Submodule K V} [FiniteDimensional K W]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K W) (i : ι)
    (x : dualProdLeviSubgroup (K := K) (W := W)) :
    dualProdLeviSpinImageQuotientEquivSquareClass (K := K) (V := V) b i
        (QuotientGroup.mk x) =
      dualProdLeviDetSquareClassHom (K := K) (W := W) x := by
  dsimp [dualProdLeviSpinImageQuotientEquivSquareClass]
  change
    QuotientGroup.kerLift (dualProdLeviDetSquareClassHom (K := K) (W := W))
        (QuotientGroup.mk x) =
      dualProdLeviDetSquareClassHom (K := K) (W := W) x
  rw [QuotientGroup.kerLift_mk]
omit [FiniteDimensional K V] [Invertible (2 : K)] in
/-- Split-Levi spinor-norm-facing name for the determinant square-class character on the
canonical split Levi subgroup. This is only the finite-basis split-Levi character, not a full
spinor-norm API for arbitrary orthogonal groups. -/
noncomputable def dualProdLeviSpinorNormHom
    {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W] :
    dualProdLeviSubgroup (K := K) (W := W) →*
      Kˣ ⧸ MonoidHom.range (powMonoidHom (α := Kˣ) 2) :=
  dualProdLeviDetSquareClassHom (K := K) (W := W)
omit [FiniteDimensional K V] [Invertible (2 : K)] in
@[simp]
theorem dualProdLeviSpinorNormHom_apply_equiv
    {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (g : W ≃ₗ[K] W) :
    dualProdLeviSpinorNormHom (K := K)
        (dualProdLeviSubgroupEquivLinearEquiv (K := K) (W := W) g) =
      linearEquivSplitLeviSpinorNormHom (K := K) g := by
  simpa [dualProdLeviSpinorNormHom, linearEquivSplitLeviSpinorNormHom] using
    dualProdLeviDetSquareClassHom_apply_equiv (K := K) (W := W) g
noncomputable def dualProdLeviSpinorNormQuotientEquivSquareClass
    {W : Submodule K V} [FiniteDimensional K W]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K W) (i : ι) :
    (dualProdLeviSubgroup (K := K) (W := W) ⧸
        dualProdLeviSpinImageSubgroup (K := K) (V := V) b i) ≃*
      Kˣ ⧸ MonoidHom.range (powMonoidHom (α := Kˣ) 2) :=
  dualProdLeviSpinImageQuotientEquivSquareClass (K := K) (V := V) b i
@[simp]
theorem dualProdLeviSpinorNormQuotientEquivSquareClass_mk
    {W : Submodule K V} [FiniteDimensional K W]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K W) (i : ι)
    (x : dualProdLeviSubgroup (K := K) (W := W)) :
    dualProdLeviSpinorNormQuotientEquivSquareClass (K := K) (V := V) b i
        (QuotientGroup.mk x) =
      dualProdLeviSpinorNormHom (K := K) (W := W) x := by
  simpa [dualProdLeviSpinorNormQuotientEquivSquareClass, dualProdLeviSpinorNormHom] using
    dualProdLeviSpinImageQuotientEquivSquareClass_mk (K := K) (V := V) b i x
end SplitTransport
section WittModel
variable [FiniteDimensional K V]
noncomputable def wittHyperbolicCliffordAction (Q : QuadraticForm K V)
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K Q.wittSubspace)) :=
  hyperbolicCliffordAction (K := K) (W := Q.wittSubspace) e
noncomputable def wittHyperbolicSpinRepresentation (Q : QuadraticForm K V)
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K Q.wittSubspace)) :=
  hyperbolicSpinRepresentation (K := K) (W := Q.wittSubspace) e
noncomputable abbrev evenWittHyperbolicSpinRepresentation (Q : QuadraticForm K V)
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K Q.wittSubspace)) :=
  evenHyperbolicSpinRepresentation (K := K) (W := Q.wittSubspace) e
noncomputable abbrev oddWittHyperbolicSpinRepresentation (Q : QuadraticForm K V)
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K Q.wittSubspace)) :=
  oddHyperbolicSpinRepresentation (K := K) (W := Q.wittSubspace) e
end WittModel
end HyperbolicTransport
section SplitUnitGenerator
variable [FiniteDimensional K V]
variable {W : Submodule K V}
lemma exists_splitUnitGenerator (W : Submodule K V) (hW : 0 < Module.finrank K W) :
    ∃ d : Module.Dual K W, ∃ w : W, d w = 1 := by
  let b := Module.finBasis K W
  let i : Fin (Module.finrank K W) := ⟨0, hW⟩
  refine ⟨b.coord i, b i, ?_⟩
  simp [b, i]
end SplitUnitGenerator
section SplitGeneratorInvolution
variable [Invertible (2 : K)]
variable {W : Submodule K V}
lemma splitGeneratorAction_sq_apply_of_dual_one (W : Submodule K V)
    (d : Module.Dual K W) (w : W)
    (h : d w = 1) (x : IsotropicExteriorModel (K := K) W) :
    splitGeneratorAction (K := K) W (d, w)
        (splitGeneratorAction (K := K) W (d, w) x) = x := by
  simpa [QuadraticForm.dualProd, h] using
    splitGeneratorAction_sq_apply (K := K) (W := W) (d := d) (w := w) (x := x)
end SplitGeneratorInvolution
section EvenOddDimensions
variable [FiniteDimensional K V]
variable [Invertible (2 : K)]
variable {W : Submodule K V}
noncomputable def evenOddSwapEquiv (W : Submodule K V) (hW : 0 < Module.finrank K W) :
    evenExteriorSubmodule (K := K) W ≃ₗ[K] oddExteriorSubmodule (K := K) W := by
  classical
  let d : Module.Dual K W := Classical.choose (exists_splitUnitGenerator (K := K) W hW)
  let w : W := Classical.choose (Classical.choose_spec (exists_splitUnitGenerator (K := K) W hW))
  have hdw : d w = 1 :=
    Classical.choose_spec (Classical.choose_spec (exists_splitUnitGenerator (K := K) W hW))
  let toOdd : evenExteriorSubmodule (K := K) W →ₗ[K] oddExteriorSubmodule (K := K) W :=
    { toFun := fun x => ⟨splitGeneratorAction (K := K) W (d, w) x,
        splitGeneratorAction_mem_oddExteriorSubmodule (K := K) (W := W) (d, w) x.property⟩
      map_add' := by
        intro x y
        ext
        simp [map_add]
      map_smul' := by
        intro a x
        ext
        simp [map_smul] }
  let toEven : oddExteriorSubmodule (K := K) W →ₗ[K] evenExteriorSubmodule (K := K) W :=
    { toFun := fun x => ⟨splitGeneratorAction (K := K) W (d, w) x,
        splitGeneratorAction_mem_evenExteriorSubmodule (K := K) (W := W) (d, w) x.property⟩
      map_add' := by
        intro x y
        ext
        simp [map_add]
      map_smul' := by
        intro a x
        ext
        simp [map_smul] }
  refine
    { toLinearMap := toOdd
      invFun := toEven
      left_inv := ?_
      right_inv := ?_ }
  · intro x
    ext
    exact splitGeneratorAction_sq_apply_of_dual_one (K := K) (W := W) d w hdw x
  · intro x
    ext
    exact splitGeneratorAction_sq_apply_of_dual_one (K := K) (W := W) d w hdw x
end EvenOddDimensions
section HyperbolicDimensions
variable {Q : QuadraticForm K V} {W : Submodule K V}
section SplitIsotropicSubmodule
def splitIsotropicSubmodule (W : Submodule K V) : Submodule K (Module.Dual K W × W) :=
  LinearMap.range (LinearMap.inr K (Module.Dual K W) W)
def hyperbolicIsotropicSubmodule {Q : QuadraticForm K V} {W : Submodule K V}
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K W)) : Submodule K V :=
  (splitIsotropicSubmodule (K := K) (V := V) W).map e.symm.toLinearMap
end SplitIsotropicSubmodule
section HyperbolicWittIndex
variable [Invertible (2 : K)]
variable [FiniteDimensional K V]
end HyperbolicWittIndex
variable [FiniteDimensional K V]
section HyperbolicWittIndex
variable [Invertible (2 : K)]
end HyperbolicWittIndex
section HalfSpinDimensions
variable [Invertible (2 : K)]
end HalfSpinDimensions
end HyperbolicDimensions
end Spinor



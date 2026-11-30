-- Prove2me | Definitions.hex_80.hex_38.Def_Spinor_LowDimensional
-- name    : Spinor_LowDimensional
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T07:39:58.839191+00:00
-- url     : https://prove2.me/theorems/8038edd6-4380-59b8-83c1-a975fc5ea2d8
-- title:
--   Low Dimensional
-- statement:
--   Definitions and structural lemmas for Low Dimensional, from Arthur742Ramos (see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned SpinorLean: Real and Complex Spinor Representations and Split-Levi Spin Isometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/LowDimensional.lean

import Definitions.hex_6a.hex_3c.Def_Spinor_ComplexClassification
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Definitions.hex_28.hex_ca.Def_Spinor_RealClassification
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.CliffordAlgebra.Equivs
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Unique
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Theorems.hex_d2.hex_9d.Thm_P2M_Spinor_splitWittCliffordAction_apply___f3e9b85c316c
import Theorems.hex_95.hex_39.Thm_P2M_Spinor_wittCliffordAction_apply___ee1bcc6ac502
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
import Theorems.hex_1b.hex_84.Thm_Spinor_coe_basisTransvectionSpinOfDistinctAux
import Theorems.hex_88.hex_52.Thm_Spinor_evenSplitSpin_smul_def
import Theorems.hex_81.hex_14.Thm_Spinor_evenSplitWittCliffordModule_smul
import Theorems.hex_1f.hex_8a.Thm_Spinor_evenWittCliffordModule_smul
import Theorems.hex_14.hex_dc.Thm_Spinor_hyperbolicIsotropicSubmodule_splitIsometryEquivOfIsCompl
import Theorems.hex_27.hex_9e.Thm_Spinor_isotropicSubmodule_ofIsCompl
import Theorems.hex_cc.hex_ad.Thm_Spinor_negativeHalfSpinorCliffordModule_smul
import Theorems.hex_e5.hex_60.Thm_Spinor_negativeSplitWittCliffordModule_smul
import Theorems.hex_4d.hex_a8.Thm_Spinor_negativeWittCliffordModule_smul
import Theorems.hex_40.hex_d9.Thm_Spinor_oddSplitSpin_smul_def
import Theorems.hex_25.hex_02.Thm_Spinor_oddSplitWittCliffordModule_smul
import Theorems.hex_19.hex_75.Thm_Spinor_oddWittCliffordModule_smul
import Theorems.hex_3f.hex_f8.Thm_Spinor_positiveHalfSpinorCliffordModule_smul
import Theorems.hex_f0.hex_31.Thm_Spinor_positiveSplitWittCliffordModule_smul
import Theorems.hex_78.hex_4f.Thm_Spinor_positiveWittCliffordModule_smul
import Theorems.hex_d4.hex_d5.Thm_Spinor_spinRepresentation_apply
import Theorems.hex_20.hex_1e.Thm_Spinor_spinRepresentation_eq_one_iff
import Theorems.hex_d5.hex_a0.Thm_Spinor_splitSpinorCliffordAction_sq_apply
import Theorems.hex_e4.hex_fe.Thm_Spinor_splitSpinorCliffordModule_smul
import Theorems.hex_bc.hex_36.Thm_Spinor_splitWittCliffordAction_sq_apply
import Theorems.hex_d5.hex_df.Thm_Spinor_splitWittCliffordModule_smul
import Theorems.hex_30.hex_8e.Thm_Spinor_splitWittPresentation_W
import Theorems.hex_de.hex_60.Thm_Spinor_splitWittPresentation_iso
import Theorems.hex_30.hex_a4.Thm_Spinor_splitWittPresentation_isotropicSubmodule
import Theorems.hex_4e.hex_c3.Thm_Spinor_splitWittSpinMulAction_smul
import Theorems.hex_00.hex_82.Thm_Spinor_wittCliffordAction_sq_apply
import Theorems.hex_49.hex_84.Thm_Spinor_wittSpinMulAction_smul
attribute [local simp] P2M_Spinor_splitWittCliffordAction_apply___f3e9b85c316c
attribute [local simp] P2M_Spinor_wittCliffordAction_apply___ee1bcc6ac502
attribute [local simp] QuadraticForm.isTotallyIsotropic_bot
attribute [local simp] Spinor.coe_basisTransvectionSpinOfDistinctAux
attribute [local simp] Spinor.evenSplitSpin_smul_def
attribute [local simp] Spinor.evenSplitWittCliffordModule_smul
attribute [local simp] Spinor.evenWittCliffordModule_smul
attribute [local simp] Spinor.hyperbolicIsotropicSubmodule_splitIsometryEquivOfIsCompl
attribute [local simp] Spinor.isotropicSubmodule_ofIsCompl
attribute [local simp] Spinor.negativeHalfSpinorCliffordModule_smul
attribute [local simp] Spinor.negativeSplitWittCliffordModule_smul
attribute [local simp] Spinor.negativeWittCliffordModule_smul
attribute [local simp] Spinor.oddSplitSpin_smul_def
attribute [local simp] Spinor.oddSplitWittCliffordModule_smul
attribute [local simp] Spinor.oddWittCliffordModule_smul
attribute [local simp] Spinor.positiveHalfSpinorCliffordModule_smul
attribute [local simp] Spinor.positiveSplitWittCliffordModule_smul
attribute [local simp] Spinor.positiveWittCliffordModule_smul
attribute [local simp] Spinor.spinRepresentation_apply
attribute [local simp] Spinor.spinRepresentation_eq_one_iff
attribute [local simp] Spinor.splitSpinorCliffordAction_sq_apply
attribute [local simp] Spinor.splitSpinorCliffordModule_smul
attribute [local simp] Spinor.splitWittCliffordAction_sq_apply
attribute [local simp] Spinor.splitWittCliffordModule_smul
attribute [local simp] Spinor.splitWittPresentation_W
attribute [local simp] Spinor.splitWittPresentation_iso
attribute [local simp] Spinor.splitWittPresentation_isotropicSubmodule
attribute [local simp] Spinor.splitWittSpinMulAction_smul
attribute [local simp] Spinor.wittCliffordAction_sq_apply
attribute [local simp] Spinor.wittSpinMulAction_smul


set_option autoImplicit false
namespace Spinor
noncomputable section
open scoped Quaternion
section
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
@[simp]
theorem cliffordEquivEven_apply_star (Q : QuadraticForm R M) (x : CliffordAlgebra Q) :
    ((CliffordAlgebra.equivEven Q (star x) :
        CliffordAlgebra.even (CliffordAlgebra.EquivEven.Q' Q)) :
      CliffordAlgebra (CliffordAlgebra.EquivEven.Q' Q)) =
      star (CliffordAlgebra.equivEven Q x : CliffordAlgebra (CliffordAlgebra.EquivEven.Q' Q)) := by
  change ↑(CliffordAlgebra.toEven Q (star x)) =
    star (CliffordAlgebra.toEven Q x : CliffordAlgebra (CliffordAlgebra.EquivEven.Q' Q))
  rw [CliffordAlgebra.star_def, CliffordAlgebra.coe_toEven_reverse_involute, CliffordAlgebra.star_def]
  rw [CliffordAlgebra.involute_eq_of_mem_even
    (show
      (((CliffordAlgebra.toEven Q x : CliffordAlgebra.even (CliffordAlgebra.EquivEven.Q' Q)) :
          CliffordAlgebra (CliffordAlgebra.EquivEven.Q' Q)) ∈
        CliffordAlgebra.even (CliffordAlgebra.EquivEven.Q' Q)) from
      (CliffordAlgebra.toEven Q x).property)]
@[simp]
theorem cliffordEquivEven_symm_apply_star (Q : QuadraticForm R M)
    (x : CliffordAlgebra.even (CliffordAlgebra.EquivEven.Q' Q)) :
    (CliffordAlgebra.equivEven Q).symm
        ⟨star (x : CliffordAlgebra (CliffordAlgebra.EquivEven.Q' Q)), by
          simpa [CliffordAlgebra.even, CliffordAlgebra.star_def,
            CliffordAlgebra.reverse_mem_evenOdd_iff, CliffordAlgebra.involute_mem_evenOdd_iff] using x.2⟩ =
      star ((CliffordAlgebra.equivEven Q).symm x) := by
  apply (CliffordAlgebra.equivEven Q).injective
  ext
  simp [cliffordEquivEven_apply_star]
@[simps]
def spinGroupToEven (Q : QuadraticForm R M) : spinGroup Q →* CliffordAlgebra.even Q where
  toFun x := ⟨x, spinGroup.mem_even x.prop⟩
  map_one' := by
    ext
    rfl
  map_mul' x y := by
    ext
    rfl
end
abbrev complexCl1Form : QuadraticForm ℂ (((Fin 0 ⊕ Fin 0) → ℂ) × ℂ) :=
  complexOddForm 0
noncomputable def complexCl1EquivProd :
    CliffordAlgebra complexCl1Form ≃ₐ[ℂ] ℂ × ℂ := by
  let e₁ : Fin (2 ^ 0) ≃ Fin 1 := Equiv.cast (by norm_num)
  let e : Fin (2 ^ 0) ≃ Unit := e₁.trans finOneEquiv
  simpa [complexCl1Form] using
    ((complexOddCliffordEquivProdMatrix 0).trans
      (AlgEquiv.prodCongr
        (Matrix.reindexAlgEquiv ℂ ℂ e)
        (Matrix.reindexAlgEquiv ℂ ℂ e))).trans
      (AlgEquiv.prodCongr
        (Matrix.uniqueAlgEquiv (R := ℂ) (A := ℂ) (m := Unit))
        (Matrix.uniqueAlgEquiv (R := ℂ) (A := ℂ) (m := Unit)))
abbrev complexCl2Form : QuadraticForm ℂ ((Fin 1 ⊕ Fin 1) → ℂ) :=
  complexSumSquares (Fin 1 ⊕ Fin 1)
noncomputable def complexCl2EquivMatrix2 :
    CliffordAlgebra (complexCl2Form) ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ := by
  simpa [complexCl2Form] using complexEvenCliffordEquivMatrix 1
abbrev complexCl3Form : QuadraticForm ℂ (((Fin 1 ⊕ Fin 1) → ℂ) × ℂ) :=
  complexOddForm 1
noncomputable def complexCl3EquivProdMatrix2 :
    CliffordAlgebra (complexCl3Form) ≃ₐ[ℂ]
      Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ := by
  simpa [complexCl3Form] using complexOddCliffordEquivProdMatrix 1
abbrev complexCl4Form : QuadraticForm ℂ ((Fin 2 ⊕ Fin 2) → ℂ) :=
  complexSumSquares (Fin 2 ⊕ Fin 2)
noncomputable def complexCl4EquivMatrix4 :
    CliffordAlgebra (complexCl4Form) ≃ₐ[ℂ] Matrix (Fin 4) (Fin 4) ℂ := by
  simpa [complexCl4Form] using complexEvenCliffordEquivMatrix 2
abbrev realCl11Form : QuadraticForm ℝ ((Fin 1 ⊕ Fin 1) → ℝ) :=
  standardSignatureForm 1 1
abbrev realCl00Form : QuadraticForm ℝ Unit :=
  0
noncomputable def realCl00EquivReal :
    CliffordAlgebra realCl00Form ≃ₐ[ℝ] ℝ := by
  simpa [realCl00Form] using (CliffordAlgebraRing.equiv (R := ℝ))
abbrev realCl01Form : QuadraticForm ℝ ℝ :=
  CliffordAlgebraComplex.Q
noncomputable def realCl01EquivComplex :
    CliffordAlgebra realCl01Form ≃ₐ[ℝ] ℂ := by
  simpa [realCl01Form] using CliffordAlgebraComplex.equiv
@[simp]
theorem realCl01EquivComplex_apply_star (x : CliffordAlgebra realCl01Form) :
    realCl01EquivComplex (star x) = star (realCl01EquivComplex x) := by
  change CliffordAlgebraComplex.toComplex (CliffordAlgebra.reverse (CliffordAlgebra.involute x)) =
    star (CliffordAlgebraComplex.toComplex x)
  rw [CliffordAlgebraComplex.reverse_apply, CliffordAlgebraComplex.toComplex_involute, Complex.star_def]
noncomputable def realCl01EvenIsometry :
    (CliffordAlgebra.EquivEven.Q' (0 : QuadraticForm ℝ Unit)).IsometryEquiv realCl01Form where
  toLinearEquiv :=
    { toFun := fun x => x.2
      invFun := fun r => ((), r)
      left_inv := by
        intro x
        rcases x with ⟨u, r⟩
        cases u
        rfl
      right_inv := by
        intro r
        rfl
      map_add' := by
        intro x y
        rfl
      map_smul' := by
        intro a x
        rfl }
  map_app' := by
    intro x
    rcases x with ⟨u, r⟩
    simp [CliffordAlgebra.EquivEven.Q', realCl01Form, CliffordAlgebraComplex.Q]
noncomputable def realEvenCl01EquivReal :
    CliffordAlgebra.even realCl01Form ≃ₐ[ℝ] ℝ :=
  ((evenCliffordEquivOfIsometry realCl01EvenIsometry.symm).trans
    (CliffordAlgebra.equivEven (0 : QuadraticForm ℝ Unit)).symm).trans
    (CliffordAlgebraRing.equiv (R := ℝ))
abbrev realCl02Form : QuadraticForm ℝ (ℝ × ℝ) :=
  CliffordAlgebra.EquivEven.Q' realCl01Form
@[simp]
theorem realCl02Form_apply (x : ℝ × ℝ) :
    realCl02Form x = -(x.1 * x.1) - x.2 * x.2 := by
  simp [realCl02Form, realCl01Form, CliffordAlgebraComplex.Q_apply]
  ring
theorem realCl02Form_eq_quaternionQ :
    realCl02Form = CliffordAlgebraQuaternion.Q (-1 : ℝ) (-1 : ℝ) := by
  ext v
  simp [realCl02Form, realCl01Form, CliffordAlgebra.EquivEven.Q', CliffordAlgebraComplex.Q,
    CliffordAlgebraQuaternion.Q]
noncomputable def realCl02QuaternionIsometry :
    realCl02Form.IsometryEquiv (CliffordAlgebraQuaternion.Q (-1 : ℝ) (-1 : ℝ)) where
  toLinearEquiv := LinearEquiv.refl ℝ (ℝ × ℝ)
  map_app' v := by
    simp [realCl02Form_eq_quaternionQ]
noncomputable def realCl02EquivQuaternion :
    CliffordAlgebra realCl02Form ≃ₐ[ℝ] ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)] :=
  (CliffordAlgebra.equivOfIsometry realCl02QuaternionIsometry).trans
    (CliffordAlgebraQuaternion.equiv (R := ℝ) (c₁ := (-1 : ℝ)) (c₂ := (-1 : ℝ)))
@[simp]
theorem realCl02EquivQuaternion_apply_ι (v : ℝ × ℝ) :
    realCl02EquivQuaternion (CliffordAlgebra.ι realCl02Form v) =
      (⟨0, v.1, v.2, 0⟩ : ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)]) := by
  simp [realCl02EquivQuaternion, realCl02QuaternionIsometry]
  constructor <;> rfl
@[simp]
theorem realCl02EquivQuaternion_apply_star (x : CliffordAlgebra realCl02Form) :
    realCl02EquivQuaternion (star x) = star (realCl02EquivQuaternion x) := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r =>
      simp
  | ι v =>
      simp [realCl02EquivQuaternion_apply_ι]
  | mul a b ha hb =>
      simp [ha, hb]
  | add a b ha hb =>
      simp [ha, hb]
noncomputable def realEvenCl02EquivComplex :
    CliffordAlgebra.even realCl02Form ≃ₐ[ℝ] ℂ := by
  simpa [realCl02Form] using
    ((CliffordAlgebra.equivEven realCl01Form).symm.trans realCl01EquivComplex)
@[simp]
theorem realEvenCl02EquivComplex_apply_star (x : CliffordAlgebra.even realCl02Form) :
    realEvenCl02EquivComplex
        ⟨star (x : CliffordAlgebra realCl02Form), by
          simpa [CliffordAlgebra.even, CliffordAlgebra.star_def,
            CliffordAlgebra.reverse_mem_evenOdd_iff, CliffordAlgebra.involute_mem_evenOdd_iff] using x.2⟩ =
      star (realEvenCl02EquivComplex x) := by
  change realCl01EquivComplex
      ((CliffordAlgebra.equivEven realCl01Form).symm
        ⟨star (x : CliffordAlgebra realCl02Form), by
          simpa [CliffordAlgebra.even, CliffordAlgebra.star_def,
            CliffordAlgebra.reverse_mem_evenOdd_iff, CliffordAlgebra.involute_mem_evenOdd_iff] using x.2⟩) =
    star (realCl01EquivComplex ((CliffordAlgebra.equivEven realCl01Form).symm x))
  rw [cliffordEquivEven_symm_apply_star, realCl01EquivComplex_apply_star]
@[simp]
theorem realEvenCl02EquivComplex_apply_bilin (m r : ℝ) :
    realEvenCl02EquivComplex ((CliffordAlgebra.even.ι realCl02Form).bilin (0, 1) (m, r)) =
      m * Complex.I - r := by
  change
    realCl01EquivComplex
        ((CliffordAlgebra.equivEven realCl01Form).symm
          ((CliffordAlgebra.even.ι realCl02Form).bilin (0, 1) (m, r))) =
      m * Complex.I - r
  rw [show
      (CliffordAlgebra.equivEven realCl01Form).symm
          ((CliffordAlgebra.even.ι realCl02Form).bilin (0, 1) (m, r)) =
        CliffordAlgebra.ofEven realCl01Form
          ((CliffordAlgebra.even.ι realCl02Form).bilin (0, 1) (m, r)) by
      rfl]
  rw [CliffordAlgebra.ofEven_ι]
  show realCl01EquivComplex
      ((CliffordAlgebra.ι realCl01Form (0, 1).1 + algebraMap ℝ _ (0, 1).2) *
        (CliffordAlgebra.ι realCl01Form (m, r).1 - algebraMap ℝ _ (m, r).2)) =
    m * Complex.I - r
  simp only [map_zero, map_one, zero_add, one_mul, map_sub]
  have hι : realCl01EquivComplex (CliffordAlgebra.ι realCl01Form m) = m * Complex.I := by
    show CliffordAlgebraComplex.equiv (CliffordAlgebra.ι realCl01Form m) = m * Complex.I
    rw [show CliffordAlgebraComplex.equiv (CliffordAlgebra.ι realCl01Form m) =
        CliffordAlgebraComplex.toComplex (CliffordAlgebra.ι realCl01Form m) from rfl,
      CliffordAlgebraComplex.toComplex_ι]
    exact Complex.real_smul
  rw [hι, AlgEquiv.commutes]
  simp
noncomputable def spinGroupRealCl02ToComplex : spinGroup realCl02Form →* ℂ :=
  realEvenCl02EquivComplex.toMonoidHom.comp (spinGroupToEven realCl02Form)
theorem spinGroupRealCl02ToComplex_mem_unitary (x : spinGroup realCl02Form) :
    spinGroupRealCl02ToComplex x ∈ unitary ℂ := by
  rw [Unitary.mem_iff]
  let x₀ : CliffordAlgebra.even realCl02Form := (spinGroupToEven realCl02Form) x
  let xStar : CliffordAlgebra.even realCl02Form := ⟨star (x : CliffordAlgebra realCl02Form), by
    simpa [CliffordAlgebra.even, CliffordAlgebra.even_toSubmodule, CliffordAlgebra.star_def,
      CliffordAlgebra.reverse_mem_evenOdd_iff, CliffordAlgebra.involute_mem_evenOdd_iff] using
      (spinGroup.mem_even x.prop)⟩
  constructor
  · change star (realEvenCl02EquivComplex x₀) * realEvenCl02EquivComplex x₀ = 1
    rw [← realEvenCl02EquivComplex_apply_star, ← map_mul]
    have hx : xStar * x₀ = 1 := by
      ext
      exact spinGroup.coe_star_mul_self x
    change realEvenCl02EquivComplex (xStar * x₀) = 1
    rw [hx, map_one]
  · change realEvenCl02EquivComplex x₀ * star (realEvenCl02EquivComplex x₀) = 1
    rw [← realEvenCl02EquivComplex_apply_star, ← map_mul]
    have hx : x₀ * xStar = 1 := by
      ext
      exact spinGroup.coe_mul_star_self x
    change realEvenCl02EquivComplex (x₀ * xStar) = 1
    rw [hx, map_one]
noncomputable def spinGroupRealCl02ToUnitaryComplex : spinGroup realCl02Form →* unitary ℂ :=
  (spinGroupRealCl02ToComplex).codRestrict (unitary ℂ) spinGroupRealCl02ToComplex_mem_unitary
noncomputable def realSpin02PreimageEven (z : unitary ℂ) : CliffordAlgebra.even realCl02Form :=
  (CliffordAlgebra.even.ι realCl02Form).bilin (0, 1) ((z : ℂ).im, -((z : ℂ).re))
noncomputable def unitaryComplexToSpinGroupRealCl02 (z : unitary ℂ) : spinGroup realCl02Form := by
  let m : ℝ × ℝ := ((z : ℂ).im, -((z : ℂ).re))
  have hz_complex : ((Complex.normSq (z : ℂ) : ℝ) : ℂ) = 1 := by
    rw [Complex.normSq_eq_conj_mul_self]
    simpa [Complex.star_def] using (Unitary.coe_star_mul_self z : ((star z : unitary ℂ) : ℂ) * z = 1)
  have hz_norm : Complex.normSq (z : ℂ) = 1 := by
    exact Complex.ofReal_injective hz_complex
  have hm : realCl02Form m = -1 := by
    dsimp [m]
    rw [realCl02Form_apply]
    rw [Complex.normSq_apply] at hz_norm
    nlinarith
  have h0 : realCl02Form ((0 : ℝ), (1 : ℝ)) = -1 := by
    simp
  refine ⟨realSpin02PreimageEven z, ?_⟩
  refine ⟨?_, (realSpin02PreimageEven z).property⟩
  change
    (CliffordAlgebra.ι realCl02Form ((0 : ℝ), (1 : ℝ)) * CliffordAlgebra.ι realCl02Form m) ∈
      pinGroup realCl02Form
  exact Submonoid.mul_mem _ (iota_mem_pinGroup_of_quadratic_eq_neg_one (Q := realCl02Form) _ h0)
    (iota_mem_pinGroup_of_quadratic_eq_neg_one (Q := realCl02Form) _ hm)
@[simp]
theorem spinGroupRealCl02ToUnitaryComplex_apply_preimage (z : unitary ℂ) :
    spinGroupRealCl02ToUnitaryComplex (unitaryComplexToSpinGroupRealCl02 z) = z := by
  ext
  change spinGroupRealCl02ToComplex (unitaryComplexToSpinGroupRealCl02 z) = z
  change realEvenCl02EquivComplex (spinGroupToEven realCl02Form (unitaryComplexToSpinGroupRealCl02 z)) = z
  have hEven :
      spinGroupToEven realCl02Form (unitaryComplexToSpinGroupRealCl02 z) = realSpin02PreimageEven z := by
    apply Subtype.ext
    simp [spinGroupToEven, unitaryComplexToSpinGroupRealCl02, realSpin02PreimageEven]
  rw [hEven, realSpin02PreimageEven, realEvenCl02EquivComplex_apply_bilin]
  apply Complex.ext <;> simp
theorem spinGroupRealCl02ToUnitaryComplex_injective :
    Function.Injective spinGroupRealCl02ToUnitaryComplex := by
  intro x y h
  have h' : spinGroupRealCl02ToComplex x = spinGroupRealCl02ToComplex y := congrArg Subtype.val h
  have hEven : spinGroupToEven realCl02Form x = spinGroupToEven realCl02Form y := by
    apply realEvenCl02EquivComplex.injective
    simpa [spinGroupRealCl02ToComplex] using h'
  apply Subtype.ext
  simpa [spinGroupToEven] using congrArg Subtype.val hEven
noncomputable def realSpin02EquivUnitaryComplex :
    spinGroup realCl02Form ≃* unitary ℂ :=
  MulEquiv.ofBijective spinGroupRealCl02ToUnitaryComplex
    ⟨spinGroupRealCl02ToUnitaryComplex_injective, fun z => ⟨unitaryComplexToSpinGroupRealCl02 z,
      spinGroupRealCl02ToUnitaryComplex_apply_preimage z⟩⟩
abbrev realCl20Form : QuadraticForm ℝ (ℝ × ℝ) :=
  -realCl02Form
@[simp]
theorem realCl20Form_apply (x : ℝ × ℝ) :
    realCl20Form x = x.1 * x.1 + x.2 * x.2 := by
  rw [realCl20Form]
  simp
  ring
noncomputable def realEvenCl20EquivComplex :
    CliffordAlgebra.even realCl20Form ≃ₐ[ℝ] ℂ := by
  simpa [realCl20Form, realCl02Form, realCl01Form] using
    (((CliffordAlgebra.evenEquivEvenNeg (Q := realCl02Form)).symm.trans
      (CliffordAlgebra.equivEven realCl01Form).symm).trans
      realCl01EquivComplex)
set_option linter.unnecessarySeqFocus false in
/-- The generator map for the explicit `Cl(2,0) ≃ Mat₂(ℝ)` model. -/
def realCl20ToMatrixLin : (ℝ × ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ where
  toFun v := !![v.1, v.2; v.2, -v.1]
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' a x := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
set_option linter.unnecessarySeqFocus false in
theorem realCl20ToMatrixLin_sq (v : ℝ × ℝ) :
    realCl20ToMatrixLin v * realCl20ToMatrixLin v =
      algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) (realCl20Form v) := by
  obtain ⟨a, b⟩ := v
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [realCl20ToMatrixLin, Matrix.mul_apply, Matrix.algebraMap_matrix_apply] <;> ring_nf
noncomputable def realCl20ToMatrix :
    CliffordAlgebra realCl20Form →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  CliffordAlgebra.lift realCl20Form ⟨realCl20ToMatrixLin, realCl20ToMatrixLin_sq⟩
@[simp]
theorem realCl20ToMatrix_ι (v : ℝ × ℝ) :
    realCl20ToMatrix (CliffordAlgebra.ι realCl20Form v) =
      !![v.1, v.2; v.2, -v.1] := by
  simpa [realCl20ToMatrix, realCl20ToMatrixLin] using
    (CliffordAlgebra.lift_ι_apply realCl20ToMatrixLin realCl20ToMatrixLin_sq v)
set_option linter.unnecessarySeqFocus false in
set_option maxHeartbeats 800000 in
theorem realCl20ToMatrix_surjective : Function.Surjective realCl20ToMatrix := by
  intro A
  let e1 : CliffordAlgebra realCl20Form := CliffordAlgebra.ι realCl20Form ((1 : ℝ), 0)
  let e2 : CliffordAlgebra realCl20Form := CliffordAlgebra.ι realCl20Form ((0 : ℝ), 1)
  refine ⟨((A 0 0 + A 1 1) / 2) • (1 : CliffordAlgebra realCl20Form) +
      ((A 0 0 - A 1 1) / 2) • e1 +
      ((A 0 1 + A 1 0) / 2) • e2 +
      ((A 0 1 - A 1 0) / 2) • (e1 * e2), ?_⟩
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [e1, e2] <;> ring_nf
theorem realCl20Clifford_finrank :
    Module.finrank ℝ (CliffordAlgebra realCl20Form) = 4 := by
  letI : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  calc
    Module.finrank ℝ (CliffordAlgebra realCl20Form) =
        Module.finrank ℝ (ExteriorAlgebra ℝ (ℝ × ℝ)) := by
      exact LinearEquiv.finrank_eq (CliffordAlgebra.equivExterior realCl20Form)
    _ = Fintype.card (Finset (Fin 2)) := by
      exact Module.finrank_eq_card_basis ((Module.Basis.finTwoProd ℝ).ExteriorAlgebra)
    _ = 4 := by
      simp
theorem realCl20Matrix_finrank :
    Module.finrank ℝ (Matrix (Fin 2) (Fin 2) ℝ) = 4 := by
  rw [Module.finrank_matrix]
  norm_num
theorem realCl20ToMatrix_injective : Function.Injective realCl20ToMatrix := by
  have hcl_succ : Module.finrank ℝ (CliffordAlgebra realCl20Form) = Nat.succ 3 := by
    simpa using realCl20Clifford_finrank
  letI : FiniteDimensional ℝ (CliffordAlgebra realCl20Form) :=
    FiniteDimensional.of_finrank_eq_succ hcl_succ
  have hdim : Module.finrank ℝ (CliffordAlgebra realCl20Form) =
      Module.finrank ℝ (Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [realCl20Clifford_finrank, realCl20Matrix_finrank]
  simpa using
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := realCl20ToMatrix.toLinearMap) hdim).mpr realCl20ToMatrix_surjective)
noncomputable def realCl20EquivMatrix2 :
    CliffordAlgebra realCl20Form ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  AlgEquiv.ofBijective realCl20ToMatrix
    ⟨realCl20ToMatrix_injective, realCl20ToMatrix_surjective⟩
@[simp]
theorem realCl20EquivMatrix2_apply_ι (v : ℝ × ℝ) :
    realCl20EquivMatrix2 (CliffordAlgebra.ι realCl20Form v) =
      !![v.1, v.2; v.2, -v.1] := by
  exact realCl20ToMatrix_ι v
abbrev realCl03Form : QuadraticForm ℝ ((ℝ × ℝ) × ℝ) :=
  CliffordAlgebra.EquivEven.Q' realCl02Form
@[simp]
theorem realCl03Form_apply (x : ((ℝ × ℝ) × ℝ)) :
    realCl03Form x = -(x.1.1 * x.1.1) - x.1.2 * x.1.2 - x.2 * x.2 := by
  obtain ⟨⟨x1, x2⟩, x3⟩ := x
  simp [realCl03Form]
  ring
abbrev realCl30Form : QuadraticForm ℝ ((ℝ × ℝ) × ℝ) :=
  -realCl03Form
@[simp]
theorem realCl30Form_apply (x : ((ℝ × ℝ) × ℝ)) :
    realCl30Form x = x.1.1 * x.1.1 + x.1.2 * x.1.2 + x.2 * x.2 := by
  rw [realCl30Form]
  simp
  ring
noncomputable def realEvenCl30EquivQuaternion :
    CliffordAlgebra.even realCl30Form ≃ₐ[ℝ] ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)] := by
  simpa [realCl30Form, realCl03Form, realCl02Form] using
    (((CliffordAlgebra.evenEquivEvenNeg (Q := realCl03Form)).symm.trans
      (CliffordAlgebra.equivEven realCl02Form).symm).trans
      realCl02EquivQuaternion)
set_option linter.unnecessarySeqFocus false in
/-- The generator map for the explicit `Cl(3,0) ≃ Mat₂(ℂ)` model. -/
def realCl30ToComplexMatrixLin :
    ((ℝ × ℝ) × ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun v := !![(v.1.1 : ℂ), (v.1.2 : ℂ) - (v.2 : ℂ) * Complex.I;
      (v.1.2 : ℂ) + (v.2 : ℂ) * Complex.I, -(v.1.1 : ℂ)]
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' a x := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
set_option linter.unnecessarySeqFocus false in
theorem realCl30ToComplexMatrixLin_sq (v : ((ℝ × ℝ) × ℝ)) :
    realCl30ToComplexMatrixLin v * realCl30ToComplexMatrixLin v =
      algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℂ) (realCl30Form v) := by
  obtain ⟨⟨a, b⟩, c⟩ := v
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [realCl30ToComplexMatrixLin, Matrix.mul_apply, Matrix.algebraMap_matrix_apply] <;>
    ring_nf <;>
    simp [Complex.I_sq]
noncomputable def realCl30ToComplexMatrix :
    CliffordAlgebra realCl30Form →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  CliffordAlgebra.lift realCl30Form ⟨realCl30ToComplexMatrixLin,
    realCl30ToComplexMatrixLin_sq⟩
@[simp]
theorem realCl30ToComplexMatrix_ι (v : ((ℝ × ℝ) × ℝ)) :
    realCl30ToComplexMatrix (CliffordAlgebra.ι realCl30Form v) =
      !![(v.1.1 : ℂ), (v.1.2 : ℂ) - (v.2 : ℂ) * Complex.I;
        (v.1.2 : ℂ) + (v.2 : ℂ) * Complex.I, -(v.1.1 : ℂ)] := by
  simpa [realCl30ToComplexMatrix, realCl30ToComplexMatrixLin] using
    (CliffordAlgebra.lift_ι_apply realCl30ToComplexMatrixLin
      realCl30ToComplexMatrixLin_sq v)
set_option linter.unnecessarySeqFocus false in
set_option maxHeartbeats 1200000 in
theorem realCl30ToComplexMatrix_surjective : Function.Surjective realCl30ToComplexMatrix := by
  intro A
  let e1 : CliffordAlgebra realCl30Form := CliffordAlgebra.ι realCl30Form (((1 : ℝ), 0), 0)
  let e2 : CliffordAlgebra realCl30Form := CliffordAlgebra.ι realCl30Form (((0 : ℝ), 1), 0)
  let e3 : CliffordAlgebra realCl30Form := CliffordAlgebra.ι realCl30Form (((0 : ℝ), 0), 1)
  refine ⟨((((A 0 0).re + (A 1 1).re) / 2) • (1 : CliffordAlgebra realCl30Form)) +
      ((((A 0 0).re - (A 1 1).re) / 2) • e1) +
      ((((A 0 1).re + (A 1 0).re) / 2) • e2) +
      ((((A 0 1).re - (A 1 0).re) / 2) • (e1 * e2)) +
      ((((A 1 0).im - (A 0 1).im) / 2) • e3) +
      ((-((A 0 1).im + (A 1 0).im) / 2) • (e1 * e3)) +
      ((((A 0 0).im - (A 1 1).im) / 2) • (e2 * e3)) +
      ((((A 0 0).im + (A 1 1).im) / 2) • (e1 * e2 * e3)), ?_⟩
  ext i j <;> fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    simp [e1, e2, e3] <;>
    ring_nf
theorem realCl30Clifford_finrank :
    Module.finrank ℝ (CliffordAlgebra realCl30Form) = 8 := by
  letI : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  let b : Module.Basis (Fin 2 ⊕ Unit) ℝ ((ℝ × ℝ) × ℝ) :=
    (Module.Basis.finTwoProd ℝ).prod (Module.Basis.singleton Unit ℝ)
  let e : Fin 2 ⊕ Unit ≃ Fin 3 :=
    (Equiv.sumCongr (Equiv.refl (Fin 2)) finOneEquiv.symm).trans finSumFinEquiv
  let b3 : Module.Basis (Fin 3) ℝ ((ℝ × ℝ) × ℝ) := b.reindex e
  calc
    Module.finrank ℝ (CliffordAlgebra realCl30Form) =
        Module.finrank ℝ (ExteriorAlgebra ℝ ((ℝ × ℝ) × ℝ)) := by
      exact LinearEquiv.finrank_eq (CliffordAlgebra.equivExterior realCl30Form)
    _ = Fintype.card (Finset (Fin 3)) := by
      exact Module.finrank_eq_card_basis b3.ExteriorAlgebra
    _ = 8 := by
      simp
theorem realCl30ComplexMatrix_finrank :
    Module.finrank ℝ (Matrix (Fin 2) (Fin 2) ℂ) = 8 := by
  rw [finrank_real_of_complex]
  rw [Module.finrank_matrix]
  norm_num
theorem realCl30ToComplexMatrix_injective : Function.Injective realCl30ToComplexMatrix := by
  have hcl_succ : Module.finrank ℝ (CliffordAlgebra realCl30Form) = Nat.succ 7 := by
    simpa using realCl30Clifford_finrank
  letI : FiniteDimensional ℝ (CliffordAlgebra realCl30Form) :=
    FiniteDimensional.of_finrank_eq_succ hcl_succ
  have hdim : Module.finrank ℝ (CliffordAlgebra realCl30Form) =
      Module.finrank ℝ (Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [realCl30Clifford_finrank, realCl30ComplexMatrix_finrank]
  simpa using
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := realCl30ToComplexMatrix.toLinearMap) hdim).mpr
      realCl30ToComplexMatrix_surjective)
noncomputable def realCl30EquivComplexMatrix2 :
    CliffordAlgebra realCl30Form ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  AlgEquiv.ofBijective realCl30ToComplexMatrix
    ⟨realCl30ToComplexMatrix_injective, realCl30ToComplexMatrix_surjective⟩
@[simp]
theorem realCl30EquivComplexMatrix2_apply_ι (v : ((ℝ × ℝ) × ℝ)) :
    realCl30EquivComplexMatrix2 (CliffordAlgebra.ι realCl30Form v) =
      !![(v.1.1 : ℂ), (v.1.2 : ℂ) - (v.2 : ℂ) * Complex.I;
        (v.1.2 : ℂ) + (v.2 : ℂ) * Complex.I, -(v.1.1 : ℂ)] := by
  exact realCl30ToComplexMatrix_ι v
noncomputable def realEvenCl03EquivQuaternion :
    CliffordAlgebra.even realCl03Form ≃ₐ[ℝ] ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)] := by
  simpa [realCl03Form] using
    ((CliffordAlgebra.equivEven realCl02Form).symm.trans realCl02EquivQuaternion)
@[simp]
theorem realEvenCl03EquivQuaternion_apply_star (x : CliffordAlgebra.even realCl03Form) :
    realEvenCl03EquivQuaternion
        ⟨star (x : CliffordAlgebra realCl03Form), by
          simpa [CliffordAlgebra.even, CliffordAlgebra.star_def,
            CliffordAlgebra.reverse_mem_evenOdd_iff, CliffordAlgebra.involute_mem_evenOdd_iff] using x.2⟩ =
      star (realEvenCl03EquivQuaternion x) := by
  change realCl02EquivQuaternion
      ((CliffordAlgebra.equivEven realCl02Form).symm
        ⟨star (x : CliffordAlgebra realCl03Form), by
          simpa [CliffordAlgebra.even, CliffordAlgebra.star_def,
            CliffordAlgebra.reverse_mem_evenOdd_iff, CliffordAlgebra.involute_mem_evenOdd_iff] using x.2⟩) =
    star (realCl02EquivQuaternion ((CliffordAlgebra.equivEven realCl02Form).symm x))
  rw [cliffordEquivEven_symm_apply_star, realCl02EquivQuaternion_apply_star]
@[simp]
theorem realEvenCl03EquivQuaternion_apply_bilin
    (x y : ((ℝ × ℝ) × ℝ)) :
    realEvenCl03EquivQuaternion ((CliffordAlgebra.even.ι realCl03Form).bilin x y) =
      (⟨-(x.1.1 * y.1.1 + x.1.2 * y.1.2 + x.2 * y.2),
        x.2 * y.1.1 - x.1.1 * y.2,
        x.2 * y.1.2 - x.1.2 * y.2,
        x.1.1 * y.1.2 - x.1.2 * y.1.1⟩ :
        ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)]) := by
  obtain ⟨⟨x1, x2⟩, x3⟩ := x
  obtain ⟨⟨y1, y2⟩, y3⟩ := y
  change
    realCl02EquivQuaternion
        ((CliffordAlgebra.equivEven realCl02Form).symm
          ((CliffordAlgebra.even.ι realCl03Form).bilin ((x1, x2), x3) ((y1, y2), y3))) =
      _
  rw [show
      (CliffordAlgebra.equivEven realCl02Form).symm
          ((CliffordAlgebra.even.ι realCl03Form).bilin ((x1, x2), x3) ((y1, y2), y3)) =
        CliffordAlgebra.ofEven realCl02Form
          ((CliffordAlgebra.even.ι realCl03Form).bilin ((x1, x2), x3) ((y1, y2), y3)) by
      rfl]
  rw [CliffordAlgebra.ofEven_ι]
  ext <;> simp [realCl02EquivQuaternion_apply_ι] <;> ring
noncomputable def spinGroupRealCl03ToQuaternion :
    spinGroup realCl03Form →* ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)] :=
  realEvenCl03EquivQuaternion.toMonoidHom.comp (spinGroupToEven realCl03Form)
theorem spinGroupRealCl03ToQuaternion_mem_unitary (x : spinGroup realCl03Form) :
    spinGroupRealCl03ToQuaternion x ∈ unitary ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)] := by
  rw [Unitary.mem_iff]
  let x₀ : CliffordAlgebra.even realCl03Form := spinGroupToEven realCl03Form x
  let xStar : CliffordAlgebra.even realCl03Form := ⟨star (x : CliffordAlgebra realCl03Form), by
    simpa [CliffordAlgebra.even, CliffordAlgebra.even_toSubmodule, CliffordAlgebra.star_def,
      CliffordAlgebra.reverse_mem_evenOdd_iff, CliffordAlgebra.involute_mem_evenOdd_iff] using
      (spinGroup.mem_even x.prop)⟩
  constructor
  · change star (realEvenCl03EquivQuaternion x₀) * realEvenCl03EquivQuaternion x₀ = 1
    rw [← realEvenCl03EquivQuaternion_apply_star, ← map_mul]
    have hx : xStar * x₀ = 1 := by
      ext
      exact spinGroup.coe_star_mul_self x
    change realEvenCl03EquivQuaternion (xStar * x₀) = 1
    rw [hx, map_one]
  · change realEvenCl03EquivQuaternion x₀ * star (realEvenCl03EquivQuaternion x₀) = 1
    rw [← realEvenCl03EquivQuaternion_apply_star, ← map_mul]
    have hx : x₀ * xStar = 1 := by
      ext
      exact spinGroup.coe_mul_star_self x
    change realEvenCl03EquivQuaternion (x₀ * xStar) = 1
    rw [hx, map_one]
noncomputable def spinGroupRealCl03ToUnitaryQuaternion :
    spinGroup realCl03Form →* unitary ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)] :=
  (spinGroupRealCl03ToQuaternion).codRestrict
    (unitary ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)]) spinGroupRealCl03ToQuaternion_mem_unitary
theorem spinGroupRealCl03ToUnitaryQuaternion_injective :
    Function.Injective spinGroupRealCl03ToUnitaryQuaternion := by
  intro x y h
  have h' : spinGroupRealCl03ToQuaternion x = spinGroupRealCl03ToQuaternion y := congrArg Subtype.val h
  have hEven : spinGroupToEven realCl03Form x = spinGroupToEven realCl03Form y := by
    apply realEvenCl03EquivQuaternion.injective
    simpa [spinGroupRealCl03ToQuaternion] using h'
  apply Subtype.ext
  simpa [spinGroupToEven] using congrArg Subtype.val hEven
theorem unitaryQuaternion_normSq_eq_one (q : unitary ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)]) :
    Quaternion.normSq (q : ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)]) = 1 := by
  have hstar :
      (star q : ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)]) * q =
        (((Quaternion.normSq (q : ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)])) : ℝ) :
          ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)]) := by
    exact Quaternion.star_mul_self (a := (q : ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)]))
  have hnorm_coe :
      (((Quaternion.normSq (q : ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)])) : ℝ) :
        ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)]) = 1 := by
    exact hstar.symm.trans (Unitary.coe_star_mul_self q)
  apply Quaternion.coe_injective
  exact hnorm_coe
theorem unitaryQuaternion_sqSum_eq_one (q : unitary ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)]) :
    (q : ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)]).re ^ 2 +
      (q : ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)]).imI ^ 2 +
      (q : ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)]).imJ ^ 2 +
      (q : ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)]).imK ^ 2 = 1 := by
  have h := unitaryQuaternion_normSq_eq_one q
  have hdef := Quaternion.normSq_def' (a := (q : ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)]))
  exact hdef.symm.trans h
abbrev quaternionLeftVector (q : ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)]) : ((ℝ × ℝ) × ℝ) :=
  ((q.imI, q.imJ), q.re)
abbrev quaternionRightVector (q : ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)]) : ((ℝ × ℝ) × ℝ) :=
  ((q.imI, q.imJ), -q.re)
theorem realCl03Form_leftVector_eq_neg_one
    (q : unitary ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)])
    (hk : (q : ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)]).imK = 0) :
    realCl03Form (quaternionLeftVector (q : ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)])) = -1 := by
  rw [realCl03Form_apply]
  have hq := unitaryQuaternion_sqSum_eq_one q
  nlinarith [hq, hk]
theorem realCl03Form_rightVector_eq_neg_one
    (q : unitary ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)])
    (hk : (q : ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)]).imK = 0) :
    realCl03Form (quaternionRightVector (q : ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)])) = -1 := by
  rw [realCl03Form_apply]
  have hq := unitaryQuaternion_sqSum_eq_one q
  nlinarith [hq, hk]
theorem realEvenCl03EquivQuaternion_apply_bilin_slice
    (p r : unitary ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)])
    (hp : (p : ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)]).imK = 0)
    (hr : (r : ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)]).imK = 0) :
    realEvenCl03EquivQuaternion
        ((CliffordAlgebra.even.ι realCl03Form).bilin
          (quaternionLeftVector (p : ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)]))
          (quaternionRightVector (r : ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)]))) =
      ((p : ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)]) * r :
        ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)]) := by
  ext <;> (simp [realEvenCl03EquivQuaternion_apply_bilin, hp, hr]; try ring)
noncomputable def realSpin03LeftSlice
    (q : unitary ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)]) :
    unitary ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)] := by
  by_cases h : (q : ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)]).imJ = 0 ∧
      (q : ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)]).imK = 0
  · exact 1
  · let c : ℝ := (q : ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)]).imJ
    let d : ℝ := (q : ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)]).imK
    let s : ℝ := Real.sqrt (c ^ 2 + d ^ 2)
    have hs_sq : s ^ 2 = c ^ 2 + d ^ 2 := by
      dsimp [s]
      nlinarith [Real.sq_sqrt (show 0 ≤ c ^ 2 + d ^ 2 by positivity)]
    have hs : s ≠ 0 := by
      intro hs
      apply h
      constructor <;> nlinarith [hs_sq]
    refine ⟨⟨c / s, d / s, 0, 0⟩, ?_⟩
    have hsum : c / s * (c / s) + d / s * (d / s) = 1 := by
      field_simp [hs]
      nlinarith [hs_sq]
    rw [Unitary.mem_iff]
    constructor
    · ext <;> (simp [hsum]; try ring)
    · ext <;> (simp [hsum]; try ring)
noncomputable def realSpin03RightSlice
    (q : unitary ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)]) :
    unitary ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)] :=
  star (realSpin03LeftSlice q) * q
@[simp]
theorem realSpin03LeftSlice_imK
    (q : unitary ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)]) :
    ((realSpin03LeftSlice q : unitary ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)]) :
        ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)]).imK = 0 := by
  by_cases h : (q : ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)]).imJ = 0 ∧
      (q : ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)]).imK = 0
  · simp [realSpin03LeftSlice, h]
  · simp [realSpin03LeftSlice, h]
@[simp]
theorem realSpin03RightSlice_imK
    (q : unitary ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)]) :
    ((realSpin03RightSlice q : unitary ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)]) :
        ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)]).imK = 0 := by
  by_cases h : (q : ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)]).imJ = 0 ∧
      (q : ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)]).imK = 0
  · simp [realSpin03RightSlice, realSpin03LeftSlice, h]
  · let a : ℝ := (q : ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)]).re
    let b : ℝ := (q : ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)]).imI
    let c : ℝ := (q : ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)]).imJ
    let d : ℝ := (q : ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)]).imK
    let s : ℝ := Real.sqrt (c ^ 2 + d ^ 2)
    have hs_sq : s ^ 2 = c ^ 2 + d ^ 2 := by
      dsimp [s]
      nlinarith [Real.sq_sqrt (show 0 ≤ c ^ 2 + d ^ 2 by positivity)]
    have hs : s ≠ 0 := by
      intro hs
      apply h
      constructor <;> nlinarith [hs_sq]
    simp [realSpin03RightSlice, realSpin03LeftSlice, h]
    field_simp [hs]
    ring
theorem realSpin03LeftSlice_mul_rightSlice
    (q : unitary ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)]) :
    (((realSpin03LeftSlice q : unitary ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)]) :
        ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)]) *
      ((realSpin03RightSlice q : unitary ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)]) :
        ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)])) =
      (q : ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)]) := by
  have hmul : realSpin03LeftSlice q * realSpin03RightSlice q = q := by
    calc
      realSpin03LeftSlice q * realSpin03RightSlice q =
          realSpin03LeftSlice q * (star (realSpin03LeftSlice q) * q) := by
            rfl
      _ = (realSpin03LeftSlice q * star (realSpin03LeftSlice q)) * q := by
            rw [mul_assoc]
      _ = 1 * q := by rw [Unitary.mul_star_self]
      _ = q := by simp
  exact congrArg Subtype.val hmul
noncomputable def realSpin03PreimageEven
    (q : unitary ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)]) :
    CliffordAlgebra.even realCl03Form :=
  (CliffordAlgebra.even.ι realCl03Form).bilin
    (quaternionLeftVector
      ((realSpin03LeftSlice q : unitary ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)]) :
        ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)]))
    (quaternionRightVector
      ((realSpin03RightSlice q : unitary ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)]) :
        ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)]))
noncomputable def unitaryQuaternionToSpinGroupRealCl03
    (q : unitary ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)]) :
    spinGroup realCl03Form := by
  have hLeft : realCl03Form
      (quaternionLeftVector
        ((realSpin03LeftSlice q : unitary ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)]) :
          ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)])) = -1 :=
    realCl03Form_leftVector_eq_neg_one (realSpin03LeftSlice q) (realSpin03LeftSlice_imK q)
  have hRight : realCl03Form
      (quaternionRightVector
        ((realSpin03RightSlice q : unitary ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)]) :
          ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)])) = -1 :=
    realCl03Form_rightVector_eq_neg_one (realSpin03RightSlice q) (realSpin03RightSlice_imK q)
  refine ⟨realSpin03PreimageEven q, ?_⟩
  refine ⟨?_, (realSpin03PreimageEven q).property⟩
  change
    (CliffordAlgebra.ι realCl03Form
        (quaternionLeftVector
          ((realSpin03LeftSlice q : unitary ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)]) :
            ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)])) *
      CliffordAlgebra.ι realCl03Form
        (quaternionRightVector
          ((realSpin03RightSlice q : unitary ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)]) :
            ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)]))) ∈
      pinGroup realCl03Form
  exact Submonoid.mul_mem _
    (iota_mem_pinGroup_of_quadratic_eq_neg_one (Q := realCl03Form)
      (quaternionLeftVector
        ((realSpin03LeftSlice q : unitary ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)]) :
          ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)])) hLeft)
    (iota_mem_pinGroup_of_quadratic_eq_neg_one (Q := realCl03Form)
      (quaternionRightVector
        ((realSpin03RightSlice q : unitary ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)]) :
          ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)])) hRight)
@[simp]
theorem spinGroupRealCl03ToUnitaryQuaternion_apply_preimage
    (q : unitary ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)]) :
    spinGroupRealCl03ToUnitaryQuaternion (unitaryQuaternionToSpinGroupRealCl03 q) = q := by
  apply Subtype.ext
  change
    realEvenCl03EquivQuaternion
      (spinGroupToEven realCl03Form (unitaryQuaternionToSpinGroupRealCl03 q)) = (q :
        ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)])
  have hEven :
      spinGroupToEven realCl03Form (unitaryQuaternionToSpinGroupRealCl03 q) = realSpin03PreimageEven q := by
    apply Subtype.ext
    simp [spinGroupToEven, unitaryQuaternionToSpinGroupRealCl03, realSpin03PreimageEven]
  rw [hEven, realSpin03PreimageEven, realEvenCl03EquivQuaternion_apply_bilin_slice
    (realSpin03LeftSlice q) (realSpin03RightSlice q)
    (realSpin03LeftSlice_imK q) (realSpin03RightSlice_imK q)]
  exact realSpin03LeftSlice_mul_rightSlice q
noncomputable def realSpin03EquivUnitaryQuaternion :
    spinGroup realCl03Form ≃* unitary ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)] :=
  MulEquiv.ofBijective spinGroupRealCl03ToUnitaryQuaternion
    ⟨spinGroupRealCl03ToUnitaryQuaternion_injective, fun q =>
      ⟨unitaryQuaternionToSpinGroupRealCl03 q,
        spinGroupRealCl03ToUnitaryQuaternion_apply_preimage q⟩⟩
abbrev realCl04Form : QuadraticForm ℝ (((ℝ × ℝ) × ℝ) × ℝ) :=
  CliffordAlgebra.EquivEven.Q' realCl03Form
noncomputable def realEvenCl04EquivCl03 :
    CliffordAlgebra.even realCl04Form ≃ₐ[ℝ] CliffordAlgebra realCl03Form :=
  (CliffordAlgebra.equivEven realCl03Form).symm
noncomputable def realCl11EquivMatrix2 :
    CliffordAlgebra realCl11Form ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ := by
  simpa [realCl11Form] using realClifford_1_1_equivMatrix2
noncomputable def realEvenCl11EquivProd :
    CliffordAlgebra.even realCl11Form ≃ₐ[ℝ] ℝ × ℝ := by
  let e₁ : Fin (2 ^ (1 - 1)) ≃ Fin 1 := Equiv.cast (by norm_num)
  let e : Fin (2 ^ (1 - 1)) ≃ Unit := e₁.trans finOneEquiv
  simpa [realCl11Form] using
    ((realSplitEvenCliffordEquivProdMatrix 1 (by decide)).trans
      (AlgEquiv.prodCongr
        (Matrix.reindexAlgEquiv ℝ ℝ e)
        (Matrix.reindexAlgEquiv ℝ ℝ e))).trans
      (AlgEquiv.prodCongr
        (Matrix.uniqueAlgEquiv (R := ℝ) (A := ℝ) (m := Unit))
        (Matrix.uniqueAlgEquiv (R := ℝ) (A := ℝ) (m := Unit)))
abbrev realCl22Form : QuadraticForm ℝ ((Fin 2 ⊕ Fin 2) → ℝ) :=
  standardSignatureForm 2 2
noncomputable def realCl22EquivMatrix4 :
    CliffordAlgebra realCl22Form ≃ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℝ := by
  simpa [realCl22Form] using realSplitCliffordEquivMatrix 2
noncomputable def realEvenCl22EquivProdMatrix2 :
    CliffordAlgebra.even realCl22Form ≃ₐ[ℝ]
      Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ := by
  simpa [realCl22Form] using realSplitEvenCliffordEquivProdMatrix 2 (by decide)
namespace RealClassification
open scoped Quaternion
noncomputable def cl_0_1_even_equivReal :
    CliffordAlgebra.even Q_0_1 ≃ₐ[ℝ] ℝ := by
  simpa [Q_0_1, realCl01Form] using realEvenCl01EquivReal
noncomputable def cl_1_0_even_equivReal :
    CliffordAlgebra.even Q_1_0 ≃ₐ[ℝ] ℝ := by
  change CliffordAlgebra.even (QuadraticMap.sq (R := ℝ)) ≃ₐ[ℝ] ℝ
  rw [show QuadraticMap.sq (R := ℝ) = -Q_0_1 by
    ext r
    simp [Q_0_1, CliffordAlgebraComplex.Q]]
  exact (CliffordAlgebra.evenEquivEvenNeg (Q := Q_0_1)).symm.trans
    cl_0_1_even_equivReal
noncomputable def cl_0_2_even_equivComplex :
    CliffordAlgebra.even Q_0_2 ≃ₐ[ℝ] ℂ := by
  change CliffordAlgebra.even (CliffordAlgebraQuaternion.Q (-1 : ℝ) (-1 : ℝ)) ≃ₐ[ℝ] ℂ
  rw [← realCl02Form_eq_quaternionQ]
  exact realEvenCl02EquivComplex
abbrev Q_2_0 : QuadraticForm ℝ (ℝ × ℝ) :=
  realCl20Form
noncomputable def cl_2_0_equivMatrix2 :
    CliffordAlgebra Q_2_0 ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ := by
  simpa [Q_2_0] using realCl20EquivMatrix2
noncomputable def cl_2_0_even_equivComplex :
    CliffordAlgebra.even Q_2_0 ≃ₐ[ℝ] ℂ := by
  simpa [Q_2_0] using realEvenCl20EquivComplex
abbrev Q_3_0 : QuadraticForm ℝ ((ℝ × ℝ) × ℝ) :=
  realCl30Form
noncomputable def cl_3_0_equivComplexMatrix2 :
    CliffordAlgebra Q_3_0 ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ := by
  simpa [Q_3_0] using realCl30EquivComplexMatrix2
noncomputable def cl_3_0_even_equivQuaternion :
    CliffordAlgebra.even Q_3_0 ≃ₐ[ℝ] ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)] := by
  simpa [Q_3_0] using realEvenCl30EquivQuaternion
abbrev Q_1_1 : QuadraticForm ℝ ((Fin 1 ⊕ Fin 1) → ℝ) :=
  realCl11Form
noncomputable def cl_1_1_equivMatrix2 :
    CliffordAlgebra Q_1_1 ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ := by
  simpa [Q_1_1] using realCl11EquivMatrix2
noncomputable def cl_1_1_even_equivRealProd :
    CliffordAlgebra.even Q_1_1 ≃ₐ[ℝ] ℝ × ℝ := by
  simpa [Q_1_1] using realEvenCl11EquivProd
abbrev Q_2_2 : QuadraticForm ℝ ((Fin 2 ⊕ Fin 2) → ℝ) :=
  realCl22Form
noncomputable def cl_2_2_equivMatrix4 :
    CliffordAlgebra Q_2_2 ≃ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℝ := by
  simpa [Q_2_2] using realCl22EquivMatrix4
noncomputable def cl_2_2_even_equivProdMatrix2 :
    CliffordAlgebra.even Q_2_2 ≃ₐ[ℝ]
      Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ := by
  simpa [Q_2_2] using realEvenCl22EquivProdMatrix2
end RealClassification
end
end Spinor



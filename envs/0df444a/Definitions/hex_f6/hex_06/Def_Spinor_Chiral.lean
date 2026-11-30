-- Prove2me | Definitions.hex_f6.hex_06.Def_Spinor_Chiral
-- name    : Spinor_Chiral
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T06:17:33.891368+00:00
-- url     : https://prove2.me/theorems/f606f295-5d1b-5167-904f-f0cce8ea588d
-- title:
--   Chiral
-- statement:
--   Definitions and structural lemmas for Chiral, from Arthur742Ramos (see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned SpinorLean: Real and Complex Spinor Representations and Split-Levi Spin Isometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Chiral.lean

import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Definitions.hex_3d.hex_cc.Def_Spinor_SpinRep
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
import Theorems.hex_88.hex_52.Thm_Spinor_evenSplitSpin_smul_def
import Theorems.hex_40.hex_d9.Thm_Spinor_oddSplitSpin_smul_def
import Theorems.hex_d4.hex_d5.Thm_Spinor_spinRepresentation_apply
import Theorems.hex_20.hex_1e.Thm_Spinor_spinRepresentation_eq_one_iff
attribute [local simp] QuadraticForm.isTotallyIsotropic_bot
attribute [local simp] Spinor.evenSplitSpin_smul_def
attribute [local simp] Spinor.oddSplitSpin_smul_def
attribute [local simp] Spinor.spinRepresentation_apply
attribute [local simp] Spinor.spinRepresentation_eq_one_iff


set_option autoImplicit false
namespace Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M) [Invertible (2 : R)]
def chiralSubmodule (i : ZMod 2) : Submodule R (SpinorModule (R := R) (M := M) Q) :=
  Submodule.comap (CliffordAlgebra.equivExterior Q).symm.toLinearMap (CliffordAlgebra.evenOdd Q i)
abbrev positiveChiral : Submodule R (SpinorModule (R := R) (M := M) Q) :=
  chiralSubmodule (R := R) (M := M) Q 0
abbrev negativeChiral : Submodule R (SpinorModule (R := R) (M := M) Q) :=
  chiralSubmodule (R := R) (M := M) Q 1
@[simp]
theorem mem_chiralSubmodule_iff {i : ZMod 2} {x : SpinorModule (R := R) (M := M) Q} :
    x ∈ chiralSubmodule (R := R) (M := M) Q i ↔
      (CliffordAlgebra.equivExterior Q).symm x ∈ CliffordAlgebra.evenOdd Q i := by
  rfl
@[simp]
theorem mem_positiveChiral_iff {x : SpinorModule (R := R) (M := M) Q} :
    x ∈ positiveChiral (R := R) (M := M) Q ↔
      (CliffordAlgebra.equivExterior Q).symm x ∈ CliffordAlgebra.evenOdd Q 0 := by
  rfl
@[simp]
theorem mem_negativeChiral_iff {x : SpinorModule (R := R) (M := M) Q} :
    x ∈ negativeChiral (R := R) (M := M) Q ↔
      (CliffordAlgebra.equivExterior Q).symm x ∈ CliffordAlgebra.evenOdd Q 1 := by
  rfl
section ZeroFormChosenModel
variable {K : Type uR} [Field K]
variable {V : Type uM} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable (W : Submodule K V)
variable [Invertible (2 : K)]
omit [FiniteDimensional K V] in
@[simp]
theorem equivExterior_zero :
    CliffordAlgebra.equivExterior (0 : QuadraticForm K W) = LinearEquiv.refl K _ := by
  ext x
  simp [CliffordAlgebra.equivExterior, CliffordAlgebra.changeFormEquiv]
omit [FiniteDimensional K V] in
@[simp]
theorem equivExterior_zero_symm :
    (CliffordAlgebra.equivExterior (0 : QuadraticForm K W)).symm = LinearEquiv.refl K _ := by
  simpa using congrArg LinearEquiv.symm (equivExterior_zero (K := K) (W := W))
omit [FiniteDimensional K V] in
@[simp]
theorem equivExterior_zero_symm_apply (x : SpinorModule (R := K) (M := W) (0 : QuadraticForm K W)) :
    (CliffordAlgebra.equivExterior (0 : QuadraticForm K W)).symm x = x := by
  simpa using congrArg (fun e => e x) (equivExterior_zero_symm (K := K) (W := W))
end ZeroFormChosenModel
@[simp]
theorem cliffordAction_symm_apply (a : CliffordAlgebra Q) (v : SpinorModule (R := R) (M := M) Q) :
    (CliffordAlgebra.equivExterior Q).symm (cliffordAction Q a v) =
      a * (CliffordAlgebra.equivExterior Q).symm v := by
  rw [cliffordAction_apply]
  exact (CliffordAlgebra.equivExterior Q).left_inv _
theorem cliffordAction_symm_mem_evenOdd {a : CliffordAlgebra Q} (ha : a ∈ CliffordAlgebra.evenOdd Q 0)
    {i : ZMod 2} {v : SpinorModule (R := R) (M := M) Q}
    (hv : (CliffordAlgebra.equivExterior Q).symm v ∈ CliffordAlgebra.evenOdd Q i) :
    (CliffordAlgebra.equivExterior Q).symm (cliffordAction Q a v) ∈ CliffordAlgebra.evenOdd Q i := by
  have hv' :
      (CliffordAlgebra.changeForm
        (CliffordAlgebra.changeForm.neg_proof CliffordAlgebra.changeForm.associated_neg_proof)) v ∈
        CliffordAlgebra.evenOdd Q i := by
    simpa [CliffordAlgebra.equivExterior] using hv
  have hm :
      a *
          (CliffordAlgebra.changeForm
            (CliffordAlgebra.changeForm.neg_proof CliffordAlgebra.changeForm.associated_neg_proof)) v ∈
        CliffordAlgebra.evenOdd Q (0 + i) :=
    SetLike.mul_mem_graded (A := CliffordAlgebra.evenOdd Q) ha hv'
  rw [cliffordAction_symm_apply (Q := Q)]
  simpa [CliffordAlgebra.equivExterior] using hm
theorem cliffordAction_mem_chiralSubmodule {a : CliffordAlgebra Q} (ha : a ∈ CliffordAlgebra.evenOdd Q 0)
    {i : ZMod 2} {v : SpinorModule (R := R) (M := M) Q}
    (hv : v ∈ chiralSubmodule (R := R) (M := M) Q i) :
    cliffordAction Q a v ∈ chiralSubmodule (R := R) (M := M) Q i := by
  change (CliffordAlgebra.equivExterior Q).symm (cliffordAction Q a v) ∈ CliffordAlgebra.evenOdd Q i
  exact cliffordAction_symm_mem_evenOdd (Q := Q) ha hv
theorem spinRepresentation_mem_chiralSubmodule {x : spinGroup Q} {i : ZMod 2}
    {v : SpinorModule (R := R) (M := M) Q}
    (hv : v ∈ chiralSubmodule (R := R) (M := M) Q i) :
    spinRepresentation Q x v ∈ chiralSubmodule (R := R) (M := M) Q i := by
  simpa [spinRepresentation_apply] using
    cliffordAction_mem_chiralSubmodule
      (Q := Q) (a := x) (spinGroup.mem_even x.property) hv
def spinRepresentationOnChiral (i : ZMod 2) :
    spinGroup Q →* Module.End R (chiralSubmodule (R := R) (M := M) Q i) where
  toFun x :=
    LinearMap.restrict (spinRepresentation Q x)
      (fun v hv => spinRepresentation_mem_chiralSubmodule (Q := Q) (x := x) (i := i) hv)
  map_one' := by
    ext v
    simp [LinearMap.restrict_apply]
  map_mul' x y := by
    ext v
    simp [LinearMap.restrict_apply]
abbrev positiveSpinRepresentation :
    spinGroup Q →* Module.End R (positiveChiral (R := R) (M := M) Q) :=
  spinRepresentationOnChiral (R := R) (M := M) Q 0
abbrev negativeSpinRepresentation :
    spinGroup Q →* Module.End R (negativeChiral (R := R) (M := M) Q) :=
  spinRepresentationOnChiral (R := R) (M := M) Q 1
end Spinor



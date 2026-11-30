-- Prove2me | solution 1 for Spinor.hyperbolicClifford_eq_algebraMap_of_commute
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:25:04.507131+00:00
-- url     : https://prove2.me/submissions/9e8450f7-6422-4a61-982f-e32d7306dcad

import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
import Theorems.hex_1b.hex_84.Thm_Spinor_coe_basisTransvectionSpinOfDistinctAux
import Theorems.hex_88.hex_52.Thm_Spinor_evenSplitSpin_smul_def
import Theorems.hex_40.hex_d9.Thm_Spinor_oddSplitSpin_smul_def
import Theorems.hex_d4.hex_d5.Thm_Spinor_spinRepresentation_apply
import Theorems.hex_20.hex_1e.Thm_Spinor_spinRepresentation_eq_one_iff
attribute [local simp] QuadraticForm.isTotallyIsotropic_bot
attribute [local simp] Spinor.coe_basisTransvectionSpinOfDistinctAux
attribute [local simp] Spinor.evenSplitSpin_smul_def
attribute [local simp] Spinor.oddSplitSpin_smul_def
attribute [local simp] Spinor.spinRepresentation_apply
attribute [local simp] Spinor.spinRepresentation_eq_one_iff



set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [Invertible (2 : K)]
variable {Q : QuadraticForm K V} {W : Submodule K V}
namespace Spinor
theorem _root_.solution [FiniteDimensional K V]
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K W))
    (a : CliffordAlgebra Q) (hcomm : ∀ b : CliffordAlgebra Q, Commute a b) :
    ∃ r : K, a = algebraMap K (CliffordAlgebra Q) r := by
  let f : Module.End K (IsotropicExteriorModel (K := K) W) :=
    hyperbolicCliffordAction (K := K) (Q := Q) (W := W) e a
  have hfcenter : f ∈ Set.center (Module.End K (IsotropicExteriorModel (K := K) W)) := by
    rw [Semigroup.mem_center_iff]
    intro g
    obtain ⟨b, hb⟩ := hyperbolicCliffordAction_surjective (K := K) (Q := Q) (W := W) e g
    simpa [f, hb] using
      (congrArg (hyperbolicCliffordAction (K := K) (Q := Q) (W := W) e) (hcomm b).eq).symm
  rcases (Module.End.mem_center_iff.mp hfcenter) with ⟨r, hr, hfscalar⟩
  refine ⟨r, ?_⟩
  apply hyperbolicCliffordAction_injective (K := K) (Q := Q) (W := W) e
  calc
    hyperbolicCliffordAction (K := K) (Q := Q) (W := W) e a = f := rfl
    _ = Module.End.smulLeft r hr := hfscalar
    _ = algebraMap K (Module.End K (IsotropicExteriorModel (K := K) W)) r := by
          ext x
          simp [Module.End.smulLeft_eq, Algebra.smul_def]
    _ = hyperbolicCliffordAction (K := K) (Q := Q) (W := W) e
          (algebraMap K (CliffordAlgebra Q) r) := by
          symm
          exact (hyperbolicCliffordAction (K := K) (Q := Q) (W := W) e).commutes r
end Spinor

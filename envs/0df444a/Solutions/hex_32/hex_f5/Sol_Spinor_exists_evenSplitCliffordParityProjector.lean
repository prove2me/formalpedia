-- Prove2me | solution 1 for Spinor.exists_evenSplitCliffordParityProjector
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:17:57.888906+00:00
-- url     : https://prove2.me/submissions/699ff572-4aec-437b-9d53-57b117adff81

import Definitions.hex_ff.hex_c1.Def_Spinor_Basic
import Mathlib.Algebra.Algebra.Prod
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Projection
import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
attribute [local simp] QuadraticForm.isTotallyIsotropic_bot



set_option autoImplicit false
open Spinor
open scoped DirectSum
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [Invertible (2 : K)]
variable [FiniteDimensional K V]
namespace Spinor
theorem _root_.solution (W : Submodule K V) :
    ∃ a : CliffordAlgebra.even (QuadraticForm.dualProd K W),
      (∀ x : evenExteriorSubmodule (K := K) W,
        evenSplitCliffordAction (K := K) W a x = x) ∧
      ∀ x : oddExteriorSubmodule (K := K) W,
        oddSplitCliffordAction (K := K) W a x = 0 := by
  classical
  let b := Module.finBasis K W
  let p : Module.End K (IsotropicExteriorModel (K := K) W) :=
    Submodule.IsCompl.projection _ _ (evenExteriorSubmodule_isCompl (K := K) (W := W))
  obtain ⟨a, ha⟩ := splitCliffordAction_surjective (K := K) (W := W) b p
  obtain ⟨aEven, aOdd, haDecomp, _⟩ := Submodule.existsUnique_add_of_isCompl
    (CliffordAlgebra.evenOdd_isCompl (Q := QuadraticForm.dualProd K W)) a
  refine ⟨aEven, ?_, ?_⟩
  · intro x
    have hEven :
        splitCliffordAction (K := K) W (aEven : CliffordAlgebra (QuadraticForm.dualProd K W)) x ∈
          evenExteriorSubmodule (K := K) W :=
      splitCliffordAction_mem_evenExteriorSubmodule (K := K) (W := W) aEven.2 x.2
    have hOdd :
        splitCliffordAction (K := K) W (aOdd : CliffordAlgebra (QuadraticForm.dualProd K W)) x ∈
          oddExteriorSubmodule (K := K) W :=
      splitCliffordAction_mem_oddExteriorSubmodule_of_odd (K := K) (W := W) aOdd.2 x.2
    have hsum :
      splitCliffordAction (K := K) W (aEven : CliffordAlgebra (QuadraticForm.dualProd K W)) x +
          splitCliffordAction (K := K) W (aOdd : CliffordAlgebra (QuadraticForm.dualProd K W)) x =
          x := by
        calc
          splitCliffordAction (K := K) W (aEven : CliffordAlgebra (QuadraticForm.dualProd K W)) x +
              splitCliffordAction (K := K) W (aOdd : CliffordAlgebra (QuadraticForm.dualProd K W)) x =
            splitCliffordAction (K := K) W
              ((aEven : CliffordAlgebra (QuadraticForm.dualProd K W)) +
                (aOdd : CliffordAlgebra (QuadraticForm.dualProd K W))) x := by
              symm
              exact congrArg
                (fun f : Module.End K (IsotropicExteriorModel (K := K) W) => f x)
                ((splitCliffordAction (K := K) W).map_add
                  (aEven : CliffordAlgebra (QuadraticForm.dualProd K W))
                  (aOdd : CliffordAlgebra (QuadraticForm.dualProd K W)))
        _ = splitCliffordAction (K := K) W a x := by
              simpa using congrArg (fun z : CliffordAlgebra (QuadraticForm.dualProd K W) =>
                splitCliffordAction (K := K) W z x) haDecomp
        _ = p x := by
              simpa [p] using congrArg
                (fun f : Module.End K (IsotropicExteriorModel (K := K) W) => f x) ha
        _ = x := by
              change
                Submodule.IsCompl.projection _ _
                    (evenExteriorSubmodule_isCompl (K := K) (W := W)) x = x
              exact
                Submodule.IsCompl.projection_apply_left
                  (evenExteriorSubmodule_isCompl (K := K) (W := W)) x
    obtain ⟨u, v, _huv, huniqX⟩ := Submodule.existsUnique_add_of_isCompl
      (evenExteriorSubmodule_isCompl (K := K) (W := W)) (x : IsotropicExteriorModel (K := K) W)
    have huv0' : x = u ∧ (0 : oddExteriorSubmodule (K := K) W) = v := by
      simpa using huniqX x 0 (by simp)
    have huv0 : u = x ∧ v = 0 := ⟨huv0'.1.symm, huv0'.2.symm⟩
    have huvs :
        (⟨splitCliffordAction (K := K) W (aEven : CliffordAlgebra (QuadraticForm.dualProd K W)) x,
            hEven⟩ : evenExteriorSubmodule (K := K) W) = u ∧
          (⟨splitCliffordAction (K := K) W (aOdd : CliffordAlgebra (QuadraticForm.dualProd K W)) x,
            hOdd⟩ : oddExteriorSubmodule (K := K) W) = v := by
      exact huniqX
        ⟨splitCliffordAction (K := K) W (aEven : CliffordAlgebra (QuadraticForm.dualProd K W)) x,
          hEven⟩
        ⟨splitCliffordAction (K := K) W (aOdd : CliffordAlgebra (QuadraticForm.dualProd K W)) x,
          hOdd⟩
        hsum
    have hAct :
        splitCliffordAction (K := K) W (aEven : CliffordAlgebra (QuadraticForm.dualProd K W)) x =
          x := by
      exact congrArg Subtype.val (huvs.1.trans huv0.1)
    simpa [evenSplitClifford_smul_def] using (Subtype.ext hAct)
  · intro x
    have hOdd :
        splitCliffordAction (K := K) W (aEven : CliffordAlgebra (QuadraticForm.dualProd K W)) x ∈
          oddExteriorSubmodule (K := K) W :=
      splitCliffordAction_mem_oddExteriorSubmodule (K := K) (W := W) aEven.2 x.2
    have hEven :
        splitCliffordAction (K := K) W (aOdd : CliffordAlgebra (QuadraticForm.dualProd K W)) x ∈
          evenExteriorSubmodule (K := K) W :=
      splitCliffordAction_mem_evenExteriorSubmodule_of_odd (K := K) (W := W) aOdd.2 x.2
    have hsum :
      splitCliffordAction (K := K) W (aEven : CliffordAlgebra (QuadraticForm.dualProd K W)) x +
          splitCliffordAction (K := K) W (aOdd : CliffordAlgebra (QuadraticForm.dualProd K W)) x =
          0 := by
      calc
        splitCliffordAction (K := K) W (aEven : CliffordAlgebra (QuadraticForm.dualProd K W)) x +
            splitCliffordAction (K := K) W (aOdd : CliffordAlgebra (QuadraticForm.dualProd K W)) x =
          splitCliffordAction (K := K) W
            ((aEven : CliffordAlgebra (QuadraticForm.dualProd K W)) +
              (aOdd : CliffordAlgebra (QuadraticForm.dualProd K W))) x := by
              symm
              exact congrArg
                (fun f : Module.End K (IsotropicExteriorModel (K := K) W) => f x)
                ((splitCliffordAction (K := K) W).map_add
                  (aEven : CliffordAlgebra (QuadraticForm.dualProd K W))
                  (aOdd : CliffordAlgebra (QuadraticForm.dualProd K W)))
        _ = splitCliffordAction (K := K) W a x := by
              simpa using congrArg (fun z : CliffordAlgebra (QuadraticForm.dualProd K W) =>
                splitCliffordAction (K := K) W z x) haDecomp
        _ = p x := by
              simpa [p] using congrArg
                (fun f : Module.End K (IsotropicExteriorModel (K := K) W) => f x) ha
        _ = 0 := by
              change
                Submodule.IsCompl.projection _ _
                    (evenExteriorSubmodule_isCompl (K := K) (W := W)) x = 0
              exact
                (Submodule.IsCompl.projection_apply_eq_zero_iff
                  (evenExteriorSubmodule_isCompl (K := K) (W := W))).2 x.2
    have hsum' :
        splitCliffordAction (K := K) W (aOdd : CliffordAlgebra (QuadraticForm.dualProd K W)) x +
            splitCliffordAction (K := K) W (aEven : CliffordAlgebra (QuadraticForm.dualProd K W)) x =
          0 := by
      simpa [add_comm] using hsum
    obtain ⟨u, v, _huv, huniq0⟩ := Submodule.existsUnique_add_of_isCompl
      (evenExteriorSubmodule_isCompl (K := K) (W := W)) (0 : IsotropicExteriorModel (K := K) W)
    have huv0' :
        (0 : evenExteriorSubmodule (K := K) W) = u ∧
          (0 : oddExteriorSubmodule (K := K) W) = v := by
      simpa using huniq0 0 0 (by simp)
    have huv0 : u = 0 ∧ v = 0 := ⟨huv0'.1.symm, huv0'.2.symm⟩
    have huvs :
        (⟨splitCliffordAction (K := K) W (aOdd : CliffordAlgebra (QuadraticForm.dualProd K W)) x,
            hEven⟩ : evenExteriorSubmodule (K := K) W) = u ∧
          (⟨splitCliffordAction (K := K) W (aEven : CliffordAlgebra (QuadraticForm.dualProd K W)) x,
            hOdd⟩ : oddExteriorSubmodule (K := K) W) = v := by
      exact huniq0
        ⟨splitCliffordAction (K := K) W (aOdd : CliffordAlgebra (QuadraticForm.dualProd K W)) x,
          hEven⟩
        ⟨splitCliffordAction (K := K) W (aEven : CliffordAlgebra (QuadraticForm.dualProd K W)) x,
          hOdd⟩
        hsum'
    have hAct :
        splitCliffordAction (K := K) W (aEven : CliffordAlgebra (QuadraticForm.dualProd K W)) x =
          0 := by
      exact congrArg Subtype.val (huvs.2.trans huv0.2)
    simpa [oddSplitClifford_smul_def] using (Subtype.ext hAct)
end Spinor

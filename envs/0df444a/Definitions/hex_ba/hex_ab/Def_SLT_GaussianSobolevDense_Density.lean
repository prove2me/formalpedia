-- Prove2me | Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
-- name    : SLT_GaussianSobolevDense_Density
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:18:16.261354+00:00
-- url     : https://prove2.me/theorems/baab2a83-56d7-5527-a9be-4e4e58ae4a34
-- title:
--   Density
-- statement:
--   Definitions and structural lemmas for Density, from Yuanhe Zhang, Jason D. Lee, Fanghui Liu and contributors (YuanheZ/lean-stat-learning-theory; see pinned Apache-2.0 LICENSE and source headers)'s pinned Statistical learning theory in Lean 4 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
namespace GaussianSobolev
variable {n : ℕ}
end GaussianSobolev
namespace GaussianSobolevReal
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
noncomputable def GaussianSobolevNormSqReal (f : ℝ → ℝ) (γ : Measure ℝ) : ℝ≥0∞ :=
  eLpNorm f 2 γ ^ 2 + eLpNorm (fun x ↦ ‖fderiv ℝ f x‖) 2 γ ^ 2
def MemW12GaussianReal (f : ℝ → ℝ) (γ : Measure ℝ) : Prop :=
  MemLp f 2 γ ∧ MemLp (fun x ↦ fderiv ℝ f x) 2 γ
noncomputable def smoothCutoffRReal (R : ℝ) (x : ℝ) : ℝ :=
  GaussianSobolev.smoothCutoff (|x| / R)
noncomputable def equivE1Real : GaussianSobolev.E 1 ≃ ℝ :=
  (EuclideanSpace.equiv (Fin 1) ℝ).toEquiv.trans (Equiv.funUnique (Fin 1) ℝ)
lemma equivE1Real_apply (x : GaussianSobolev.E 1) : equivE1Real x = x 0 := by
  simp only [equivE1Real, Equiv.trans_apply, Equiv.funUnique_apply]
  rfl
noncomputable def linearIsometryEquivE1Real : GaussianSobolev.E 1 ≃ₗᵢ[ℝ] ℝ := by
  refine LinearIsometryEquiv.mk ?_ ?_
  · -- The linear equivalence
    exact {
      toFun := equivE1Real
      map_add' := fun x y => by simp only [equivE1Real, Equiv.trans_apply]; rfl
      map_smul' := fun r x => by simp only [equivE1Real, Equiv.trans_apply, RingHom.id_apply]; rfl
      invFun := equivE1Real.symm
      left_inv := equivE1Real.left_inv
      right_inv := equivE1Real.right_inv
    }
  · -- Isometry: ‖e(x)‖ = ‖x‖
    intro x
    show ‖equivE1Real x‖ = ‖x‖
    rw [equivE1Real_apply, Real.norm_eq_abs]
    -- ‖x‖ = |x 0| for x : E 1
    rw [EuclideanSpace.norm_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.sqrt_sq_eq_abs]
    rw [abs_norm, Real.norm_eq_abs]
noncomputable def toE1Fun (f : ℝ → ℝ) : GaussianSobolev.E 1 → ℝ :=
  f ∘ equivE1Real
noncomputable def fromE1Fun (g : GaussianSobolev.E 1 → ℝ) : ℝ → ℝ :=
  g ∘ equivE1Real.symm
noncomputable def measurableEquivE1Real : GaussianSobolev.E 1 ≃ᵐ ℝ :=
  linearIsometryEquivE1Real.toHomeomorph.toMeasurableEquiv
end GaussianSobolevReal



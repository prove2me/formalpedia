-- Prove2me | solution 1 for GlobalTheory.DefPt.Model.sum_sq_onMat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:59:07.842133+00:00
-- url     : https://prove2.me/submissions/6f89e752-6e68-46b6-823a-bc99e4b3debf

import Mathlib
import Definitions.hex_f3.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdelicOne
import Definitions.hex_c8.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsTvalNeZero
import Theorems.hex_37.hex_44.Thm_GlobalTheory_DefPt_Model_onMat_mulVec
import Theorems.hex_5c.hex_70.Thm_GlobalTheory_DualWeyl_coe_rho
import Theorems.hex_0a.hex_0a.Thm_GlobalTheory_DualWeyl_norm_toSpace_sq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DefPt GlobalTheory.DefPt.Model
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.DualWeyl MvPolynomial GlobalTheory.DefPt
open scoped Matrix
variable {T : Type} [Fintype T] [DecidableEq T] {N : T → ℕ} {n : ℕ}
namespace GlobalTheory.DefPt.Model
theorem _root_.solution (la : Fin n → ℕ) (X : Matrix (Fin n) (Fin n) ℂ) (f : nabla la ℂ) :
    ∑ i, ‖((onMat la * rhoMat la X) *ᵥ (basis la ℂ).repr f) i‖ ^ 2 = normSq la (Formalism.GradedWeylDivisibility.rowAct ℂ X f.1) := by
  have h : rhoMat la X *ᵥ (basis la ℂ).repr f = (basis la ℂ).repr (rho la ℂ Xᵀ f) :=
    LinearMap.toMatrix_mulVec_repr _ _ _ _
  rw [← Matrix.mulVec_mulVec, h, onMat_mulVec, ← EuclideanSpace.norm_sq_eq, LinearIsometryEquiv.norm_map,
    norm_toSpace_sq, coe_rho, Matrix.transpose_transpose]
end GlobalTheory.DefPt.Model

-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.phi_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:59:25.278919+00:00
-- url     : https://prove2.me/submissions/b87a0230-57e6-471a-bc98-9a1b31821a60

import Definitions.hex_86.hex_e4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_PhiMulVec
import Definitions.hex_22.hex_2f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_WbPartOfInWb
import Theorems.hex_32.hex_1b.Thm_PI_UnitaryGroupMassFormula_GsFr_sub_prW_X
import Theorems.hex_5a.hex_63.Thm_PI_UnitaryGroupMassFormula_GsFr_lift_X
import Theorems.hex_b7.hex_b0.Thm_PI_UnitaryGroupMassFormula_GsFr_lift_orth
import Theorems.hex_00.hex_a5.Thm_PI_UnitaryGroupMassFormula_GsFr_Phi_mulVec
import Theorems.hex_d4.hex_3b.Thm_PI_UnitaryGroupMassFormula_GsFr_ginv_cancel
import Theorems.hex_49.hex_42.Thm_PI_UnitaryGroupMassFormula_GsFr_hH_sq
import Theorems.hex_8f.hex_2a.Thm_PI_UnitaryGroupMassFormula_GsFr_herm_add_X
import Theorems.hex_fb.hex_55.Thm_PI_UnitaryGroupMassFormula_GsFr_inv_uh
import Theorems.hex_f4.hex_3b.Thm_PI_UnitaryGroupMassFormula_GsFr_prW_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
open Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
namespace PI.UnitaryGroupMassFormula.GsFr
open PI.UnitaryGroupMassFormula.DLm.Gram
section loca2
variable {k r : ℕ}
private lemma herm_GV_lemma {y : B.Mat k r} (hy : y ∈ B.GV k r) (v w : Fin (2 * r + k + 1) → ℂ) :
    herm (Hpk k r) (y *ᵥ v) (y *ᵥ w) = herm (Hpk k r) v w := by
  have h1 : y * y⁻¹ = 1 := by
    ext i j
    have := congrFun (ginv_cancel hy (Pi.single j 1)) i
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Pi.single_apply, Matrix.one_apply, eq_comm]
      using this
  have h2 : y⁻¹ * y = 1 := by
    first
      | exact mul_eq_one_comm.mp h1
      | exact Matrix.mul_eq_one_comm.1 h1
      | exact Matrix.nonsing_inv_mul y
          (IsUnit.of_mul_eq_one _ (by rw [← Matrix.det_mul, h1, Matrix.det_one]))
  have h3 : yᴴ * Hpk k r = Hpk k r * y⁻¹ := by
    rw [inv_uh hy, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hH_sq, Matrix.one_mul]
  unfold herm
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h3,
    Matrix.mul_assoc, h2, Matrix.mul_one]
end loca2
end PI.UnitaryGroupMassFormula.GsFr
end
end

set_option autoImplicit false
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
open Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.GsFr
open PI.UnitaryGroupMassFormula.DLm.Gram
variable {k r : ℕ}
namespace PI.UnitaryGroupMassFormula.GsFr
theorem _root_.solution {z z' : Fin (2 * r + k + 1) → ℂ} (hz : C2.StdZ k r z) (D0 : GfBaseD k r z z')
    {y : B.Mat k r} (hy : y ∈ B.GV k r) (hd : (Zhat k r z z' y).det ≠ 0) {t : ℝ}
    (hom' : omW' k r z z' y = (t : ℂ) • D0.nu') {u u' : Fin (2 * r + k + 1) → ℂ} (hu : u ∈ D0.U0)
    (hu' : u' ∈ D0.U0) :
    herm (Hpk k r) (Phi k r z z' y *ᵥ u) (Phi k r z z' y *ᵥ u') = herm (Hpk k r) u u' := by
  have hX : ∀ v ∈ D0.U0, (y *ᵥ (Lm k r z z' y *ᵥ v)) - Phi k r z z' y *ᵥ v ∈ Xsp k r := by
    intro v _
    rw [Phi_mulVec]
    exact sub_prW_X hz (fun a => lift_orth hd v a)
  have hinW : ∀ v, inWb k r (Phi k r z z' y *ᵥ v) := by
    intro v
    rw [Phi_mulVec]
    exact (prW_mem hz _).1
  have hL : ∀ v ∈ D0.U0, Lm k r z z' y *ᵥ v - v ∈ Xsp k r := fun v hv => lift_X D0 hy hom' hv
  have hUw : ∀ v ∈ D0.U0, inWb k r v := fun v hv => ((D0.isotropic_subspace_eq v).1 hv).1.1
  have e1 := herm_add_X (hinW u) (hinW u') (hX u hu) (hX u' hu')
  have e2 := herm_add_X (hUw u hu) (hUw u' hu') (hL u hu) (hL u' hu')
  rw [add_sub_cancel, add_sub_cancel] at e1 e2
  rw [← e1, herm_GV_lemma hy, e2]
end PI.UnitaryGroupMassFormula.GsFr

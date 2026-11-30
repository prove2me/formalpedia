-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFRadRedLocSec.uh_inv_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T03:48:14.649069+00:00
-- url     : https://prove2.me/submissions/7ca353c0-3875-435b-b676-fc27d1afbf0c

import Definitions.hex_90.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedS
import Definitions.hex_28.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedLocSec
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_5c.hex_99.Thm_Formalism_QuantumDeterminants_GBasic_Hpk_sq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFRadRedLocSec
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.NFRadRedLocSec
theorem _root_.solution {X : Q.Mx k r} (hX : X ∈ UH (Hpk k r)) : X⁻¹ ∈ UH (Hpk k r) := by
  have hX' : Xᴴ * Hpk k r * X = Hpk k r := hX
  have hdH : (Hpk k r).det ≠ 0 := by
    intro h0
    have e := congrArg Matrix.det (GBasic.Hpk_sq k r)
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at e
    exact zero_ne_one e
  have hdX : IsUnit X.det := by
    have e := congrArg Matrix.det hX'
    rw [Matrix.det_mul, Matrix.det_mul] at e
    refine isUnit_iff_ne_zero.2 fun h0 => hdH ?_
    rw [h0, mul_zero] at e
    exact e.symm
  show (X⁻¹)ᴴ * Hpk k r * X⁻¹ = Hpk k r
  calc (X⁻¹)ᴴ * Hpk k r * X⁻¹ = (X⁻¹)ᴴ * (Xᴴ * Hpk k r * X) * X⁻¹ := by rw [hX']
    _ = (X * X⁻¹)ᴴ * Hpk k r * (X * X⁻¹) := by
        rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = Hpk k r := by rw [Matrix.mul_nonsing_inv _ hdX]; simp
end Formalism.FourierDecayAlt.P.NFRadRedLocSec

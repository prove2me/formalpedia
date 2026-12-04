-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.CoordinateScalingProducts.map_Lsc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:34:13.385826+00:00
-- url     : https://prove2.me/submissions/aff5b386-b3f5-4d15-8819-82e7db07f98c

import Mathlib
import Definitions.hex_b6.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacExGoodOfN
import Definitions.hex_b2.hex_82.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ProdIccRange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.CoordinateScalingProducts
open Formalism.L2.SG.RealObj
namespace Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.CoordinateScalingProducts
theorem _root_.solution {r : ℕ} {sc : ℝ} (hsc : 0 < sc) :
    (volume : Measure (Fin r → ℂ)).map (Lsc r sc hsc) = ENNReal.ofReal (nrm r sc)⁻¹ • volume := by
  have hnrm : 0 < nrm r sc :=
    Complex.normSq_pos.2 (Finset.prod_ne_zero_iff.2 fun a _ => lam_ne hsc a)
  let f : (Fin r → ℂ) →ₗ[ℝ] (Fin r → ℂ) :=
    LinearMap.pi fun a => (Algebra.lmul ℝ ℂ (lam r sc a)).comp (LinearMap.proj a)
  have hf : ⇑(Lsc r sc hsc) = ⇑f := by
    funext v
    rfl
  have hdet : LinearMap.det f = nrm r sc := by
    rw [LinearMap.det_pi]
    simp_rw [← Algebra.norm_apply, Algebra.norm_complex_apply]
    rw [nrm, map_prod]
  rw [hf, Measure.map_linearMap_addHaar_eq_smul_addHaar volume (by rw [hdet]; exact hnrm.ne'), hdet,
    abs_of_pos (inv_pos.2 hnrm)]
end Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.CoordinateScalingProducts

-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.SetCorrespondence.ring_key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:16:29.105714+00:00
-- url     : https://prove2.me/submissions/b307f07d-3f39-41ed-bbcc-28118ce54b1c

import Mathlib
import Definitions.hex_b6.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacExGoodOfN
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_ba.hex_d3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_MulVecMapMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL
open Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.SetCorrespondence
variable {k r : ℕ}
namespace Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.SetCorrespondence
theorem _root_.solution {R : Type*} [Ring R] (D H g gs S : R) (hDD : D * D = D) (hDH : D * H = H * D)
    (hHg : gs * H * g = H) (hH1 : H * (1 - D) = S * H + H * S) (hSg : S * g * D = 0)
    (hgS : D * gs * S = 0) : (D * gs * D + (1 - D)) * H * (D * g * D + (1 - D)) = H := by
  have a1 : D * H * (1 - D) = 0 := by rw [hDH, mul_assoc, mul_sub, mul_one, hDD, sub_self, mul_zero]
  have a2 : (1 - D) * H * D = 0 := by
    rw [mul_assoc, ← hDH, ← mul_assoc, sub_mul, one_mul, hDD, sub_self, zero_mul]
  have a3 : D * H * D = H * D := by rw [hDH, mul_assoc, hDD]
  have a4 : (1 - D) * H * (1 - D) = H * (1 - D) := by
    have : (1 - D) * H * (1 - D) = H * (1 - D) - D * H * (1 - D) := by noncomm_ring
    rw [this, a1, sub_zero]
  have a5 : D * gs * H * D * g * D = H * D := by
    have e : D * gs * H * D * g * D = D * (gs * H * g) * D - D * gs * (H * (1 - D)) * g * D := by noncomm_ring
    rw [e, hHg, a3, hH1]
    have e2 : D * gs * (S * H + H * S) * g * D = (D * gs * S) * H * g * D + D * gs * H * (S * g * D) := by
      noncomm_ring
    rw [e2, hgS, hSg]; noncomm_ring
  calc (D * gs * D + (1 - D)) * H * (D * g * D + (1 - D))
      = D * gs * (D * H * D) * g * D + D * gs * (D * H * (1 - D)) + ((1 - D) * H * D) * g * D
          + (1 - D) * H * (1 - D) := by noncomm_ring
    _ = D * gs * H * D * g * D + H * (1 - D) := by rw [a3, a1, a2, a4]; noncomm_ring
    _ = H := by rw [a5]; noncomm_ring
end Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.SetCorrespondence

-- Prove2me | solution 1 for GlobalTheory.DetInv.smul_one_mulVec_divisor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:42:15.867453+00:00
-- url     : https://prove2.me/submissions/3c4511ed-5cf2-4da4-a4eb-5b47ac823786

import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_3d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaProjectionIntertwiningStatement
import Definitions.hex_3d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaProjectionEigenImage

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.DetInv
namespace GlobalTheory.DetInv
theorem _root_.solution {R : Type} [CommRing R] {n : ℕ} (c : R) (v : Fin n → R) :
    (c • (1 : Matrix (Fin n) (Fin n) R)) *ᵥ v = c • v := by
  ext i
  simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
end GlobalTheory.DetInv

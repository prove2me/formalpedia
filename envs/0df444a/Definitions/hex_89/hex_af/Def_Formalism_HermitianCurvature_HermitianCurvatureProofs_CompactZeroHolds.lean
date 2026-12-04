-- Prove2me | Definitions.hex_89.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactZeroHolds
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactZeroHolds
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T02:01:52.26454+00:00
-- url     : https://prove2.me/theorems/89afcada-1028-5c54-ac9e-db62d86fdf90
-- title:
--   Compact Zero Holds
-- statement:
--   Definitions and structural lemmas for Compact Zero Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CompactZeroHolds.lean

import Definitions.hex_38.hex_2c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChartEqsOfParts
import Definitions.hex_ce.hex_db.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermSumRight
import Definitions.hex_8f.hex_c1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerFixesTailCoords
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_09.hex_3f.Thm_P2M_Formalism_FourierDecayAlt_P_S3x8_map_smul__256ab68aac63

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexOrder
namespace Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.CmpZeroPf
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
def psiW (k r : ℕ) : (Fin (2 * r + k + 1) → ℂ) →ₗ[ℂ] (Fin (k + 1) → ℂ) where
  toFun v i := v ⟨r + i.val, by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
section lieW
variable {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (hT : 0 < Tz k r z)
  {Bs : Fin k → Fin (2 * r + k + 1) → ℂ} (hB : Q.IsFrameOf k r [z] Bs)
  {X : B.Mat k r} (hX : X ∈ JfS.lieOf (UWset k r z))
include hz hT hB hX
end lieW
end
end Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.CmpZeroPf
namespace Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
end Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity



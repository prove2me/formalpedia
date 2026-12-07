-- Prove2me | solution 2 for Formalism.ELL.VeluCoordinateMaps.mem
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:52.844081+00:00
-- url     : https://prove2.me/submissions/8f1d0f60-755c-40c4-8f1d-1531205dfb5f

import Definitions.hex_5c.hex_6a.Def_Formalism_EllipticTorsion_VeluIntegralModel
import Definitions.hex_5f.hex_22.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_WPoint
import Definitions.hex_c9.hex_4c.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_FormalGroupPointsParamDef
import Definitions.hex_f9.hex_04.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_VeluUSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
universe u
noncomputable section
open Formalism Formalism.ELL
open Formalism.ELL.VeluCoordinateMaps
open Formalism.G
variable {K : Type u} [NormedField K] [IsUltrametricDist K]
theorem solution {a : K} : a ∈ unitBall K ↔ ‖a‖ ≤ 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

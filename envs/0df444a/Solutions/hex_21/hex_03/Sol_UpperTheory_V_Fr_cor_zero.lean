-- Prove2me | solution 1 for UpperTheory.V.Fr.cor_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:59:37.372373+00:00
-- url     : https://prove2.me/submissions/67df9528-f29c-4492-82e7-af9855b33ecb

import Definitions.hex_f0.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_Integral
import Definitions.hex_fe.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_CornerUnits

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3
open UpperTheory UpperTheory.V UpperTheory.V.Fr
variable {l : ℕ} [Fact l.Prime] {k : Type} [Field k] {F : Frame l k} {K : Type} [CommRing K]
namespace UpperTheory.V.Fr
theorem _root_.solution : cor 0 = 0 := rfl
end UpperTheory.V.Fr

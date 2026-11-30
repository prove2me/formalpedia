-- Prove2me | Definitions.hex_de.hex_cf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_PreconnectedRankTwo
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_PreconnectedRankTwo
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T14:46:53.856194+00:00
-- url     : https://prove2.me/theorems/decfba07-ff56-48b4-ad79-8f5a9d60963e
-- title:
--   Preconnected Rank Two
-- statement:
--   Definitions and structural lemmas for Preconnected Rank Two, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/PreconnectedRankTwo.lean

import Definitions.hex_f0.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_Integral
import Definitions.hex_7e.hex_df.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_StrSMul
import Definitions.hex_f4.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_Imports
import Definitions.hex_62.hex_46.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_FramePointFiberNonempty
import Definitions.hex_9d.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_ExistsMemStrSNeZeroOfFrameOk
import Definitions.hex_86.hex_5e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_SmoothHomWeightSumNeg
import Definitions.hex_fd.hex_b0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_SmoothCharacterExtendsToOpenSubgroup
import Definitions.hex_56.hex_02.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_SmoothDualExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr
section
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsCoef l O]
  {F : Frame l (ResidueField O)} {C₀ : ℕ} (hF : F.Ok C₀) (S : Space O F 2)
include hF
end



-- Prove2me | Definitions.hex_0a.hex_64.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_RamifiedSumsSeventhBound
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_RamifiedSumsSeventhBound
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T18:49:01.408542+00:00
-- url     : https://prove2.me/theorems/0a64f7f6-7b38-52a3-92cd-b3f11b62ca20
-- title:
--   Ramified Sums Seventh Bound
-- statement:
--   Definitions and structural lemmas for Ramified Sums Seventh Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/RamifiedSumsSeventhBound.lean

import Definitions.hex_96.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RamifiedSumsSeventhEstimate
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_e0.hex_83.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_LeafInfinitePlaceBound
import Definitions.hex_4e.hex_17.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_Realised
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
section
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain Formalism.L2.Indef Formalism.L2.Indef.Tree GlobalTheory.BigTop GlobalTheory.BigTop.Fun
noncomputable section
namespace GlobalTheory.BigTop.Fun.RamSum
section Norms
variable {F : Type} [Field F] [NumberField F]
end Norms
end GlobalTheory.BigTop.Fun.RamSum
namespace GlobalTheory.BigTop.Fun
open RamSum
end GlobalTheory.BigTop.Fun
end
end



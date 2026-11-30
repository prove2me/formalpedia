-- Prove2me | Definitions.hex_d5.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaLieAlgebrasRelativePosition
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaLieAlgebrasRelativePosition
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T02:13:53.120394+00:00
-- url     : https://prove2.me/theorems/d5df01d2-cc89-5040-851e-0aeaa369b617
-- title:
--   Iwasawa Lie Algebras Relative Position
-- statement:
--   Definitions and structural lemmas for Iwasawa Lie Algebras Relative Position, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IwasawaLieAlgebrasRelativePosition.lean

import Mathlib
import Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHsBall
import Definitions.hex_95.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagRadicalLowersLeviKeepsStatement
import Definitions.hex_ae.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LieAlgebraOfIsCutOutByRealMatrixAlgebraStatement
import Definitions.hex_74.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TraceLoweringMulKeepingIsotropicFlagStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.IwConst
namespace GlobalTheory.IwConst.LiePos
variable {n : ℕ} {ε : Fin n → Bool}
end GlobalTheory.IwConst.LiePos



-- Prove2me | Definitions.hex_4a.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegrableOfIntegrableProdOfContinuous
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegrableOfIntegrableProdOfContinuous
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T19:39:31.852767+00:00
-- url     : https://prove2.me/theorems/4ad20116-7d06-528f-baed-0464a1a4ff8b
-- title:
--   Integrable Of Integrable Prod Of Continuous
-- statement:
--   Definitions and structural lemmas for Integrable Of Integrable Prod Of Continuous, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IntegrableOfIntegrableProdOfContinuous.lean

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.MainNotions.S
open scoped ENNReal InnerProductSpace
namespace GlobalTheory.ProdFactor
section Local
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
end Local
end GlobalTheory.ProdFactor



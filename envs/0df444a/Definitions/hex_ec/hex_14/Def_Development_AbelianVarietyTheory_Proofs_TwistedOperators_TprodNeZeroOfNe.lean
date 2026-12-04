-- Prove2me | Definitions.hex_ec.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TprodNeZeroOfNe
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_TprodNeZeroOfNe
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T15:23:55.451258+00:00
-- url     : https://prove2.me/theorems/ec14afed-59d2-5980-ac5a-d9216352f869
-- title:
--   Tprod Ne Zero Of Ne
-- statement:
--   Definitions and structural lemmas for Tprod Ne Zero Of Ne, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TprodNeZeroOfNe.lean

import Mathlib
import Definitions.hex_d8.hex_c9.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ContractionTensorModels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace TensorProduct
namespace GlobalTheory.Contr
open GlobalTheory.IndefiniteRowSideFullHecke.ContractionTensorModels
section Hilbert
variable {H₁ H₂ FF : Type}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
  [NormedAddCommGroup FF] [InnerProductSpace ℂ FF] [CompleteSpace FF]
end Hilbert
end GlobalTheory.Contr
end



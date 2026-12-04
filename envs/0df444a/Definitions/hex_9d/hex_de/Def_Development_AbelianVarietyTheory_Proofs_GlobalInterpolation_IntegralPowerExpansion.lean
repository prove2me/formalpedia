-- Prove2me | Definitions.hex_9d.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IntegralPowerExpansion
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IntegralPowerExpansion
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T10:18:19.075247+00:00
-- url     : https://prove2.me/theorems/9ddeeba6-5484-57d3-9e08-9a485f35576c
-- title:
--   Integral Power Expansion
-- statement:
--   Definitions and structural lemmas for Integral Power Expansion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IntegralPowerExpansion.lean

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_28.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SourceLatticeInvariance
import Definitions.hex_f0.hex_06.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_UnfoldingOperatorConditions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Col
namespace GlobalTheory.Proof.IntegralPowerExpansion
open GlobalTheory.IndefiniteRowSideFullHecke.SourceLatticeInvariance (DegOneUnram depthSub)
variable {E : Type} [Field E] [NumberField E]
end GlobalTheory.Proof.IntegralPowerExpansion



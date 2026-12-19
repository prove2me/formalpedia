-- Prove2me | Definitions.hex_90.hex_92.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ArchimedeanSchwartz_ArchimedeanDerivatives_ShiftOf
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ArchimedeanSchwartz_ArchimedeanDerivatives_ShiftOf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-19T00:38:17.81207+00:00
-- url     : https://prove2.me/theorems/909281c3-9fcc-5d30-b92e-c87bb2a4eae0
-- title:
--   Shift Of
-- statement:
--   Definitions and structural lemmas for Shift Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ArchimedeanSchwartz/ArchimedeanDerivatives/ShiftOf.lean

import Definitions.hex_99.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ArchimedeanSchwartz_ShiftOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Polynomial GlobalTheory.CuspRep
open scoped ContDiff
noncomputable section
namespace UpperTheory.V.Z.Inf
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
attribute [local instance] Classical.propDecidable
end UpperTheory.V.Z.Inf



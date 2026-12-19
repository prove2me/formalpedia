-- Prove2me | Definitions.hex_ad.hex_c5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_OrbitalCosetFiniteness_OrbFub
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_OrbitalCosetFiniteness_OrbFub
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-19T01:09:54.527369+00:00
-- url     : https://prove2.me/theorems/adc5a1da-9aed-55f1-aa52-0c936688ebbc
-- title:
--   Orb Fub
-- statement:
--   Definitions and structural lemmas for Orb Fub, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GlobalTraceComparison/OrbitalCosetFiniteness/OrbFub.lean

import Definitions.hex_99.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_OrbitalCosetFiniteness_CvGelfandAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MulAction
namespace UpperTheory.V.Z.Tf.GlobalTraceComparison.Th
section SlopeTestRemainingChoices
variable {T : Type} [Group T]
abbrev omk (T : Type) [Group T] {Z : Type} [MulAction T Z] (z : Z) : orbitRel.Quotient T Z :=
  Quotient.mk (orbitRel T Z) z
end SlopeTestRemainingChoices
end UpperTheory.V.Z.Tf.GlobalTraceComparison.Th



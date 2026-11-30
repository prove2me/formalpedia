-- Prove2me | Definitions.hex_c9.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_Average
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_Average
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T15:38:59.226964+00:00
-- url     : https://prove2.me/theorems/c921a80d-cdb1-5e48-9b48-8ee4a179767b
-- title:
--   Average
-- statement:
--   Definitions and structural lemmas for Average, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/DifferentialTranslates/Average.lean

import Definitions.hex_42.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_IntegralityGoodReduction
import Definitions.hex_ae.hex_35.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_AvgMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff
namespace UpperTheory.V.Lit.Dr
section
variable {Γ V S : Type} [Group Γ] [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ} {G : Geo Γ V S d} {u : S → V → ℝ}
end
end UpperTheory.V.Lit.Dr



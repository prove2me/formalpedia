-- Prove2me | Definitions.hex_6c.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_PullFieldFlow
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_PullFieldFlow
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-19T01:02:34.128393+00:00
-- url     : https://prove2.me/theorems/6cc85c84-04d9-5843-9eed-c6d0c72c4fa3
-- title:
--   Pull Field Flow
-- statement:
--   Definitions and structural lemmas for Pull Field Flow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/LieGeometryGrowth/PullFieldFlow.lean

import Definitions.hex_f1.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_PullStmt
import Definitions.hex_ac.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_PullFieldSm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.Af GlobalTheory.UnitaryBC UpperTheory.V.Lit.Dr
namespace UpperTheory.V.Lit.Geo
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
end UpperTheory.V.Lit.Geo
open UpperTheory.V.Lit.Geo



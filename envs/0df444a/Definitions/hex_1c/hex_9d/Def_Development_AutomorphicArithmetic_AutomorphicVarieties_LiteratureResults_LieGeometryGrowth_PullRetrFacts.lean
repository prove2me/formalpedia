-- Prove2me | Definitions.hex_1c.hex_9d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_PullRetrFacts
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_PullRetrFacts
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-19T00:59:59.980593+00:00
-- url     : https://prove2.me/theorems/1c9de981-28fe-5864-8f9e-2fd48b38ae8e
-- title:
--   Pull Retr Facts
-- statement:
--   Definitions and structural lemmas for Pull Retr Facts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/LieGeometryGrowth/PullRetrFacts.lean

import Definitions.hex_f1.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_PullStmt
import Definitions.hex_0e.hex_00.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_L2Cusps_SplitEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open GroundTheory.Automorphic GroundTheory.Automorphic.CuspidalSpectrum
open UpperTheory.V.Lit.Geo
namespace UpperTheory.V.Lit.Geo
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
end UpperTheory.V.Lit.Geo



-- Prove2me | Definitions.hex_75.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_CsDescFun
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_CsDescFun
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-19T01:07:08.698663+00:00
-- url     : https://prove2.me/theorems/758dc335-a850-518f-b24b-ec56b07347ad
-- title:
--   Cs Desc Fun
-- statement:
--   Definitions and structural lemmas for Cs Desc Fun, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/LieGeometryGrowth/CsDescFun.lean

import Definitions.hex_8a.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_CsStmt
import Definitions.hex_9e.hex_e0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_LocSec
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
open scoped ContDiff
namespace UpperTheory.V.Lit.Geo.Cs
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
end UpperTheory.V.Lit.Geo.Cs
open UpperTheory.V.Lit.Geo.Cs



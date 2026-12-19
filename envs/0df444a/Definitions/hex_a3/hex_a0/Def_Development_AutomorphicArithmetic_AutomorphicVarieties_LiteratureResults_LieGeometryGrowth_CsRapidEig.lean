-- Prove2me | Definitions.hex_a3.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_CsRapidEig
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_CsRapidEig
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-19T01:06:34.95906+00:00
-- url     : https://prove2.me/theorems/a3a09663-85eb-5f33-a10f-de9f045462f4
-- title:
--   Cs Rapid Eig
-- statement:
--   Definitions and structural lemmas for Cs Rapid Eig, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/LieGeometryGrowth/CsRapidEig.lean

import Definitions.hex_8a.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_CsStmt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.Lit.Geo.Cs
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.Af UpperTheory.V.Lit UpperTheory.V.Lit.Dr UpperTheory.V.Lit.Bor
open scoped TensorProduct
section
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
end



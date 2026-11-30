-- Prove2me | Definitions.hex_1b.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BetaEquivariantFrobenius
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BetaEquivariantFrobenius
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T23:02:25.152459+00:00
-- url     : https://prove2.me/theorems/1b8ddfa5-0d4d-5268-84d2-a0921c8f95f7
-- title:
--   Beta Equivariant Frobenius
-- statement:
--   Definitions and structural lemmas for Beta Equivariant Frobenius, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BetaEquivariantFrobenius.lean

import Mathlib
import Definitions.hex_f2.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsEtLevOver
import Definitions.hex_77.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RangeSubsetOfGeom
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.EtLev
namespace GlobalTheory.UPel.HT.EtLev
end GlobalTheory.UPel.HT.EtLev



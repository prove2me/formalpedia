-- Prove2me | Definitions.hex_53.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullClsDiag
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullClsDiag
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:22:31.384015+00:00
-- url     : https://prove2.me/theorems/53f84fc8-f1a0-5dcb-9c2f-a5d7ed625bc0
-- title:
--   Pull Cls Diag
-- statement:
--   Definitions and structural lemmas for Pull Cls Diag, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullClsDiag.lean

import Mathlib
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_aa.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalSiegelObjectOddLevelRigid
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT
open scoped CategoryTheory.Obj
namespace GlobalTheory.UPel.HT.Rigid
open GlobalTheory.CechPic GlobalTheory.AmpleRigid GlobalTheory.SiegRigid
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {R : Type} [CommRing R]
end GlobalTheory.UPel.HT.Rigid



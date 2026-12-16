-- Prove2me | Definitions.hex_1a.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjectivePeriodMapAbelianVarietyLattice
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjectivePeriodMapAbelianVarietyLattice
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T06:42:13.031253+00:00
-- url     : https://prove2.me/theorems/1ad4f24e-586f-52e1-866e-7c527759eb85
-- title:
--   Surjective Period Map Abelian Variety Lattice
-- statement:
--   Definitions and structural lemmas for Surjective Period Map Abelian Variety Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SurjectivePeriodMapAbelianVarietyLattice.lean

import Mathlib
import Definitions.hex_de.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioCover
import Definitions.hex_8a.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHermitianPullback
import Definitions.hex_31.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCechClassOfQuasiPeriodicHolomorphicCoverStatement
import Definitions.hex_d2.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearSubPiHermitianOfLatticeAddHomStatement
import Definitions.hex_6e.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppellHumbertFrameLogDerivativeQuasiPeriodicStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechDR GlobalTheory.CechPer
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.PerSurj
end GlobalTheory.PerSurj



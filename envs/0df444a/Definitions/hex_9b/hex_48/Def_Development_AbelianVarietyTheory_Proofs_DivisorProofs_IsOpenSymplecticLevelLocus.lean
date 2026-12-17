-- Prove2me | Definitions.hex_9b.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenSymplecticLevelLocus
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenSymplecticLevelLocus
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T18:17:50.083178+00:00
-- url     : https://prove2.me/theorems/9b480f0b-6726-5dec-923b-5d16fbdd6ac6
-- title:
--   Is Open Symplectic Level Locus
-- statement:
--   Definitions and structural lemmas for Is Open Symplectic Level Locus, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsOpenSymplecticLevelLocus.lean

import Mathlib
import Definitions.hex_d0.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsQProjOverCompImmersion
import Definitions.hex_c5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSemiAbelianImage
import Definitions.hex_91.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormallyUnramifiedAdjointRingActionScheme
import Definitions.hex_ed.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsNoetherianRingCompletedStalkSiegelFibrePower
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_d8.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelAmpleSpreadSubring
import Definitions.hex_77.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RangeSubsetOfGeom
import Definitions.hex_75.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SympAtPullbackIff
import Definitions.hex_89.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelSectionsExactKernelLocusOpenStatement
import Definitions.hex_bf.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenLocusTorsionPointsAreLevelSectionsStatement
import Definitions.hex_13.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricBundleLevelOdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.SiegelTor GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
namespace GlobalTheory.SympLevLocus
end GlobalTheory.SympLevLocus



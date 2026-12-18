-- Prove2me | Definitions.hex_9b.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenLocusKernelKilledSymmetricBundle
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenLocusKernelKilledSymmetricBundle
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T01:46:45.280368+00:00
-- url     : https://prove2.me/theorems/9bb67277-ee62-5197-8625-4648d1068fa6
-- title:
--   Exists Open Locus Kernel Killed Symmetric Bundle
-- statement:
--   Definitions and structural lemmas for Exists Open Locus Kernel Killed Symmetric Bundle, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOpenLocusKernelKilledSymmetricBundle.lean

import Mathlib
import Definitions.hex_d0.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsQProjOverCompImmersion
import Definitions.hex_c5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSemiAbelianImage
import Definitions.hex_91.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormallyUnramifiedAdjointRingActionScheme
import Definitions.hex_ed.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsNoetherianRingCompletedStalkSiegelFibrePower
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_d8.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelAmpleSpreadSubring
import Definitions.hex_43.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerKilledOn
import Definitions.hex_84.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelKilledOverOpenOfLocalStatement
import Definitions.hex_e9.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenKernelKilledNearPointStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.SiegelTor GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
namespace GlobalTheory.KerKilledLocus
end GlobalTheory.KerKilledLocus



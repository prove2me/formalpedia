-- Prove2me | Definitions.hex_1d.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalSiegelObjectExistsCharZeroLift
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalSiegelObjectExistsCharZeroLift
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T03:28:47.832733+00:00
-- url     : https://prove2.me/theorems/1d2eedbd-9611-5834-8883-c6c1983c082b
-- title:
--   Principal Siegel Object Exists Char Zero Lift
-- statement:
--   Definitions and structural lemmas for Principal Siegel Object Exists Char Zero Lift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrincipalSiegelObjectExistsCharZeroLift.lean

import Mathlib
import Definitions.hex_3f.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SRelOneOneIff
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_53.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompleteLocalDomainLiftCyclotomicAwayStatement
import Definitions.hex_70.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftPrincipalSymmetricBundleCompleteStatement
import Definitions.hex_18.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueSymplecticLevelLiftClosedPointStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZM GlobalTheory.SiegLev GlobalTheory.SiegelTor
open scoped CategoryTheory.Obj
noncomputable section
namespace GlobalTheory.SiegLift0
end GlobalTheory.SiegLift0



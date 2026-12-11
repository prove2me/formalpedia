-- Prove2me | Definitions.hex_ad.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeometricSymplecticLevelLiftSiegelStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeometricSymplecticLevelLiftSiegelStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-11T05:21:58.825158+00:00
-- url     : https://prove2.me/theorems/ad485a73-cdc5-5bf5-9489-f78cebfb5478
-- title:
--   Exists Geometric Symplectic Level Lift Siegel Statement
-- statement:
--   Definitions and structural lemmas for Exists Geometric Symplectic Level Lift Siegel Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGeometricSymplecticLevelLiftSiegelStatement.lean

import Mathlib
import Definitions.hex_1c.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeometricSymplecticLevelLiftSiegel
import Mathlib
import Definitions.hex_3f.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SRelOneOneIff
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_b1.hex_69.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsClopenLocusTorsionSectionsHeckeKernel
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



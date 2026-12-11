-- Prove2me | Definitions.hex_5e.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSiegelObjectDeeperLevelOfSectionsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSiegelObjectDeeperLevelOfSectionsStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-11T05:36:35.6962+00:00
-- url     : https://prove2.me/theorems/5e6fa200-973c-5457-ae0a-ad6db2e9503b
-- title:
--   Exists Siegel Object Deeper Level Of Sections Statement
-- statement:
--   Definitions and structural lemmas for Exists Siegel Object Deeper Level Of Sections Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSiegelObjectDeeperLevelOfSectionsStatement.lean

import Mathlib
import Definitions.hex_b6.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSiegelObjectDeeperLevelOfSections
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



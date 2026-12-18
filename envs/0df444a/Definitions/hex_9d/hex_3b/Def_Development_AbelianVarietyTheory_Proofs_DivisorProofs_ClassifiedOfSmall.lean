-- Prove2me | Definitions.hex_9d.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassifiedOfSmall
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassifiedOfSmall
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T04:24:50.001876+00:00
-- url     : https://prove2.me/theorems/9d3bc884-16c6-576f-8cbd-db7ba2c6e839
-- title:
--   Classified Of Small
-- statement:
--   Definitions and structural lemmas for Classified Of Small, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClassifiedOfSmall.lean

import Mathlib
import Definitions.hex_3f.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SRelOneOneIff
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_24.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrincipalSiegelObjectGlueArtinFibreProductStatement
import Definitions.hex_ce.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalSiegelObjectDeterminedOverArtinianPinchStatement
import Definitions.hex_37.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelObjectDualNumberClassifiedStatement
import Definitions.hex_2b.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecFibreProductLocalArtinianGlueExistsUniqueStatement
import Definitions.hex_fb.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPrePullbackPrincipalRingChange
import Definitions.hex_f5.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPullbackIdCompCancel
import Definitions.hex_4f.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_BijectiveRestrictPointsOfEtaleOfHenselian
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
namespace GlobalTheory.SmallClassify
open GlobalTheory.SiegelPullComp GlobalTheory.SiegelRingChange
end GlobalTheory.SmallClassify



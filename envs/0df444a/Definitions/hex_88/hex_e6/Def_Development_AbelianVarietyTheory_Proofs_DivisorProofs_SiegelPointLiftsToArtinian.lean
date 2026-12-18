-- Prove2me | Definitions.hex_88.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelPointLiftsToArtinian
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelPointLiftsToArtinian
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T04:34:30.259693+00:00
-- url     : https://prove2.me/theorems/88e6e610-ced3-55ea-9bea-03ec194890b7
-- title:
--   Siegel Point Lifts To Artinian
-- statement:
--   Definitions and structural lemmas for Siegel Point Lifts To Artinian, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelPointLiftsToArtinian.lean

import Mathlib
import Definitions.hex_3f.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SRelOneOneIff
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_6e.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelFamilyClassifiesPrincipalAnyFieldStatement
import Definitions.hex_c6.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassifiedOfSmallStatement
import Definitions.hex_c1.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelObjectPullbackExistsAndPrincipal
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
namespace GlobalTheory.SiegelArtin
end GlobalTheory.SiegelArtin



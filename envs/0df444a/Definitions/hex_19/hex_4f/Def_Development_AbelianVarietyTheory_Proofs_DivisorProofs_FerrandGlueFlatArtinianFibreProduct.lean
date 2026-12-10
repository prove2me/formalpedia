-- Prove2me | Definitions.hex_19.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FerrandGlueFlatArtinianFibreProduct
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FerrandGlueFlatArtinianFibreProduct
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T17:23:11.278215+00:00
-- url     : https://prove2.me/theorems/194fc3c9-ab02-50b3-9014-bcc015ae99a6
-- title:
--   Ferrand Glue Flat Artinian Fibre Product
-- statement:
--   Definitions and structural lemmas for Ferrand Glue Flat Artinian Fibre Product, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FerrandGlueFlatArtinianFibreProduct.lean

import Mathlib
import Definitions.hex_3f.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SRelOneOneIff
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_06.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNilpotentKerAppStatement
import Definitions.hex_9e.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPushoutOfNilpotentThickeningsStatement
import Definitions.hex_ab.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFerrandPushoutOverFibreProductStatement
import Definitions.hex_4b.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlueFlatOverPullbackOfSubsingletonStatement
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
set_option autoImplicit false
namespace GlobalTheory.FerrandGlue
end GlobalTheory.FerrandGlue



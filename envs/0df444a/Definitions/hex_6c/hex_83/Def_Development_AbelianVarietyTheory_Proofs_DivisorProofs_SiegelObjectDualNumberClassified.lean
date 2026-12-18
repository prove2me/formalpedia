-- Prove2me | Definitions.hex_6c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelObjectDualNumberClassified
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelObjectDualNumberClassified
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T04:13:51.189474+00:00
-- url     : https://prove2.me/theorems/6c837455-409a-5a52-8de9-1ff0e7d615e0
-- title:
--   Siegel Object Dual Number Classified
-- statement:
--   Definitions and structural lemmas for Siegel Object Dual Number Classified, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelObjectDualNumberClassified.lean

import Mathlib
import Definitions.hex_3f.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SRelOneOneIff
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_2d.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelFamilyClassifiedOfFaithfullyFlatStatement
import Definitions.hex_dc.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelPointLiftsToDualNumbersStatement
import Definitions.hex_4b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualNumberFieldHomFlatSurjective
import Definitions.hex_fb.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPrePullbackPrincipalRingChange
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
namespace GlobalTheory.SiegelTangent
end GlobalTheory.SiegelTangent



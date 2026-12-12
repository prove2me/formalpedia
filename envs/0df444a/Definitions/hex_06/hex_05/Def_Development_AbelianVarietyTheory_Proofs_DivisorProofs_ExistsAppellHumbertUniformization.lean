-- Prove2me | Definitions.hex_06.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAppellHumbertUniformization
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAppellHumbertUniformization
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:07:44.006241+00:00
-- url     : https://prove2.me/theorems/0605c164-ef30-5912-9f5d-08a53bfa3c5d
-- title:
--   Exists Appell Humbert Uniformization
-- statement:
--   Definitions and structural lemmas for Exists Appell Humbert Uniformization, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAppellHumbertUniformization.lean

import Definitions.hex_87.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_StepsNonvacuous
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_69.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHermitianThetaFactorStatement
import Definitions.hex_a2.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppellHumbertFactorOfHermitianStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.RealMult.Obj
end GlobalTheory.RealMult.Obj



-- Prove2me | Definitions.hex_39.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomogeneousCorrectionNextThickening
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomogeneousCorrectionNextThickening
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T01:57:30.088489+00:00
-- url     : https://prove2.me/theorems/3983b3a6-1034-55b3-9f72-a687777f6de8
-- title:
--   Exists Homogeneous Correction Next Thickening
-- statement:
--   Definitions and structural lemmas for Exists Homogeneous Correction Next Thickening, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHomogeneousCorrectionNextThickening.lean

import Mathlib
import Definitions.hex_a7.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BaseIdealIdeal
import Definitions.hex_1e.hex_38.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ProjectiveNotIsUnit
import Definitions.hex_a6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveAlgebraisationFormalCompleteLoca
import Definitions.hex_8f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomogeneousCorrectionNextLevelStatement
import Definitions.hex_25.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsXPowMulSubMemVanishingIdealReductionStatement
import Definitions.hex_fb.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TowerSquaresStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.FormalAlg GlobalTheory.Degen.FormalEmb
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FormalAlg
end GlobalTheory.FormalAlg



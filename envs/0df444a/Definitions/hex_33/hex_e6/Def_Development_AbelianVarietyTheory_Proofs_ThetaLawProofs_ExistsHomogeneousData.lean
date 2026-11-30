-- Prove2me | Definitions.hex_33.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsHomogeneousData
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsHomogeneousData
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T12:39:14.483054+00:00
-- url     : https://prove2.me/theorems/33e6ebf4-39b5-5640-a81c-8c00fe4fba35
-- title:
--   Exists Homogeneous Data
-- statement:
--   Definitions and structural lemmas for Exists Homogeneous Data, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ExistsHomogeneousData.lean

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_d5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsLieBasisIffIsUnitDet
import Definitions.hex_c4.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusConstMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GlobalTheory.KeyHomogInhab
end GlobalTheory.KeyHomogInhab



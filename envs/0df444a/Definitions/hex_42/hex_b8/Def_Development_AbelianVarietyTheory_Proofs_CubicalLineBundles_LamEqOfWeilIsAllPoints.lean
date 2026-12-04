-- Prove2me | Definitions.hex_42.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LamEqOfWeilIsAllPoints
-- name    : Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LamEqOfWeilIsAllPoints
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T11:10:15.849304+00:00
-- url     : https://prove2.me/theorems/42b8591b-072f-5976-8b43-265bd2c374c7
-- title:
--   Lam Eq Of Weil Is All Points
-- statement:
--   Definitions and structural lemmas for Lam Eq Of Weil Is All Points, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/LamEqOfWeilIsAllPoints.lean

import Mathlib
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_LamLetters
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_c0.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CubeLBPairingIsoIffWeilPairingCompatibleOverRingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.LamCM
open scoped CategoryTheory.Obj ComplexOrder
open GlobalTheory GlobalTheory.CM GlobalTheory.LamF
namespace GlobalTheory.LamF
end GlobalTheory.LamF



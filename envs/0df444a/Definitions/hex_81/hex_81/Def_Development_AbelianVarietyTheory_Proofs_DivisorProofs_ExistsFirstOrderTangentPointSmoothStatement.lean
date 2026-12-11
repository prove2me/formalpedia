-- Prove2me | Definitions.hex_81.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFirstOrderTangentPointSmoothStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFirstOrderTangentPointSmoothStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T21:58:22.048437+00:00
-- url     : https://prove2.me/theorems/81817317-5107-51e0-9273-c2aae8f3821f
-- title:
--   Exists First Order Tangent Point Smooth Statement
-- statement:
--   Definitions and structural lemmas for Exists First Order Tangent Point Smooth Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFirstOrderTangentPointSmoothStatement.lean

import Mathlib
import Definitions.hex_ca.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFirstOrderTangentPointSmooth
import Definitions.hex_3f.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SRelOneOneIff
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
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



-- Prove2me | Definitions.hex_e5.hex_14.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_FiniteFlatCoverModelIntegral
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_FiniteFlatCoverModelIntegral
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-15T22:34:22.430481+00:00
-- url     : https://prove2.me/theorems/e514bf5d-5a9e-594e-b894-4a3a08c6a8bd
-- title:
--   Finite Flat Cover Model Integral
-- statement:
--   Definitions and structural lemmas for Finite Flat Cover Model Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/FiniteFlatCoverModelIntegral.lean

import Mathlib
import Definitions.hex_50.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Torsor
import Definitions.hex_90.hex_80.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsTjCorrDiagModel
import Definitions.hex_26.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtPlace
import Definitions.hex_55.hex_fe.Def_Development_AutomorphicArithmetic_Foundations_SubgroupJ_SubJ
import Definitions.hex_c3.hex_0d.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_IsGenLev
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.ES GlobalTheory.UPel.HT.EtLev GlobalTheory.crystallineComparison UpperTheory.SubgroupJ UpperTheory.D3



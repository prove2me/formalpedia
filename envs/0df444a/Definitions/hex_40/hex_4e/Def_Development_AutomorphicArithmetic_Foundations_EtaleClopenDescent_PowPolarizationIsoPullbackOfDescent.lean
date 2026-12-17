-- Prove2me | Definitions.hex_40.hex_4e.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_PowPolarizationIsoPullbackOfDescent
-- name    : Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_PowPolarizationIsoPullbackOfDescent
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T02:58:21.163383+00:00
-- url     : https://prove2.me/theorems/404e0eaa-7d97-5107-8872-912783848fe7
-- title:
--   Pow Polarization Iso Pullback Of Descent
-- statement:
--   Definitions and structural lemmas for Pow Polarization Iso Pullback Of Descent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/PowPolarizationIsoPullbackOfDescent.lean

import Mathlib
import Definitions.hex_1e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuasiInv
import Definitions.hex_56.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompEqOneOfTransl
import Definitions.hex_08.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenMovePow
import Definitions.hex_03.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilCommutatorPairingTorsionGeometricPointStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.ES



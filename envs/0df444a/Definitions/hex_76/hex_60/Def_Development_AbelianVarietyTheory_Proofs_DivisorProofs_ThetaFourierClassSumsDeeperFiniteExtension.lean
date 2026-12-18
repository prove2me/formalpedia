-- Prove2me | Definitions.hex_76.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFourierClassSumsDeeperFiniteExtension
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFourierClassSumsDeeperFiniteExtension
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T03:47:40.939587+00:00
-- url     : https://prove2.me/theorems/76608558-3b94-5a45-b374-97aec9f28d2a
-- title:
--   Theta Fourier Class Sums Deeper Finite Extension
-- statement:
--   Definitions and structural lemmas for Theta Fourier Class Sums Deeper Finite Extension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaFourierClassSumsDeeperFiniteExtension.lean

import Mathlib
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ThetaSetupStructureMapComp
import Definitions.hex_a0.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendIntegralPadicEvaluationGaloisStatement
import Definitions.hex_39.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralClosureGaloisFiniteAutGroupInvariantsStatement
import Definitions.hex_cf.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSetupStalkNoetherianNormalFractionRingStatement
import Definitions.hex_04.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFourierClassSumsMemIntegralClosureGaloisStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc
namespace GlobalTheory.Poinc
end GlobalTheory.Poinc



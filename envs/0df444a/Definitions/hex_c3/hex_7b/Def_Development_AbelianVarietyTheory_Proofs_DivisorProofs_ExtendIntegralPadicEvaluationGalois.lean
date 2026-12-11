-- Prove2me | Definitions.hex_c3.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendIntegralPadicEvaluationGalois
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendIntegralPadicEvaluationGalois
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-11T06:06:14.227486+00:00
-- url     : https://prove2.me/theorems/c37b1b31-5316-5a90-b4a4-f2be6ab714f5
-- title:
--   Extend Integral Padic Evaluation Galois
-- statement:
--   Definitions and structural lemmas for Extend Integral Padic Evaluation Galois, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtendIntegralPadicEvaluationGalois.lean

import Mathlib
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ThetaSetupStructureMapComp
import Definitions.hex_96.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormLeOneOfExtension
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
namespace GlobalTheory.ValExt
noncomputable def unitBall (p : ℕ) [Fact p.Prime] : ValuationSubring (PadicAlgCl p) :=
  (Valued.v : Valuation (PadicAlgCl p) NNReal).valuationSubring
end GlobalTheory.ValExt



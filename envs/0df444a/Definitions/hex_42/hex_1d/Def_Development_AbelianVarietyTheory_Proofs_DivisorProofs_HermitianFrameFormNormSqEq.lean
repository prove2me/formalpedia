-- Prove2me | Definitions.hex_42.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFrameFormNormSqEq
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFrameFormNormSqEq
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:45:40.868037+00:00
-- url     : https://prove2.me/theorems/421d290e-9cad-58cb-bfb5-33819f93c425
-- title:
--   Hermitian Frame Form Norm Sq Eq
-- statement:
--   Definitions and structural lemmas for Hermitian Frame Form Norm Sq Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianFrameFormNormSqEq.lean

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_10.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagOmegaFormSqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxForm GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.Cartier GlobalTheory.CovTest GlobalTheory.CovTest.SwapLine GlobalTheory.LineForm
open scoped Classical
open scoped ComplexOrder
open GlobalTheory.HermFrame Filter Topology ComplexConjugate
namespace GlobalTheory.HermFrame
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
end
end GlobalTheory.HermFrame
namespace GlobalTheory.LineForm
end GlobalTheory.LineForm



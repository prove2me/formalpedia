-- Prove2me | Definitions.hex_8d.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleHermitianLineIntegralFormula
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleHermitianLineIntegralFormula
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T14:18:27.921904+00:00
-- url     : https://prove2.me/theorems/8d4c0dbf-35ba-5b87-8560-01f0ed594731
-- title:
--   Flag Bundle Hermitian Line Integral Formula
-- statement:
--   Definitions and structural lemmas for Flag Bundle Hermitian Line Integral Formula, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagBundleHermitianLineIntegralFormula.lean

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_cf.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FsOne
import Definitions.hex_e8.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreCosinePushforwardUniformStatement
import Definitions.hex_12.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleLineBundleChernRelationStatement
import Definitions.hex_73.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleHermitianLinePullbackForm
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
open GlobalTheory.Points
open scoped Classical ComplexOrder
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FibCos
end GlobalTheory.FibCos



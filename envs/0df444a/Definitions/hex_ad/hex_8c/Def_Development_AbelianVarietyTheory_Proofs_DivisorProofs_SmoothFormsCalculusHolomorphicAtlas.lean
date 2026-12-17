-- Prove2me | Definitions.hex_ad.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothFormsCalculusHolomorphicAtlas
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothFormsCalculusHolomorphicAtlas
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T11:50:29.536614+00:00
-- url     : https://prove2.me/theorems/ad8c4504-69ea-59d6-bc29-fa37f029bbdd
-- title:
--   Smooth Forms Calculus Holomorphic Atlas
-- statement:
--   Definitions and structural lemmas for Smooth Forms Calculus Holomorphic Atlas, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothFormsCalculusHolomorphicAtlas.lean

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_aa.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFormOneAddMulSmulStatement
import Definitions.hex_c1.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelDbarAdditiveComplexLinearOneStatement
import Definitions.hex_1e.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelDbarLeibnizEvenFormMulStatement
import Definitions.hex_4d.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasIsFormDelDbarSmoothStatement
import Definitions.hex_07.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasIsFormPullbackHolomorphicStatement
import Definitions.hex_2e.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelDbarCommPullbackOfSmoothDelDbarStatement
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
set_option autoImplicit false
namespace GlobalTheory
end GlobalTheory



-- Prove2me | Definitions.hex_d4.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueCoeffsStableBasisStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueCoeffsStableBasisStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-09T00:19:28.66026+00:00
-- url     : https://prove2.me/theorems/d419a80c-33b1-5885-92f8-b48e1373c420
-- title:
--   Exists Unique Coeffs Stable Basis Statement
-- statement:
--   Definitions and structural lemmas for Exists Unique Coeffs Stable Basis Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsUniqueCoeffsStableBasisStatement.lean

import Mathlib
import Definitions.hex_6f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueCoeffsStableBasis
import Definitions.hex_d1.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralCharts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.LN GlobalTheory.TorRef GlobalTheory.IntegralCombination GlobalTheory.UU Formalism.L2.Pj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.IntFam



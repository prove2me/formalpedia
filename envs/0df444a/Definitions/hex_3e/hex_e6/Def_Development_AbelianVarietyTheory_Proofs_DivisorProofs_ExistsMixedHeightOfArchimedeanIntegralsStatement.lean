-- Prove2me | Definitions.hex_3e.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMixedHeightOfArchimedeanIntegralsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMixedHeightOfArchimedeanIntegralsStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T15:26:00.970247+00:00
-- url     : https://prove2.me/theorems/3ee69ed5-f414-5eea-8f2c-92111ae91453
-- title:
--   Exists Mixed Height Of Archimedean Integrals Statement
-- statement:
--   Definitions and structural lemmas for Exists Mixed Height Of Archimedean Integrals Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMixedHeightOfArchimedeanIntegralsStatement.lean

import Mathlib
import Definitions.hex_46.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMixedHeightOfArchimedeanIntegrals
import Definitions.hex_81.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAmbOfIsArithVar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt GlobalTheory.MixHt



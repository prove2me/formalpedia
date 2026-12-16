-- Prove2me | Definitions.hex_c7.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocallyFreeSubsheafDetIsoStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocallyFreeSubsheafDetIsoStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T06:12:04.938805+00:00
-- url     : https://prove2.me/theorems/c7e1ad27-ce3e-5b6d-946f-bd7059401da5
-- title:
--   Exists Locally Free Subsheaf Det Iso Statement
-- statement:
--   Definitions and structural lemmas for Exists Locally Free Subsheaf Det Iso Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocallyFreeSubsheafDetIsoStatement.lean

import Mathlib
import Definitions.hex_28.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocallyFreeSubsheafDetIso
import Definitions.hex_e8.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToBidualNaturalityDualSheafTranspose
import Definitions.hex_c5.hex_27.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenDecompositionVectorBundle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CechPic



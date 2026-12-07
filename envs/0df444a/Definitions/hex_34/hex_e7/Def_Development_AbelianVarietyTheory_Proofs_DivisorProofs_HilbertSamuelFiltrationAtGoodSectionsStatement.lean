-- Prove2me | Definitions.hex_34.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertSamuelFiltrationAtGoodSectionsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertSamuelFiltrationAtGoodSectionsStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-07T19:27:58.823618+00:00
-- url     : https://prove2.me/theorems/34e7c9ec-a96a-59d5-ad0a-7ccfda2fb6c9
-- title:
--   Hilbert Samuel Filtration At Good Sections Statement
-- statement:
--   Definitions and structural lemmas for Hilbert Samuel Filtration At Good Sections Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HilbertSamuelFiltrationAtGoodSectionsStatement.lean

import Mathlib
import Definitions.hex_66.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertSamuelFiltrationAtGoodSections
import Definitions.hex_c7.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InclEquiv
import Definitions.hex_6e.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IntegralBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.Vanishing GlobalTheory.Adelic GlobalTheory.HilbertSamuel GlobalTheory.ChowHt GlobalTheory.TangentOrigin
open GlobalTheory.IndefiniteRowSideFullHecke.RadicalPowers
open GlobalTheory.HSCore GlobalTheory.QCoh
open GlobalTheory
open GlobalTheory.HSShort GlobalTheory.HSChoice MvPolynomial



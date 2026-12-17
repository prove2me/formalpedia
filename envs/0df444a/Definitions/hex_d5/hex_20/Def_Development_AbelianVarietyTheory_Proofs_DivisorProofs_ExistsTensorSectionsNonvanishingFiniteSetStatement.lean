-- Prove2me | Definitions.hex_d5.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTensorSectionsNonvanishingFiniteSetStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTensorSectionsNonvanishingFiniteSetStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:59:34.446161+00:00
-- url     : https://prove2.me/theorems/d520f560-93a7-5b1d-abf1-63300f6079b7
-- title:
--   Exists Tensor Sections Nonvanishing Finite Set Statement
-- statement:
--   Definitions and structural lemmas for Exists Tensor Sections Nonvanishing Finite Set Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTensorSectionsNonvanishingFiniteSetStatement.lean

import Mathlib
import Definitions.hex_a6.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTensorSectionsNonvanishingFiniteSet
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



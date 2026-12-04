-- Prove2me | Definitions.hex_75.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralBaseChangeRationalFunctionFieldFiniteVStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralBaseChangeRationalFunctionFieldFiniteVStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T18:48:33.458613+00:00
-- url     : https://prove2.me/theorems/75ea91eb-4984-5fe9-8945-6931e77e244d
-- title:
--   Is Integral Base Change Rational Function Field Finite VStatement
-- statement:
--   Definitions and structural lemmas for Is Integral Base Change Rational Function Field Finite VStatement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegralBaseChangeRationalFunctionFieldFiniteVStatement.lean

import Mathlib
import Definitions.hex_bb.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralBaseChangeRationalFunctionFieldFiniteV
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic
open GlobalTheory.ThickeningDetermines (secIdeal)
open scoped TensorProduct



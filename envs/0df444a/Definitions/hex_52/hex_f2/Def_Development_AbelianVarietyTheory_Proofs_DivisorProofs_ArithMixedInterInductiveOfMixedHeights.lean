-- Prove2me | Definitions.hex_52.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithMixedInterInductiveOfMixedHeights
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithMixedInterInductiveOfMixedHeights
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T12:58:50.314876+00:00
-- url     : https://prove2.me/theorems/52f2f467-2e01-5676-a436-c4e66a4ea77d
-- title:
--   Arith Mixed Inter Inductive Of Mixed Heights
-- statement:
--   Definitions and structural lemmas for Arith Mixed Inter Inductive Of Mixed Heights, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithMixedInterInductiveOfMixedHeights.lean

import Mathlib
import Definitions.hex_81.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAmbOfIsArithVar
import Definitions.hex_f6.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CodimOneIntegralSubschemeDim
import Definitions.hex_b4.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisationMixedTermOfPowers
import Definitions.hex_d6.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearFunctionalOfSymmetricMultiadditiveStatement
import Definitions.hex_bf.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArithHeightEqMixedHeightDiagonalStatement
import Definitions.hex_f7.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedArchIntegralAdditiveAndDiagonalStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt GlobalTheory.MixHt
namespace GlobalTheory.MixHt
end GlobalTheory.MixHt



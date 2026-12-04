-- Prove2me | Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLogCanonicalEquationChangeFormPerturbedDivisorStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLogCanonicalEquationChangeFormPerturbedDivisorStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T19:20:13.127746+00:00
-- url     : https://prove2.me/theorems/fabe02e9-f7b3-578f-8100-4fd8a8f87a95
-- title:
--   Is Log Canonical Equation Change Form Perturbed Divisor Statement
-- statement:
--   Definitions and structural lemmas for Is Log Canonical Equation Change Form Perturbed Divisor Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLogCanonicalEquationChangeFormPerturbedDivisorStatement.lean

import Mathlib
import Definitions.hex_af.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLogCanonicalEquationChangeFormPerturbedDivisor
import Mathlib
import Definitions.hex_12.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentreAtOfIsAt
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_88.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalEquationEffectiveQCartierDivisor
import Definitions.hex_bf.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLogCanonicalLocalEquationAddSmulDivisor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.QCoh GlobalTheory.Discrepancy GlobalTheory.PairStep GlobalTheory.FieldPair



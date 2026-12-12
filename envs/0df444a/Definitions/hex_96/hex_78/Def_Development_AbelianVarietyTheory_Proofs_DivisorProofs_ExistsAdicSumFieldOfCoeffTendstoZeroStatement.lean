-- Prove2me | Definitions.hex_96.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdicSumFieldOfCoeffTendstoZeroStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdicSumFieldOfCoeffTendstoZeroStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:18:41.259811+00:00
-- url     : https://prove2.me/theorems/9678daa5-c649-5420-bf65-d3e8aa14d0dd
-- title:
--   Exists Adic Sum Field Of Coeff Tendsto Zero Statement
-- statement:
--   Definitions and structural lemmas for Exists Adic Sum Field Of Coeff Tendsto Zero Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdicSumFieldOfCoeffTendstoZeroStatement.lean

import Mathlib
import Definitions.hex_b9.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdicSumFieldOfCoeffTendstoZero
import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum



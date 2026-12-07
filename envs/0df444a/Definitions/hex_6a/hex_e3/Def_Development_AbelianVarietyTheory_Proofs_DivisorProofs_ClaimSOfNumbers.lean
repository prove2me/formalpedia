-- Prove2me | Definitions.hex_6a.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClaimSOfNumbers
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClaimSOfNumbers
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-07T18:52:23.112214+00:00
-- url     : https://prove2.me/theorems/6ae3f7cb-ce7f-520a-a7fd-afe418d3c1d0
-- title:
--   Claim SOf Numbers
-- statement:
--   Definitions and structural lemmas for Claim SOf Numbers, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClaimSOfNumbers.lean

import Mathlib
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.HermTools GlobalTheory.HilbertSamuel GlobalTheory.HSChoice GlobalTheory.HSShort
namespace GlobalTheory.HSShortEnd
end GlobalTheory.HSShortEnd



-- Prove2me | Definitions.hex_28.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffLeOfBounded
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffLeOfBounded
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-07T18:53:40.622351+00:00
-- url     : https://prove2.me/theorems/28c427fd-9b19-54cb-9fb7-37451a5a3af9
-- title:
--   Coeff Le Of Bounded
-- statement:
--   Definitions and structural lemmas for Coeff Le Of Bounded, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffLeOfBounded.lean

import Mathlib
import Definitions.hex_63.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JoinCastSucc
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_8b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogGaussAbsSupportFinite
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
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.HSCore GlobalTheory.HSChoice
open Polynomial (nthRootsFinset)
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
namespace GlobalTheory.HSFloor
end GlobalTheory.HSFloor



-- Prove2me | Definitions.hex_4e.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletionGaloisInvariantsAgreeModMaxIdealPow
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletionGaloisInvariantsAgreeModMaxIdealPow
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T06:22:40.171121+00:00
-- url     : https://prove2.me/theorems/4ea71313-d3b6-58b4-8b5f-d11555ae2440
-- title:
--   Completion Galois Invariants Agree Mod Max Ideal Pow
-- statement:
--   Definitions and structural lemmas for Completion Galois Invariants Agree Mod Max Ideal Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompletionGaloisInvariantsAgreeModMaxIdealPow.lean

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_62.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorPowCompAdicCompletionMapToQuotientPow
import Definitions.hex_61.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdicCompletionMapInvariantsStatement
import Definitions.hex_05.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdicCompletionRingInjectiveInvariantsOfModuleStatement
import Definitions.hex_5c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatTensorGaloisInjectiveInvariantsStatement
import Definitions.hex_a4.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdicCompletionEquivariantEquivOfLevelIsosStatement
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
noncomputable section
namespace GlobalTheory.InvAlg
end GlobalTheory.InvAlg



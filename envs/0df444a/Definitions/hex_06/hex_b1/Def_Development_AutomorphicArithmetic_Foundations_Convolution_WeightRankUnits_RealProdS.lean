-- Prove2me | Definitions.hex_06.hex_b1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_WeightRankUnits_RealProdS
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_WeightRankUnits_RealProdS
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T20:20:17.123335+00:00
-- url     : https://prove2.me/theorems/06b19287-b200-5f3f-969b-53bee7fe42d6
-- title:
--   Real Prod S
-- statement:
--   Definitions and structural lemmas for Real Prod S, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/WeightRankUnits/RealProdS.lean

import Definitions.hex_9a.hex_e6.Def_Development_AutomorphicArithmetic_Foundations_Convolution_WeightRankUnits_DeltaProdAlt
import Definitions.hex_7d.hex_48.Def_Development_AutomorphicArithmetic_Foundations_Convolution_WeightRankUnits_RealProd
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
def emptyW : DomWeight 0 := ⟨fun i => i.elim0, fun i => i.elim0⟩



-- Prove2me | Definitions.hex_23.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellCharacterDistinct
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellCharacterDistinct
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T02:43:42.310485+00:00
-- url     : https://prove2.me/theorems/238f6785-5ef9-55c0-bd46-b7c482b85cfb
-- title:
--   Cell Character Distinct
-- statement:
--   Definitions and structural lemmas for Cell Character Distinct, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellCharacterDistinct.lean

import Mathlib
import Definitions.hex_ca.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmoothDetPair
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_ee.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentralExponentBoundOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.IndLineGL
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.IndLineGL.CellCharNe
open GlobalTheory.SplitWeil
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end GlobalTheory.IndLineGL.CellCharNe
namespace GlobalTheory.IndLineGL.CellCharNe
open GlobalTheory.SplitWeil
end GlobalTheory.IndLineGL.CellCharNe



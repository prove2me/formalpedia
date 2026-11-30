-- Prove2me | Definitions.hex_36.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RadialElementDifferenceExists
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RadialElementDifferenceExists
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T09:49:00.114075+00:00
-- url     : https://prove2.me/theorems/36723d61-928d-5dde-aec7-1bbbb780174c
-- title:
--   Radial Element Difference Exists
-- statement:
--   Definitions and structural lemmas for Radial Element Difference Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RadialElementDifferenceExists.lean

import Mathlib
import Definitions.hex_76.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WEMulNUMulTD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
namespace GlobalTheory.PrinTwo.TransStable
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def ex (x : k) : ℤ := WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt k (valuation k x))
end GlobalTheory.PrinTwo.TransStable



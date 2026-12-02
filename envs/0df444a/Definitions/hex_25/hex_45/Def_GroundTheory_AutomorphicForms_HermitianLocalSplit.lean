-- Prove2me | Definitions.hex_25.hex_45.Def_GroundTheory_AutomorphicForms_HermitianLocalSplit
-- name    : GroundTheory_AutomorphicForms_HermitianLocalSplit
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-02T12:49:48.105209+00:00
-- url     : https://prove2.me/theorems/2545b313-c75f-57bf-a176-ae225147d43b
-- title:
--   Hermitian Local Split
-- statement:
--   Definitions and structural lemmas for Hermitian Local Split, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianLocalSplit.lean

import Mathlib
import Definitions.hex_49.hex_8c.Def_GroundTheory_AutomorphicForms_HermitianClassification
import Definitions.hex_4c.hex_9d.Def_GroundTheory_AutomorphicForms_HermitianNormLocal
import Definitions.hex_58.hex_df.Def_GroundTheory_LocalFields_ExistsUnitFiltrationUnitsLeAndRangePowLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GroundTheory.Automorphic
open GroundTheory.LocalField ValuativeRel
section Field
variable {F : Type*} [Field F]
def SqNorm (s u : F) : Prop := ∃ x y : F, x ^ 2 - s * y ^ 2 = u
variable (h2 : (2 : F) ≠ 0)
include h2
end Field
section Local
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
end Local
end GroundTheory.Automorphic



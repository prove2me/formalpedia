-- Prove2me | Definitions.hex_7d.hex_00.Def_GroundTheory_GlobalFields_Artin_InductionLocal
-- name    : GroundTheory_GlobalFields_Artin_InductionLocal
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T22:46:49.345568+00:00
-- url     : https://prove2.me/theorems/7d009adf-e883-5de1-a4ef-bfe4bc04782f
-- title:
--   Induction Local
-- statement:
--   Definitions and structural lemmas for Induction Local, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/InductionLocal.lean

import Mathlib
import Definitions.hex_24.hex_e3.Def_GroundTheory_GlobalFields_Artin_InductionFrobenius
import Definitions.hex_f7.hex_cf.Def_GroundTheory_GlobalFields_Artin_Series
import Definitions.hex_fb.hex_69.Def_GroundTheory_GlobalFields_Artin_InflationTower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open scoped Pointwise
open NumberField IsDedekindDomain IntermediateField GroundTheory.LocalField
namespace GroundTheory.Global.Artin
section Transfer
variable {G Γ : Type*} [Group G] [Group Γ]
end Transfer
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] (H : Subgroup Gal(L/K))
def fixedFieldFun (f : H → ℂ) : Gal(L/fixedField H) → ℂ :=
  f ∘ (fixedFieldMulEquiv H).symm
end GroundTheory.Global.Artin



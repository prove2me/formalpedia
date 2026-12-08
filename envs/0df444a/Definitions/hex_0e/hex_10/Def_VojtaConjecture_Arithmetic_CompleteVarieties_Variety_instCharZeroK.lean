-- Prove2me | Definitions.hex_0e.hex_10.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_instCharZeroK
-- name    : VojtaConjecture_Arithmetic_CompleteVarieties_Variety_instCharZeroK
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:45:41.15361+00:00
-- url     : https://prove2.me/theorems/0e10c6b4-77dd-5691-91e3-eda72c55c7ec
-- title:
--   Characteristic zero of the function field
-- statement:
--   An instance recording that the function field of a variety over $k$ has characteristic zero, since $k$ embeds into it.
-- source:
--   alpo.ge/statements_only, VojtaConjecture.lean:216

import Mathlib
import Definitions.hex_6c.hex_18.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_K

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace VojtaConjecture
section
noncomputable section
namespace Arithmetic.CompleteVarieties
open NumberField Module
namespace Variety
variable {k : Type} [Field k] [NumberField k] (V : Variety k)

instance : CharZero V.K := charZero_of_injective_algebraMap (algebraMap k V.K).injective



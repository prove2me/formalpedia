-- Prove2me | Definitions.hex_16.hex_7e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ActOmegaExpand
-- name    : ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ActOmegaExpand
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T14:43:16.652375+00:00
-- url     : https://prove2.me/theorems/167e48cf-d281-5109-8cdb-69eff89b9615
-- title:
--   Act Omega Expand
-- statement:
--   Definitions and structural lemmas for Act Omega Expand, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/ActOmegaExpand.lean

import Definitions.hex_bf.hex_17.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ExistsMinNorm
import Theorems.hex_95.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_I2_ChA_act_add_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace ReciprocityTheory.ChartRestriction.G.I2
open NumberField Complex
noncomputable section
variable {E : Type} [Field E] [NumberField E]
namespace ChA
def actHom {dim : (E →+* ℂ) → ℕ} (y : Vsp dim) : 𝓞 E →+ Vsp dim where
  toFun α := act α y
  map_zero' := by ext i; simp [act_apply]
  map_add' α β := act_add_left α β y
end ChA
end
end ReciprocityTheory.ChartRestriction.G.I2



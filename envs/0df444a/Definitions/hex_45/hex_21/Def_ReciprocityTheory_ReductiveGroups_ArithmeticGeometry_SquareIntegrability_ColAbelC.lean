-- Prove2me | Definitions.hex_45.hex_21.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColAbelC
-- name    : ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColAbelC
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-02T11:27:32.042+00:00
-- url     : https://prove2.me/theorems/45219dc6-3527-51d5-b609-9b094ecaa4a9
-- title:
--   Col Abel C
-- statement:
--   Definitions and structural lemmas for Col Abel C, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/ColAbelC.lean

import Definitions.hex_71.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TranslationZeroModeLift
import Definitions.hex_a7.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ActEMemSpanOmega
import Definitions.hex_d7.hex_55.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColAbelA
import Definitions.hex_6f.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColAbelB
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply


set_option autoImplicit false
namespace ReciprocityTheory.ChartRestriction.G.I2
section
open NumberField Complex
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {X : PT E}
end
end
section
open NumberField Complex
noncomputable section
variable {E : Type} [Field E] [NumberField E] {X : PT E}
def cabVP {dim : (E →+* ℂ) → ℕ} (σ : E →+* ℂ) : Submodule ℂ (Vsp dim) where
  carrier := {v | InPart σ v}
  add_mem' := fun {a b} ha hb j hj => by simp [ha j hj, hb j hj]
  zero_mem' := fun j _ => rfl
  smul_mem' := fun c v hv j hj => by simp [hv j hj]
end
end
section
open NumberField Complex
noncomputable section
variable {E : Type} [Field E] [NumberField E] {X : PT E}
end
end
end ReciprocityTheory.ChartRestriction.G.I2



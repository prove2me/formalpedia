-- Prove2me | Definitions.hex_40.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitObj
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitObj
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T18:47:18.842275+00:00
-- url     : https://prove2.me/theorems/40c7cdd4-e3c0-5068-a1cb-4ac403c42661
-- title:
--   Unit Obj
-- statement:
--   Definitions and structural lemmas for Unit Obj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitObj.lean

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.RealMult
variable {F : Type} [Field F] [NumberField F]
def unitObj (𝔠 : FracId F) (n : ℕ) : ObjClass 𝔠 := fun R _ _ ↦ IsUnit (n : R)
def levObj (𝔠 : FracId F) (N : ℕ) : ObjClass 𝔠 := fun R _ X ↦ IsUnit (N : R) ∧ Nonempty (X.Level N)
end GlobalTheory.RealMult



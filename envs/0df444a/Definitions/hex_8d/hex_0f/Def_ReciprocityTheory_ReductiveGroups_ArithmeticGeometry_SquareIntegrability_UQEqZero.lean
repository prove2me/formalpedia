-- Prove2me | Definitions.hex_8d.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_UQEqZero
-- name    : ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_UQEqZero
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-02T11:27:46.484691+00:00
-- url     : https://prove2.me/theorems/8d0f1102-b299-5a76-a554-2804a0dc3a55
-- title:
--   UQEq Zero
-- statement:
--   Definitions and structural lemmas for UQEq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/UQEqZero.lean

import Definitions.hex_71.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TranslationZeroModeLift
import Theorems.hex_fe.hex_e3.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_uc_Ip
import Theorems.hex_e7.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_uc_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace ReciprocityTheory.ChartRestriction.G.I2
open Complex NumberField
open scoped InnerProductSpace
noncomputable section
namespace Col
variable {E : Type} [Field E] [NumberField E]
def ucL (X : PT E) (I : Submodule ℤ (Vsp X.dim)) : X.L →ₗ[ℤ] Vsp X.dim :=
  (AddMonoidHom.mk' (fun γ : X.L => uc (IR I) (γ : Vsp X.dim))
    (fun a b => by simp only [Submodule.coe_add]; exact uc_add _ _)).toIntLinearMap
theorem NIp_le_ker (X : PT E) (I : Submodule ℤ (Vsp X.dim)) : NIp X I ≤ LinearMap.ker (ucL X I) := by
  intro x hx
  rw [LinearMap.mem_ker]
  exact uc_Ip hx
def uQ (X : PT E) (I : Submodule ℤ (Vsp X.dim)) : Qc X I →ₗ[ℤ] Vsp X.dim :=
  (NIp X I).liftQ (ucL X I) (NIp_le_ker X I)
variable {X : PT E} {I : Submodule ℤ (Vsp X.dim)}
variable {DF : ℕ} {P : Par X DF} (hI : IsSplit P I)
include hI
end Col
end
end ReciprocityTheory.ChartRestriction.G.I2



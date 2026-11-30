-- Prove2me | Definitions.hex_6e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsometryApplyEqOfFormSubNeZero
-- name    : Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsometryApplyEqOfFormSubNeZero
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T09:08:27.861794+00:00
-- url     : https://prove2.me/theorems/6e24d16c-39ab-434e-be22-ce58b3e9a87d
-- title:
--   Exists Isometry Apply Eq Of Form Sub Ne Zero
-- statement:
--   Definitions and structural lemmas for Exists Isometry Apply Eq Of Form Sub Ne Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsIsometryApplyEqOfFormSubNeZero.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Matrix
open scoped ENNReal
namespace GlobalTheory
section Abstract
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
end Abstract
noncomputable def matForm {r : ℕ} (M : Matrix (Fin r) (Fin r) ℂ) :
    (Fin r → ℂ) →ₗ[ℂ] (Fin r → ℂ) →ₗ⋆[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ) (fun x y => x ⬝ᵥ M *ᵥ star y)
    (fun _ _ _ => add_dotProduct _ _ _)
    (fun _ _ _ => by simp [smul_dotProduct])
    (fun _ _ _ => by rw [star_add, mulVec_add, dotProduct_add])
    (fun _ _ _ => by rw [star_smul, mulVec_smul, dotProduct_smul]; rfl)
end GlobalTheory



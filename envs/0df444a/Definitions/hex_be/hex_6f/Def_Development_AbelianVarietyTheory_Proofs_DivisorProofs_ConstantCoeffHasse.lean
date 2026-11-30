-- Prove2me | Definitions.hex_be.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffHasse
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffHasse
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T11:45:45.502332+00:00
-- url     : https://prove2.me/theorems/be6f0989-de43-4799-b594-fa796c8decc1
-- title:
--   Constant Coeff Hasse
-- statement:
--   Definitions and structural lemmas for Constant Coeff Hasse, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantCoeffHasse.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.PicDiv
variable {R : Type*} [CommRing R]
noncomputable def hasse (l : ℕ) : PowerSeries R →ₗ[R] PowerSeries R where
  toFun φ := PowerSeries.mk fun n => ((n + l).choose l : R) * PowerSeries.coeff (n + l) φ
  map_add' φ ψ := by ext n; simp [mul_add]
  map_smul' c φ := by ext n; simp [mul_left_comm]
end GlobalTheory.PicDiv



-- Prove2me | Definitions.hex_c9.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DetRealSandwich
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_DetRealSandwich
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T11:31:55.051512+00:00
-- url     : https://prove2.me/theorems/c9a1c4c3-651a-58dd-90db-bff22c8d27ef
-- title:
--   Det Real Sandwich
-- statement:
--   Definitions and structural lemmas for Det Real Sandwich, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DetRealSandwich.lean

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_fb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetDetNormPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.DeterminantRealSandwich
open Matrix
noncomputable def rowAct {j : ℕ} (C : Matrix (Fin j) (Fin j) ℂ) :
    (Fin j → Fin j → ℂ) →ₗ[ℂ] (Fin j → Fin j → ℂ) :=
  LinearMap.pi fun a => Matrix.toLin' C ∘ₗ LinearMap.proj a
def swapIdx (j : ℕ) : (Fin j → Fin j → ℂ) ≃ₗ[ℂ] (Fin j → Fin j → ℂ) where
  toFun h := fun a b => h b a
  invFun h := fun a b => h b a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
noncomputable def sandwich {j : ℕ} (A B : Matrix (Fin j) (Fin j) ℂ) :
    (Fin j → Fin j → ℂ) →ₗ[ℂ] (Fin j → Fin j → ℂ) :=
  rowAct Bᵀ ∘ₗ ((swapIdx j).toLinearMap ∘ₗ rowAct A ∘ₗ (swapIdx j).symm.toLinearMap)
end GlobalTheory.DeterminantRealSandwich



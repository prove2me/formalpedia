-- Prove2me | Definitions.hex_b8.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_IntUnit
-- name    : Development_AbelianVarietyTheory_Definitions_HeightFunctions_IntUnit
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T21:38:52.054799+00:00
-- url     : https://prove2.me/theorems/b83a4691-d0a0-4d3a-bdf0-2c552507d205
-- title:
--   Int Unit
-- statement:
--   Definitions and structural lemmas for Int Unit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/HeightFunctions/IntUnit.lean

import Mathlib
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real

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
namespace GlobalTheory.FinalJoin2
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj GlobalTheory.FinalJoin
open scoped TensorProduct
def IntUnit {D : D7} (x : (AfE D)ˣ) : Prop := (x : AfE D) ∈ intAE D ∧ ((x⁻¹ : (AfE D)ˣ) : AfE D) ∈ intAE D
structure XiRec (D : D7) (p : ℕ) (de : (AfE D)ˣ →* ℂˣ) : Prop where
  real : ∀ (x : (AfE D)ˣ) (a : Af D.host.F), (x : AfE D) = a ⊗ₜ 1 → de x = 1
  rat : ∀ (x : (AfE D)ˣ) (a : D.host.E), (x : AfE D) = 1 ⊗ₜ a → de x = 1
  tame : ∀ x, IntUnit x → CongOne p x → de x = 1
  ram : ∃ x, IntUnit x ∧ CongOne (D.host.g 0 * D.host.g 1) x ∧ de x ≠ 1
  fin : ∃ m : ℕ, 0 < m ∧ ∀ x, de x ^ m = 1
  val : ∀ x, ((de x : ℂˣ) : ℂ) ∈ FO D
end GlobalTheory.FinalJoin2



-- Prove2me | Definitions.hex_69.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryGroupPositiveCharacterTrivialAndUnimodula
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryGroupPositiveCharacterTrivialAndUnimodula
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T07:11:38.564362+00:00
-- url     : https://prove2.me/theorems/69a803cd-4260-41e8-9c80-aebbacf61c17
-- title:
--   Unitary Group Positive Character Trivial And Unimodula
-- statement:
--   Definitions and structural lemmas for Unitary Group Positive Character Trivial And Unimodula, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnitaryGroupPositiveCharacterTrivialAndUnimodula.lean

import Mathlib
import Definitions.hex_72.hex_38.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FourierMatch
import Definitions.hex_78.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjTransposeVecMulVecSelf
import Definitions.hex_81.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCompactIntMatrix
import Theorems.hex_fe.hex_f0.Thm_GlobalTheory_UnitWitt_refl_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix MeasureTheory Filter Topology
noncomputable section
namespace GlobalTheory.JR.UnitChar
section Alg
variable {r : ℕ} {E : Type} [NontriviallyNormedField E] [StarRing E]
def BddPow (g : unitaryGroup (Fin r) E) : Prop :=
  ∃ B : ℝ, ∀ n : ℕ, ∀ i j, ‖((g ^ n : unitaryGroup (Fin r) E) : Matrix (Fin r) (Fin r) E) i j‖ ≤ B
def refl (w : Fin r → E) (a : E) (ha : a ≠ 0) (hN : star w ⬝ᵥ w = a + star a) : unitaryGroup (Fin r) E :=
  ⟨1 - a⁻¹ • vecMulVec w (star w), GlobalTheory.UnitWitt.refl_mem w a ha hN⟩
def col (g : Matrix (Fin r) (Fin r) E) (i : Fin r) : Fin r → E := fun l => g l i
def StdFrom (m : ℕ) (g : unitaryGroup (Fin r) E) : Prop :=
  ∀ i : Fin r, m ≤ (i : ℕ) → col (g : Matrix (Fin r) (Fin r) E) i = Pi.single i 1
end Alg
section Gen
variable {r : ℕ} {E : Type} [NontriviallyNormedField E] [StarRing E]
end Gen
section Top
variable {E : Type} [NontriviallyNormedField E] [StarRing E]
variable {F : Type} [NontriviallyNormedField F] [NormedAlgebra F E]
end Top
end GlobalTheory.JR.UnitChar



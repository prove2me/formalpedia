-- Prove2me | Definitions.hex_de.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZeroMemSphSpace
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZeroMemSphSpace
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T15:09:33.874003+00:00
-- url     : https://prove2.me/theorems/de001be5-6d72-54b4-b7f8-0eec9c47f356
-- title:
--   Zero Mem Sph Space
-- statement:
--   Definitions and structural lemmas for Zero Mem Sph Space, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZeroMemSphSpace.lean

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory GlobalTheory.CuspRep
namespace GlobalTheory.HCAlphaGL
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
def kavg [MeasurableSpace (Kinf E a)] (ν : Measure (Kinf E a)) (F : GL (Fin a) (Cinf E) → ℂ)
    (y : GL (Fin a) (Cinf E)) : ℂ :=
  ∫ k, F (Unitary.toUnits k * y * (Unitary.toUnits k)⁻¹) ∂ν
variable [IsTotallyComplex E]
def liftInf (F : GL (Fin a) (Cinf E) → ℂ) : GA E a → ℂ := fun x => F (Matrix.GeneralLinearGroup.map (pInf E) x)
variable (E a) in

def sphSpace (W₁ W₂ : Submodule ℂ (Kinf E a → ℂ)) (X : Set (Module.End ℂ (Sm E a) → ℂ)) (N : ℕ) :
    Set (GL (Fin a) (Cinf E) → ℂ) :=
  {F | ∃ h : liftInf F ∈ Sm E a, (∀ y, (fun k : Kinf E a => F (Unitary.toUnits k * y)) ∈ W₁) ∧
    (∀ y, (fun k : Kinf E a => F (y * Unitary.toUnits k)) ∈ W₂) ∧ ∃ χ ∈ X, GlobalTheory.HCF.CentralNilGL χ N ⟨liftInf F, h⟩}
end GlobalTheory.HCAlphaGL
end



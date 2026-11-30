-- Prove2me | Definitions.hex_f5.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerEqCentralizer
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerEqCentralizer
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T12:30:28.365924+00:00
-- url     : https://prove2.me/theorems/f5e56928-38ad-475b-8710-98d027993e27
-- title:
--   Stabilizer Eq Centralizer
-- statement:
--   Definitions and structural lemmas for Stabilizer Eq Centralizer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabilizerEqCentralizer.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.OrbitUnfold
def ConjSelf (Γ : Type) : Type := Γ
namespace ConjSelf
variable {Γ : Type} [Group Γ]
def of (γ : Γ) : ConjSelf Γ := γ
def val (γ : ConjSelf Γ) : Γ := γ
@[simp] theorem val_of (γ : Γ) : val (of γ) = γ := rfl
@[simp] theorem of_val (γ : ConjSelf Γ) : of (val γ) = γ := rfl
instance : MulAction Γ (ConjSelf Γ) where
  smul η γ := of (η * val γ * η⁻¹)
  one_smul γ := by
    show of ((1 : Γ) * val γ * 1⁻¹) = γ
    simp
  mul_smul a b γ := by
    show of (a * b * val γ * (a * b)⁻¹) = of (a * val (of (b * val γ * b⁻¹)) * a⁻¹)
    simp only [val_of]
    congr 1
    group
end ConjSelf
open ConjSelf
variable {Γ Y : Type} [Group Γ] [MulAction Γ Y]
def pairTerm (F : Y → Γ → ℂ) (p : Y × ConjSelf Γ) : ℂ :=
  ((Nat.card (MulAction.stabilizer Γ p) : ℕ) : ℂ)⁻¹ * F p.1 (val p.2)
def pairSum (F : Y → Γ → ℂ) : ℂ :=
  ∑ᶠ o : MulAction.orbitRel.Quotient Γ (Y × ConjSelf Γ), pairTerm F (Quotient.out o)
end GlobalTheory.OrbitUnfold



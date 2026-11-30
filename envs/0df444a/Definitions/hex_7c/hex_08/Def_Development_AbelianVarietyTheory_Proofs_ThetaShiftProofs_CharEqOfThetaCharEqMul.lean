-- Prove2me | Definitions.hex_7c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CharEqOfThetaCharEqMul
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CharEqOfThetaCharEqMul
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T08:00:44.53292+00:00
-- url     : https://prove2.me/theorems/7c08596b-139e-4ecb-9321-0328b442c72e
-- title:
--   Char Eq Of Theta Char Eq Mul
-- statement:
--   Definitions and structural lemmas for Char Eq Of Theta Char Eq Mul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/CharEqOfThetaCharEqMul.lean

import Mathlib
import Definitions.hex_3c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorusProjPeriodZeroEqReal
import Definitions.hex_42.hex_db.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HasSumLocallyUniformlyOnTerm
import Definitions.hex_4f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FormalThetaSumShiftPeriodDiv
import Definitions.hex_b4.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SmulPeriodMapMkZeroFstEqNegForm
import Definitions.hex_3e.hex_34.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsEqMulCanonicalThetaOfSignMultiplier
import Definitions.hex_0e.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_TwoDvdMultiplierOfThetaZActEqUnitMul
import Theorems.hex_1f.hex_69.Thm_GlobalTheory_AnArc_tate_Pw
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply


set_option autoImplicit false
noncomputable section
namespace GlobalTheory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (hermForm eTwoPi thetaChar thetaCharOff omegaStd)
open ReciprocityTheory.PTheta Matrix
namespace ThetaCompare
variable {g : ℕ}
end ThetaCompare
namespace AnArc
open ThetaCompare
variable {O : Type} [CommRing O] [StarRing O] {A : AnArc O}
section Coordinates
variable {g : ℕ} {Φ : A.V ≃ₗ[ℂ] (Fin g → ℂ)} {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] A.La} {S : Finset (Fin g)}
  {τ : ℂ → Matrix (Fin g) (Fin g) ℂ}
end Coordinates
example (τ₀ : ℂ) : ∃ (h₀ : (tate τ₀).V ≃ₗ[ℂ] (Fin 1 → ℂ)) (bas : (Fin 1 ⊕ Fin 1 → ℤ) ≃ₗ[ℤ] (tate τ₀).La),
    (∀ u v, (tate τ₀).EF (bas u) (bas v) = -omegaStd u v) ∧
    (∀ u, (bas u).y = 0 ↔ ∀ k ∈ (Finset.univ : Finset (Fin 1)), u (.inr k) = 0) ∧
    ∀ w k, (1 : Matrix (Fin 1) (Fin 1) ℂ) *ᵥ h₀ ((tate τ₀).Pw w (bas (Pi.single (.inl k) 1))) = Pi.single k 1 ∧
      (1 : Matrix (Fin 1) (Fin 1) ℂ) *ᵥ h₀ ((tate τ₀).Pw w (bas (Pi.single (.inr k) 1))) =
        !![τ₀ + 2 * w] *ᵥ Pi.single k 1 := by
  let h₀ : ((ℤ →+ ℂ) × (Fin 0 → ℂ)) ≃ₗ[ℂ] (Fin 1 → ℂ) :=
    { toFun := fun v _ => v.1 1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun z => (zmultiplesHom ℂ (z 0), 0)
      left_inv := fun v => Prod.ext (AddMonoidHom.ext_int (by simp)) (Subsingleton.elim _ _)
      right_inv := fun z => funext fun i => by simp [Subsingleton.elim i 0] }
  let bas : (Fin 1 ⊕ Fin 1 → ℤ) ≃+ (ℤ × (ℤ →+ ℤ) × (⊥ : Submodule ℤ (Fin 0 → ℂ))) :=
    { toFun := fun u => (u (.inr 0), zmultiplesHom ℤ (u (.inl 0)), 0)
      map_add' := fun u u' => Prod.ext rfl (Prod.ext (AddMonoidHom.ext_int (by simp)) (Subsingleton.elim _ _))
      invFun := fun p => Sum.elim (fun _ => p.2.1 1) fun _ => p.1
      left_inv := fun u => funext fun s => by rcases s with i | i <;> simp [Subsingleton.elim i 0]
      right_inv := fun p => Prod.ext rfl (Prod.ext (AddMonoidHom.ext_int (by simp)) (Subsingleton.elim _ _)) }
  refine ⟨h₀, AddEquiv.toIntLinearEquiv (M₂ := (tate τ₀).La) bas, fun u v => ?_, fun u => ?_, fun w k => ?_⟩
  · change zmultiplesHom ℤ (v (.inl 0)) (u (.inr 0)) - zmultiplesHom ℤ (u (.inl 0)) (v (.inr 0)) + 0 = _
    simp [omegaStd, mul_comm]
  · change u (.inr 0) = 0 ↔ _
    simp
  · rw [one_mulVec, one_mulVec, Subsingleton.elim k 0]
    refine ⟨funext fun i => (tate_Pw τ₀ w _ _).trans ?_, funext fun i => (tate_Pw τ₀ w _ _).trans ?_⟩ <;>
      simp [Subsingleton.elim i 0]
end AnArc
end GlobalTheory



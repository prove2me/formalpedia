-- Prove2me | solution 1 for GlobalTheory.AdmClasses.exists_pow_smul_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:17:55.514287+00:00
-- url     : https://prove2.me/submissions/5b5f09a7-88b0-4de3-97e8-7b4410684069

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_4b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleClassesPropsOfFlatCoefficient

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdmClasses
open GlobalTheory.AdmLoc TensorProduct
open Formalism.MainNotions.N (twistRep coefRep)
open Formalism.GaloisCohomology (scalRep)
open ReciprocityTheory.Def (Z1 H1)
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace GlobalTheory.AdmClasses
theorem _root_.solution [CharZero O] {lam : O} (hl : Irreducible lam) (X : Type) [AddCommGroup X]
    [Module O X] [Finite X] : ∃ a : ℕ, 1 ≤ a ∧ ∀ x : X, lam ^ a • x = 0 := by
  have hN : ((Nat.card X : ℕ) : O) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  obtain ⟨k, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hN hl
  have hk : ∀ x : X, lam ^ k • x = 0 := fun x => by
    have e : lam ^ k = ((u⁻¹ : Oˣ) : O) * ((Nat.card X : ℕ) : O) := by
      rw [hu, ← mul_assoc, Units.inv_mul, one_mul]
    rw [e, mul_smul, Nat.cast_smul_eq_nsmul, card_nsmul_eq_zero', smul_zero]
  exact ⟨k + 1, Nat.le_add_left 1 k, fun x => by rw [pow_succ', mul_smul, hk, smul_zero]⟩
end GlobalTheory.AdmClasses

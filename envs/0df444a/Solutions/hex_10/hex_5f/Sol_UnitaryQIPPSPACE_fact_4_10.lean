-- Prove2me | solution 1 for UnitaryQIPPSPACE.fact_4_10
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T07:28:23.215485+00:00
-- url     : https://prove2.me/submissions/bbbf24d4-dd30-458d-a61e-6b4b2beb0b2e

import Mathlib
import Definitions.hex_ff.hex_1e.Def_UnitaryQIPPSPACE_boolPhaseGate
import Definitions.hex_3c.hex_be.Def_UnitaryQIPPSPACE_embed1

set_option autoImplicit false

open Matrix

namespace UQ410
open Finset UnitaryQIPPSPACE

lemma embedH {ℓ : ℕ} (x w : Bits (ℓ + 1)) :
    embed1 gateH (ℓ + 1) ℓ x w =
      if Fin.init x = Fin.init w then gateH (x (Fin.last ℓ)) (w (Fin.last ℓ)) else 0 := by
  unfold embed1
  rw [dif_pos (Nat.lt_succ_self ℓ)]
  have hl : (⟨ℓ, Nat.lt_succ_self ℓ⟩ : Fin (ℓ + 1)) = Fin.last ℓ := rfl
  rw [hl]
  congr 1
  apply propext
  constructor
  · intro h; funext i; exact h (Fin.castSucc i) (by simp [Fin.val_castSucc]; omega)
  · intro h j hj
    have : j = Fin.castSucc ⟨j.val, by omega⟩ := by ext; simp
    rw [this]; exact congrFun h _

lemma sum_snoc {M : Type} [AddCommMonoid M] {ℓ : ℕ} (F : Bits (ℓ + 1) → M) :
    ∑ w, F w = ∑ t : Bool, ∑ y : Bits ℓ, F (Fin.snoc y t) := by
  rw [← (Fin.snocEquiv (fun _ => Bool)).sum_comp, Fintype.sum_prod_type]
  rfl

theorem main (ℓ : ℕ) (f : Bits ℓ → Bool) :
    boolOracle f = embed1 gateH (ℓ + 1) ℓ *
      boolPhaseGate (fun u : Bits (ℓ + 1) => u (Fin.last ℓ) && f (Fin.init u)) *
      embed1 gateH (ℓ + 1) ℓ := by
  ext u' u
  unfold boolPhaseGate
  rw [mul_apply]
  simp only [mul_diagonal, embedH]
  rw [sum_snoc]
  simp only [Fin.init_snoc, Fin.snoc_last]
  have hs : ∀ t : Bool, (∑ y : Bits ℓ,
      (if Fin.init u' = y then gateH (u' (Fin.last ℓ)) t else 0) *
        (if (t && f y) = true then (-1 : ℂ) else 1) *
        (if y = Fin.init u then gateH t (u (Fin.last ℓ)) else 0)) =
      if Fin.init u' = Fin.init u then gateH (u' (Fin.last ℓ)) t *
        (if (t && f (Fin.init u')) = true then (-1 : ℂ) else 1) * gateH t (u (Fin.last ℓ))
      else 0 := by
    intro t
    rw [sum_eq_single (Fin.init u')]
    · by_cases h : Fin.init u' = Fin.init u
      · simp [h]
      · simp [h, Ne.symm h]
    · intro y _ hy; simp [Ne.symm hy]
    · simp
  simp only [hs]
  unfold boolOracle
  have h2 : ((Real.sqrt 2 : ℂ)) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; push_cast; ring
  have h0 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; positivity
  by_cases h : Fin.init u' = Fin.init u
  · simp only [h, true_and, if_true, Fintype.sum_bool, gateH]
    cases hl : u' (Fin.last ℓ) <;> cases hr : u (Fin.last ℓ) <;> cases f (Fin.init u) <;>
      simp <;> field_simp <;> linear_combination h2
  · simp [h]

end UQ410

open UQ410 in
theorem solution (ℓ : ℕ) (f : UnitaryQIPPSPACE.Bits ℓ → Bool) :
    UnitaryQIPPSPACE.boolOracle f = UnitaryQIPPSPACE.embed1 UnitaryQIPPSPACE.gateH (ℓ + 1) ℓ *
      UnitaryQIPPSPACE.boolPhaseGate
        (fun u : UnitaryQIPPSPACE.Bits (ℓ + 1) => u (Fin.last ℓ) && f (Fin.init u)) *
      UnitaryQIPPSPACE.embed1 UnitaryQIPPSPACE.gateH (ℓ + 1) ℓ :=
  main ℓ f

#print axioms solution

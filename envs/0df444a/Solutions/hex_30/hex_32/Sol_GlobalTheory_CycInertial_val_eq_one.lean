-- Prove2me | solution 1 for GlobalTheory.CycInertial.val_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:31:04.665267+00:00
-- url     : https://prove2.me/submissions/5045010a-43c2-4e7d-b5c5-a77b31696b4e

import Mathlib
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_03.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicPrimePowAutomorphismInertialAtPrime
import Theorems.hex_1d.hex_8a.Thm_GlobalTheory_CycInertial_val_le_one
import Theorems.hex_ef.hex_47.Thm_GlobalTheory_CycInertial_coe_gen
import Theorems.hex_e3.hex_2d.Thm_GlobalTheory_CycInertial_exists_int
import Theorems.hex_cd.hex_31.Thm_GlobalTheory_CycInertial_val_sub_one_lt
import Theorems.hex_82.hex_ae.Thm_GlobalTheory_CycInertial_sub_one_dvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CycInertial.coe_gen

set_option autoImplicit false
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField
open GlobalTheory GlobalTheory.CycInertial
variable {K : Type} [Field K] {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
namespace GlobalTheory.CycInertial
theorem _root_.solution [CharZero K] (w : Valuation K Γ) {l k : ℕ} [Fact l.Prime] (hw : w (l : K) < 1)
    {z : K} (hz : IsPrimitiveRoot z (l ^ (k + 1))) (u : Algebra.adjoin ℤ ({z} : Set K))
    (hu : ¬ gen z - 1 ∣ u) : w (u : K) = 1 := by
  have hl := (Fact.out : l.Prime)
  have hn : l ^ (k + 1) ≠ 0 := pow_ne_zero _ hl.ne_zero
  obtain ⟨m, s, rfl⟩ := exists_int z u
  have hm : ¬ (l : ℤ) ∣ m := by
    rintro ⟨c, rfl⟩
    apply hu
    obtain ⟨t, ht⟩ := sub_one_dvd hz
    exact ⟨t * c + s, by push_cast; rw [ht]; ring⟩
  have hint : ∀ a : ℤ, w (a : K) ≤ 1 := fun a => by
    simpa using val_le_one w hn hz.pow_eq_one (a : Algebra.adjoin ℤ ({z} : Set K))
  have hwm : w (m : K) = 1 := by
    refine le_antisymm (hint m) ?_
    by_contra h
    push_neg at h
    obtain ⟨a, b, hab⟩ :=
      (Irreducible.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hl).irreducible).mpr hm
    have e : ((a * l + b * m : ℤ) : K) = 1 := by rw [hab]; simp
    push_cast at e
    have h₀ := w.map_add ((a : K) * l) ((b : K) * m)
    rw [e, map_one, map_mul, map_mul] at h₀
    have h₁ : w (a : K) * w (l : K) < 1 :=
      lt_of_le_of_lt (by simpa using mul_le_mul' (hint a) (le_refl (w (l : K)))) hw
    have h₂ : w (b : K) * w (m : K) < 1 :=
      lt_of_le_of_lt (by simpa using mul_le_mul' (hint b) (le_refl (w (m : K)))) h
    exact absurd h₀ (not_le.mpr (max_lt h₁ h₂))
  have hzs : w ((z - 1) * s) < 1 := by
    rw [map_mul]
    calc w (z - 1) * w (s : K) ≤ w (z - 1) * 1 :=
          mul_le_mul' le_rfl (val_le_one w hn hz.pow_eq_one s)
      _ < 1 := by rw [mul_one]; exact val_sub_one_lt w hl hw hz.pow_eq_one
  push_cast [coe_gen]
  rw [Valuation.map_add_eq_of_lt_left _ (by rw [hwm]; exact hzs), hwm]
end GlobalTheory.CycInertial

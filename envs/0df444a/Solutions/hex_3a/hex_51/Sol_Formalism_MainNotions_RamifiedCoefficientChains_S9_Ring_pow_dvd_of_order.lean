-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.S9.Ring.pow_dvd_of_order
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:25:20.698117+00:00
-- url     : https://prove2.me/submissions/fcfe71a8-e257-4d04-b36a-8244a5f4c815

import Mathlib
import Definitions.hex_51.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_EqZeroOfPowDvd
import Theorems.hex_68.hex_ba.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_Ring_eq_X_mul_unit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9.Ring
open Polynomial
variable {K : Type} [Field K]
private theorem algebraMap_powerSeries_self_eq_C {R : Type} [CommRing R] (a : R) :
    algebraMap R (PowerSeries R) a = PowerSeries.C a := by
  first
  | rfl
  | (rw [Algebra.algebraMap_eq_smul_one, PowerSeries.smul_eq_C_mul, mul_one])
  | simp [PowerSeries.algebraMap_apply']
private theorem constantCoeff_aeval_eq_eval_constantCoeff (y : PowerSeries K) (r : K[X]) :
    PowerSeries.constantCoeff (Polynomial.aeval y r) = r.eval (PowerSeries.constantCoeff y) := by
  refine Polynomial.induction_on' r (fun p q hp hq => ?_) (fun n a => ?_)
  · rw [map_add, map_add, hp, hq, Polynomial.eval_add]
  · rw [Polynomial.aeval_monomial, map_mul, map_pow, algebraMap_powerSeries_self_eq_C, PowerSeries.constantCoeff_C,
      Polynomial.eval_monomial]
end Formalism.MainNotions.RamifiedCoefficientChains.S9.Ring
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.Ring
open Polynomial
variable {K : Type} [Field K]
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9.Ring
theorem _root_.solution (r : K[X]) (c : K) (s : PowerSeries K)
    (h0 : PowerSeries.constantCoeff s = 0) (h1 : PowerSeries.coeff 1 s ≠ 0) (b : ℕ)
    (hb : (PowerSeries.X : PowerSeries K) ^ b ∣ Polynomial.aeval (PowerSeries.C c + s) r) :
    (Polynomial.X - Polynomial.C c) ^ b ∣ r := by
  obtain ⟨u, hu, hsu⟩ := eq_X_mul_unit s h0 h1
  have hsub : Polynomial.aeval (PowerSeries.C c + s) (Polynomial.X - Polynomial.C c) = s := by
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, algebraMap_powerSeries_self_eq_C, add_sub_cancel_left]
  induction b generalizing r with
  | zero => simp
  | succ b ih =>
    have hX : (PowerSeries.X : PowerSeries K) ∣ Polynomial.aeval (PowerSeries.C c + s) r :=
      (dvd_pow_self _ (Nat.succ_ne_zero b)).trans hb
    have hroot : r.IsRoot c := by
      rw [PowerSeries.X_dvd_iff, constantCoeff_aeval_eq_eval_constantCoeff, map_add, PowerSeries.constantCoeff_C, h0,
        add_zero] at hX
      exact hX
    obtain ⟨q, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
    rw [map_mul, hsub] at hb
    have hb' : (PowerSeries.X : PowerSeries K) * PowerSeries.X ^ b ∣
        PowerSeries.X * (u * Polynomial.aeval (PowerSeries.C c + s) q) := by
      rw [← mul_assoc, ← hsu, ← pow_succ']
      exact hb
    have hq : (PowerSeries.X : PowerSeries K) ^ b ∣ Polynomial.aeval (PowerSeries.C c + s) q :=
      hu.dvd_mul_left.mp ((mul_dvd_mul_iff_left PowerSeries.X_ne_zero).mp hb')
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih q hq)
end Formalism.MainNotions.RamifiedCoefficientChains.S9.Ring

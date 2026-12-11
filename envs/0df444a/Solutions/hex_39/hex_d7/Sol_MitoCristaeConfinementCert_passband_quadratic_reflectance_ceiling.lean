-- Prove2me | solution 1 for MitoCristaeConfinementCert.passband_quadratic_reflectance_ceiling
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:40:12.480023+00:00
-- url     : https://prove2.me/submissions/befb4c85-1a1a-4874-b94f-24b64c31fabe

import Definitions.hex_9b.hex_7b.Def_MitoCristaeConfinementCert_9VMSN2
import Theorems.hex_08.hex_e8.Thm_MitoCristaeConfinementCert_abs_bound_of_sq_le
import Theorems.hex_f4.hex_bc.Thm_MitoCristaeConfinementCert_cheb_pell_invariant
import Theorems.hex_fc.hex_af.Thm_MitoCristaeConfinementCert_int_sq_nonneg
import Theorems.hex_43.hex_8b.Thm_MitoCristaeConfinementCert_mul_abs_bound
import Theorems.hex_dd.hex_ae.Thm_MitoCristaeConfinementCert_powInt_nonneg

open MitoCristaeConfinementCert

theorem solution (x D : Int) (hD : 0 < D)
    (hPass : -D <= x /\ x <= D) :
    ∀ n : Nat,
      let p := chebStep x D n
      let Dn := powInt D n
      (-(Int.ofNat n * Dn) <= D * p.2 /\ D * p.2 <= Int.ofNat n * Dn) := by
  intro n
  induction n with
  | zero =>
    simp [chebStep, powInt]
  | succ k ih =>
    simp only [chebStep] at ih ⊢
    let tk := (chebStep x D k).1
    let um := (chebStep x D k).2
    let Dk := powInt D k
    change (-(Int.ofNat (k + 1) * powInt D (k + 1)) <= D * (tk + x * um) /\
            D * (tk + x * um) <= Int.ofNat (k + 1) * powInt D (k + 1))
    have hDk_nn : 0 <= Dk := powInt_nonneg D (by omega) k
    have hPell : tk * tk + (D * D - x * x) * (um * um) = Dk * Dk := cheb_pell_invariant x D k
    have hx2 : x * x <= D * D := by
      have hm := mul_abs_bound x x D D (by omega) (by omega) hPass hPass
      exact hm.2
    have hq_nn : 0 <= (D * D - x * x) * (um * um) :=
      Int.mul_nonneg (by omega) (int_sq_nonneg um)
    have htk_sq : tk * tk <= Dk * Dk := by omega
    have htk_abs : -Dk <= tk /\ tk <= Dk := abs_bound_of_sq_le tk Dk hDk_nn htk_sq
    have hDtk : -(D * Dk) <= D * tk /\ D * tk <= D * Dk :=
      mul_abs_bound D tk D Dk (by omega) hDk_nn ⟨by omega, by omega⟩ htk_abs
    have hXum : -(D * (Int.ofNat k * Dk)) <= x * (D * um) /\ x * (D * um) <= D * (Int.ofNat k * Dk) :=
      mul_abs_bound x (D * um) D (Int.ofNat k * Dk) (by omega)
        (Int.mul_nonneg (Int.natCast_nonneg k) hDk_nn) hPass ih
    have hEq1 : D * (tk + x * um) = D * tk + x * (D * um) := by
      rw [Int.mul_add]
      have hc : D * (x * um) = x * (D * um) := by
        rw [← Int.mul_assoc D x um, Int.mul_comm D x, Int.mul_assoc x D um]
      rw [hc]
    have hPow1 : powInt D (k + 1) = D * Dk := rfl
    have hEq2 : Int.ofNat (k + 1) * (D * Dk) = D * Dk + D * (Int.ofNat k * Dk) := by
      have hk1 : Int.ofNat (k + 1) = 1 + Int.ofNat k := by
        simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_one]
        omega
      rw [hk1, Int.add_mul, Int.one_mul]
      have hc : Int.ofNat k * (D * Dk) = D * (Int.ofNat k * Dk) := by
        rw [← Int.mul_assoc (Int.ofNat k) D Dk, Int.mul_comm (Int.ofNat k) D, Int.mul_assoc D (Int.ofNat k) Dk]
      rw [hc]
    rw [hPow1, hEq1, hEq2]
    exact ⟨by omega, by omega⟩

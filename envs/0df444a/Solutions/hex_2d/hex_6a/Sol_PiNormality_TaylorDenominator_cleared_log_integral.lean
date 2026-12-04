-- Prove2me | solution 1 for PiNormality.TaylorDenominator.cleared_log_integral
-- status  : ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T08:16:46.342744+00:00
-- url     : https://prove2.me/submissions/219b4916-46bc-45a1-8113-0e0fc6348fe8

import Mathlib
import Definitions.hex_52.hex_12.Def_OAIQ068A009
import Definitions.hex_0e.hex_bd.Def_OAIQ068A017
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
namespace OAI

namespace PiExponent.Arithmetic

























theorem dvd_lcmUpto_of_pos_le {k T : ℕ} (hk : 0 < k) (hkT : k ≤ T) :
    k ∣ Nat.lcmUpto T := by
  exact Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨hk, hkT⟩)































end PiExponent.Arithmetic

end OAI
open scoped BigOperators Topology
open Filter Topology Asymptotics OAI OAI.PiExponent
open OAI.PiExponent.InterpolationMatrix OAI.PiExponent.MatrixArithmetic
open PiNormality.TaylorDenominator
theorem solution (T : ℕ) :
    Polynomial.C (Nat.lcmUpto (T - 1) : ℂ) * PowerSeries.trunc T (PowerSeries.log ℂ) ∈
      (Polynomial.mapRingHom (Int.castRingHom ℂ)).range := by
  apply (Polynomial.mem_map_range _).mpr
  intro k
  rw [Polynomial.coeff_C_mul, PowerSeries.coeff_trunc]
  split_ifs with hk
  · by_cases hzero : k = 0
    · simp [hzero]
    obtain ⟨u, hu⟩ := Arithmetic.dvd_lcmUpto_of_pos_le (Nat.pos_of_ne_zero hzero)
      (show k ≤ T - 1 by omega)
    refine ⟨((-1 : ℤ) ^ (k + 1)) * (u : ℤ), ?_⟩
    rw [PowerSeries.coeff_log, if_neg hzero, hu]
    have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hzero
    push_cast
    simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
    field_simp
  · simp

-- Prove2me | solution 1 for DynApproxIdx.Main.native_published_old_charge
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T22:54:14.093698+00:00
-- url     : https://prove2.me/submissions/814efb33-3ab6-4f49-bd5e-47cf22a9ab72

import Definitions.hex_33.hex_87.Def_DynApproxIdx_Main_NativePublishedOldCharge
import Theorems.hex_a7.hex_dd.Thm_DynApproxIdx_Main_native_published_old_count

open DynApproxIdx.Main
open OrderedNameTable NumericParsePass NativeExecutePatchPair NativeNumericBatch NativePublishedOldCharge

theorem solution : NativePublishedOldCharge.Spec := by
  intro bits σ B top root e x y w side t L c hready words start root' L' g d hpublished
  have hcount := native_published_old_count σ B top root e x w side t L c hready
    words start root' L' g d hpublished
  have hN : count (pack t (x.rows e side)).2 + y.size e ≤ count t + x.size e + y.size e := by
    omega
  have hlog : logBound (count (pack t (x.rows e side)).2 + y.size e) ≤
      logBound (count t + x.size e + y.size e) := by
    unfold logBound
    exact Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
  have hpow : (logBound (count (pack t (x.rows e side)).2 + y.size e)) ^ 2 ≤
      (logBound (count t + x.size e + y.size e)) ^ 2 := Nat.pow_le_pow_left hlog 2
  unfold wordCharge
  exact Nat.mul_le_mul_right (y.size e) (Nat.mul_le_mul_left 1120 hpow)

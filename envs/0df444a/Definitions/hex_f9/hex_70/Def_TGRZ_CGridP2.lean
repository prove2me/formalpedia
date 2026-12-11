-- Prove2me | Definitions.hex_f9.hex_70.Def_TGRZ_CGridP2
-- name    : TGRZ_CGridP2
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-11T10:52:24.686614+00:00
-- url     : https://prove2.me/theorems/f970b1dd-b38d-5c94-a442-246a5d08f1d4
-- title:
--   probe: tm_spec false branch
-- statement:
--   probe of tm_spec branches

import Mathlib
import Definitions.hex_12.hex_44.Def_TGRZ_CGridA0
import Definitions.hex_33.hex_d6.Def_TGRZ_CGridA2
open scoped BigOperators
open Finset Real
open scoped ArithmeticFunction.Moebius

namespace TernaryGoldbach.Prelim
namespace CGrid
example {A Lh v : ℕ} (hv : 1 ≤ v) (hL : 10 ^ 30 * Real.log v ≤ Lh) (hs : sqf v = false) :
    10 ^ 15 * (|(μ v : ℝ)| / (v * v : ℕ) * betaf ((A : ℝ) / 1000) v) ≤ tm A Lh v := by
  have hh : tm A Lh v = 0 := by unfold tm; simp [hs]
  rw [hh, moebius_zero_of_sqf hs]
  simp

end CGrid
end TernaryGoldbach.Prelim



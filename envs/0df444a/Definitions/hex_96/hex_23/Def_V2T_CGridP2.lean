-- Prove2me | Definitions.hex_96.hex_23.Def_V2T_CGridP2
-- name    : V2T_CGridP2
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-11T14:29:59.359151+00:00
-- url     : https://prove2.me/theorems/9623b3e7-6678-5286-92e8-98801e2c91e0
-- title:
--   V2T_CGridP2
-- statement:
--   [H] v2 chain with c0 = 31.521: V2T_CGridP2

import Mathlib
import Definitions.hex_91.hex_5b.Def_V2N_CGridA0
import Definitions.hex_1a.hex_52.Def_V2O_CGridA2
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



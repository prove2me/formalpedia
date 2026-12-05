-- Prove2me | Definitions.hex_2b.hex_41.Def_Helfgott_MellinG10
-- name    : Helfgott_MellinG10
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-05T13:58:49.587018+00:00
-- url     : https://prove2.me/theorems/2b41bdf0-3bee-5f08-906b-c107c075af25
-- title:
--   Mellin core MellinG10
-- statement:
--   External Lean formalization core, split part.
-- source:
--   calr3/ternary-goldbach, split for compile budget

import Mathlib
import Definitions.hex_16.hex_71.Def_Helfgott_EtaSqLogCore
import Definitions.hex_09.hex_6f.Def_Helfgott_MellinF1
import Definitions.hex_d1.hex_23.Def_Helfgott_MellinF2
import Definitions.hex_81.hex_a5.Def_Helfgott_MellinF3
import Definitions.hex_3e.hex_7e.Def_Helfgott_MellinF4
import Definitions.hex_a7.hex_ed.Def_Helfgott_MellinG1
import Definitions.hex_c8.hex_24.Def_Helfgott_MellinG2
import Definitions.hex_cd.hex_06.Def_Helfgott_MellinG3
import Definitions.hex_73.hex_e0.Def_Helfgott_MellinG4
import Definitions.hex_66.hex_aa.Def_Helfgott_MellinG5
import Definitions.hex_c1.hex_a3.Def_Helfgott_MellinG6
import Definitions.hex_e1.hex_a7.Def_Helfgott_MellinG7
import Definitions.hex_20.hex_f1.Def_Helfgott_MellinG8
import Definitions.hex_e6.hex_ed.Def_Helfgott_MellinG9

set_option maxHeartbeats 0

/- ===== GRHUpTo (inline from GRH.lean) ===== -/
namespace TernaryGoldbach.MajorArcs

def GRHUpTo {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) : Prop :=
  ∀ ρ : ℂ, χ.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ T → ρ.re = 1 / 2

/- ===== TernaryGoldbach/MajorArcs/Prop715.lean (prop_9_5_1 prefix) ===== -/
namespace TernaryGoldbach.MajorArcs

open TernaryGoldbach.Helfgott (etaPlus)
open TernaryGoldbach.Explicit (Cg aH Z3g ZLg E1g E2g c3g BPz2 VgL Jl SsumG phi1 phi2 cA_sq_le)

theorem log_ge_1e12 {x : ℝ} (hx : 1e12 ≤ x) : 27 ≤ Real.log x := by
  have h : (27 : ℝ) ≤ Real.log 1e12 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have h1 := Real.exp_one_lt_d9
    have : Real.exp 27 = Real.exp 1 ^ 27 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    calc Real.exp 1 ^ 27 ≤ (2.7182818286 : ℝ) ^ 27 := pow_le_pow_left₀ (Real.exp_pos 1).le h1.le 27
      _ ≤ 1e12 := by norm_num
  exact h.trans (Real.log_le_log (by norm_num) hx)


end TernaryGoldbach.MajorArcs



-- Prove2me | solution 1 for SquareMaximality.Boundary.log_factor_of_ratio_le_exp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:15:57.864168+00:00
-- url     : https://prove2.me/submissions/4e33e2fa-6314-4582-8aed-93070c538360

import Definitions.hex_cf.hex_89.Def_SquareMaximality_Boundary_Degenerate
import Definitions.hex_a0.hex_a4.Def_SquareMaximality_Penalties
import Definitions.hex_35.hex_53.Def_SquareMaximality_Boundary_Assembly

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
namespace SquareMaximality.Boundary
theorem _root_.solution
    {a b n : ℕ} {κ : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hfactor : (a : ℝ) / (b : ℝ) ≤ Real.exp (-κ * (n : ℝ))) :
    Real.log (a : ℝ) - Real.log (b : ℝ) ≤ -κ * (n : ℝ) := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hratio : 0 < (a : ℝ) / (b : ℝ) := div_pos haR hbR
  have hexp : 0 < Real.exp (-κ * (n : ℝ)) := Real.exp_pos _
  have hlog := Real.strictMonoOn_log.monotoneOn
    (show (a : ℝ) / (b : ℝ) ∈ Set.Ioi 0 from hratio)
    (show Real.exp (-κ * (n : ℝ)) ∈ Set.Ioi 0 from hexp) hfactor
  rw [Real.log_div (ne_of_gt haR) (ne_of_gt hbR), Real.log_exp] at hlog
  exact hlog
end SquareMaximality.Boundary

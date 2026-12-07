-- Prove2me | solution 2 for Sendov.sum_map_sub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:25:08.754565+00:00
-- url     : https://prove2.me/submissions/45756963-a680-41e8-8833-6bd0291826ec

import Definitions.hex_8a.hex_68.Def_Sendov_Counterexample_Identities
import Definitions.hex_e6.hex_02.Def_Sendov_Analytic_Defect
import Definitions.hex_33.hex_80.Def_Sendov_Analytic_Polar
import Definitions.hex_d4.hex_bd.Def_Sendov_Analytic_Jsum
set_option autoImplicit false
open Sendov
theorem solution (s : Multiset ℂ) (f g : ℂ → ℂ) :
    (s.map (fun v => f v - g v)).sum = (s.map f).sum - (s.map g).sum := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp

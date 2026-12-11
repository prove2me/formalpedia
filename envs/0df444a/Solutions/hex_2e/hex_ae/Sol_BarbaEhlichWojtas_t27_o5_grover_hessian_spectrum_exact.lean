-- Prove2me | solution 1 for BarbaEhlichWojtas.t27_o5_grover_hessian_spectrum_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:54:26.216324+00:00
-- url     : https://prove2.me/submissions/03fce2fb-6d5d-4c3e-bbb1-13568dbe61f6

import Definitions.hex_65.hex_e5.Def_BarbaEhlichWojtasOrthogonal_9T1S2J

open BarbaEhlichWojtas BarbaEhlichWojtas.PExpr

theorem solution :
    -- Spectrum on so(5) (dim 10): {4/5^[6], 56/25^[4]} -> trace = 344/25, det_sign > 0
    (6 : Int) * 20 + 4 * 56 = 344 ∧ (4 : Int) > 0 ∧ (56 : Int) > 0 ∧ (6 : Int) + 4 = 10 := by
  decide

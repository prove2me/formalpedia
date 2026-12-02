-- Prove2me | solution 1 for PPN.gr_alpha_zeta_parameters
-- status  : ACCEPTED   (prove)
-- author  : @세리나
-- created : 2026-12-01T11:02:55.223387+00:00
-- url     : https://prove2.me/submissions/3dc74a4a-b55f-4dbf-a39e-9a489b9f064f

import Mathlib
import Definitions.hex_84.hex_68.Def_PPN

theorem solution :
    PPN.alpha1 PPN.grPPN = 0 ∧ PPN.alpha2 PPN.grPPN = 0 ∧ PPN.alpha3 PPN.grPPN = 0
      ∧ PPN.zeta1 PPN.grPPN = 0 ∧ PPN.zeta2 PPN.grPPN = 0 ∧ PPN.zeta3 PPN.grPPN = 0
      ∧ PPN.zeta4 PPN.grPPN = 0 ∧ PPN.xi PPN.grPPN = 0 := by
  norm_num [PPN.grPPN, PPN.alpha1, PPN.alpha2, PPN.alpha3,
    PPN.zeta1, PPN.zeta2, PPN.zeta3, PPN.zeta4, PPN.xi]

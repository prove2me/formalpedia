-- Prove2me | solution 1 for local_product_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:23:18.492906+00:00
-- url     : https://prove2.me/submissions/6e7d39ab-d6e4-4201-9bb0-b26d2d7c88e7

import Mathlib
import Definitions.hex_29.hex_43.Def_Formalism_PeriodIntegrals_LocProdFormula
import Definitions.hex_06.hex_e5.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ProdFormulaE
import Definitions.hex_98.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalProductFormula_LocProdFormulaOf
import Definitions.hex_4f.hex_55.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocProdFormula
import Theorems.hex_a2.hex_b2.Thm_PI_LocProdFormulaW_locProdFormula_of
import Theorems.hex_47.hex_d1.Thm_product_formula_e


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.LocProdFormula :=
  PI.LocProdFormulaW.locProdFormula_of product_formula_e

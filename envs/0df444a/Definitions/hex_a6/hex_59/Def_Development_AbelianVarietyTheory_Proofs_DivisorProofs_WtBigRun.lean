-- Prove2me | Definitions.hex_a6.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WtBigRun
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WtBigRun
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T13:40:04.041725+00:00
-- url     : https://prove2.me/theorems/a65932b0-b1cf-5d20-bb53-cac5b79bc328
-- title:
--   Wt Big Run
-- statement:
--   Definitions and structural lemmas for Wt Big Run, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WtBigRun.lean

import Mathlib
import Definitions.hex_8c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CovolXOfCovol
import Definitions.hex_8e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CuspIso
import Definitions.hex_39.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnchoredWeightIndefiniteLiftGapsStatement
import Definitions.hex_44.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RunSizesQuotientGapsLargeStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.BigTop GlobalTheory.CovTop
  GlobalTheory.CompHS GlobalTheory.HSApp
namespace GlobalTheory.HSApp
end GlobalTheory.HSApp



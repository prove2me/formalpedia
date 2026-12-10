-- Prove2me | Definitions.hex_2e.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowGoodLatticeNeBot
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowGoodLatticeNeBot
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T09:39:18.10094+00:00
-- url     : https://prove2.me/theorems/2e3813a5-6175-5ebb-ac57-9f9503e31ad2
-- title:
--   Row Good Lattice Ne Bot
-- statement:
--   Definitions and structural lemmas for Row Good Lattice Ne Bot, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RowGoodLatticeNeBot.lean

import Mathlib
import Definitions.hex_8c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CovolXOfCovol
import Definitions.hex_b6.hex_bf.Def_Formalism_LocalToGlobal_IndefiniteReal_PrimitivePackageFullHecke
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
set_option synthInstance.maxHeartbeats 400000
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Pj Formalism.IndefR.Links Formalism.IndefR.FWT
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.BigTop GlobalTheory.CovTop
attribute [local instance] Formalism.BasicNotions.Host.cmStar



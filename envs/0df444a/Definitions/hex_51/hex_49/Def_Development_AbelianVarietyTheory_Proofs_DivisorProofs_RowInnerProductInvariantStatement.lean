-- Prove2me | Definitions.hex_51.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowInnerProductInvariantStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowInnerProductInvariantStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T11:01:08.824611+00:00
-- url     : https://prove2.me/theorems/5149d1dc-2ea0-59bf-95a9-8d2787dd3d01
-- title:
--   Row Inner Product Invariant Statement
-- statement:
--   Definitions and structural lemmas for Row Inner Product Invariant Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RowInnerProductInvariantStatement.lean

import Mathlib
import Definitions.hex_1f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowInnerProductInvariant
import Mathlib
import Definitions.hex_8c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CovolXOfCovol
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Pj Formalism.IndefR.Links Formalism.IndefR.FWT
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.BigTop



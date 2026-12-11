-- Prove2me | Definitions.hex_d7.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeMaxSquaredBoundStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeMaxSquaredBoundStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T18:13:54.586037+00:00
-- url     : https://prove2.me/theorems/d72b501f-6c29-5ba7-9e24-ed6024c79677
-- title:
--   Slope Max Squared Bound Statement
-- statement:
--   Definitions and structural lemmas for Slope Max Squared Bound Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SlopeMaxSquaredBoundStatement.lean

import Mathlib
import Definitions.hex_34.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeMaxSquaredBound
import Definitions.hex_4f.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuoIff
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_46.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifOfSpaceEq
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
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR.Links ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.BigTop GlobalTheory.CovTop
set_option synthInstance.maxHeartbeats 400000



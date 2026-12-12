-- Prove2me | Definitions.hex_71.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMeasureOfPrintsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMeasureOfPrintsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:57:25.493482+00:00
-- url     : https://prove2.me/theorems/71e10dc8-afa4-5989-91c6-955a7137ba5a
-- title:
--   One Measure Of Prints Statement
-- statement:
--   Definitions and structural lemmas for One Measure Of Prints Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneMeasureOfPrintsStatement.lean

import Mathlib
import Definitions.hex_07.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMeasureOfPublished
import Mathlib
import Definitions.hex_a1.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasAtOf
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
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.BigTop GlobalTheory.CovTop GlobalTheory.CovTop.MeasRd
open Formalism.MainNotions



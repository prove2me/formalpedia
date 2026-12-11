-- Prove2me | Definitions.hex_4e.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLevelComponentTransportCompStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLevelComponentTransportCompStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T22:06:42.668969+00:00
-- url     : https://prove2.me/theorems/4e294f48-b2c0-5643-a26f-acb3228a3432
-- title:
--   Is Level Component Transport Comp Statement
-- statement:
--   Definitions and structural lemmas for Is Level Component Transport Comp Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLevelComponentTransportCompStatement.lean

import Mathlib
import Definitions.hex_25.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLevelComponentTransportComp
import Mathlib
import Definitions.hex_97.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransp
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
open NumberField IsDedekindDomain Module ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.CovTop Formalism.L2.Pj GlobalTheory.FormTies GlobalTheory.Shares
open ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA GlobalTheory.ShareOn



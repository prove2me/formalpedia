-- Prove2me | Definitions.hex_0f.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitRowsUniformLinksRankStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitRowsUniformLinksRankStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T06:26:08.380249+00:00
-- url     : https://prove2.me/theorems/0f10fb02-0bfe-5054-87dc-504f9e8699ef
-- title:
--   Split Rows Uniform Links Rank Statement
-- statement:
--   Definitions and structural lemmas for Split Rows Uniform Links Rank Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitRowsUniformLinksRankStatement.lean

import Mathlib
import Definitions.hex_1d.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitRowsUniformLinksRank
import Definitions.hex_f0.hex_a9.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SingleIndexPlacesAreTwisted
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
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx Formalism.IndefR.FWT
open GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.OntoChain GlobalTheory.RealIndexBound GlobalTheory.OnTies



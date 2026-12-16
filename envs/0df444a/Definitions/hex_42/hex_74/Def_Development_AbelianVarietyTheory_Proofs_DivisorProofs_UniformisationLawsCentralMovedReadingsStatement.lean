-- Prove2me | Definitions.hex_42.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationLawsCentralMovedReadingsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationLawsCentralMovedReadingsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T10:52:24.026075+00:00
-- url     : https://prove2.me/theorems/42743f9e-44f7-53a7-bc8c-05c6079e565d
-- title:
--   Uniformisation Laws Central Moved Readings Statement
-- statement:
--   Definitions and structural lemmas for Uniformisation Laws Central Moved Readings Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformisationLawsCentralMovedReadingsStatement.lean

import Mathlib
import Definitions.hex_c4.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationLawsCentralMovedReadings
import Mathlib
import Definitions.hex_68.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullHeckeRealDatMovedReadings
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
open Formalism.IndefR.FWT GlobalTheory.BigTop GlobalTheory.OntoChain GlobalTheory.RealIndexBound GlobalTheory.OnTies GlobalTheory.SeriesTie GlobalTheory.BigOn GlobalTheory.BigOn.Exp
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RealGeo GlobalTheory.Unframe GlobalTheory.UnframePt



-- Prove2me | Definitions.hex_71.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWhittakerCharacterPairStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWhittakerCharacterPairStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T11:38:40.883545+00:00
-- url     : https://prove2.me/theorems/71b11dfa-e346-524b-b4a9-bda4097c019f
-- title:
--   Exists Whittaker Character Pair Statement
-- statement:
--   Definitions and structural lemmas for Exists Whittaker Character Pair Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsWhittakerCharacterPairStatement.lean

import Mathlib
import Definitions.hex_69.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWhittakerCharacterPair
import Definitions.hex_c3.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsArchOne
import Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_GreenSeriesSt
import Definitions.hex_f8.hex_e3.Def_Formalism_LocalToGlobal_GlobalTheory_IrreducibleOfCountSizes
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
open GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.OntoChain GlobalTheory.RealIndexBound GlobalTheory.OnTies GlobalTheory.ShareOn Formalism.MainNotions.ArithmeticCylinders



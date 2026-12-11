-- Prove2me | Definitions.hex_02.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowsBOfClauses
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowsBOfClauses
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T22:00:37.465208+00:00
-- url     : https://prove2.me/theorems/02ffd0e1-9b9e-5ada-8fb7-df9ea69cc6a2
-- title:
--   Rows BOf Clauses
-- statement:
--   Definitions and structural lemmas for Rows BOf Clauses, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RowsBOfClauses.lean

import Mathlib
import Definitions.hex_66.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_RealTB
import Definitions.hex_d8.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneFormMapRowThreeLevelOfCharacterisationStatement
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj Formalism.L2 Formalism.L2.Rows Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.RowsAtRealTB
end GlobalTheory.RowsAtRealTB



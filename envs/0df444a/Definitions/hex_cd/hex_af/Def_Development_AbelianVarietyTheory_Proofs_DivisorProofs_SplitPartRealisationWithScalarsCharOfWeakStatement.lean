-- Prove2me | Definitions.hex_cd.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPartRealisationWithScalarsCharOfWeakStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPartRealisationWithScalarsCharOfWeakStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T10:28:00.461728+00:00
-- url     : https://prove2.me/theorems/cdaf0e6a-d15e-5e22-9623-1f8ec920365a
-- title:
--   Split Part Realisation With Scalars Char Of Weak Statement
-- statement:
--   Definitions and structural lemmas for Split Part Realisation With Scalars Char Of Weak Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitPartRealisationWithScalarsCharOfWeakStatement.lean

import Mathlib
import Definitions.hex_55.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPartRealisationWithScalarsCharOfWeak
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



-- Prove2me | Definitions.hex_ed.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndexBoundParameterRequirementsEventuallyFamilyStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndexBoundParameterRequirementsEventuallyFamilyStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T05:41:48.326568+00:00
-- url     : https://prove2.me/theorems/ede3a8f1-2cef-550c-813d-1bfa5906a285
-- title:
--   Index Bound Parameter Requirements Eventually Family Statement
-- statement:
--   Definitions and structural lemmas for Index Bound Parameter Requirements Eventually Family Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IndexBoundParameterRequirementsEventuallyFamilyStatement.lean

import Mathlib
import Definitions.hex_e5.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndexBoundParameterRequirementsEventuallyFamily
import Definitions.hex_f0.hex_a9.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SingleIndexPlacesAreTwisted
import Definitions.hex_ca.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OnWithOfIsEmpty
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



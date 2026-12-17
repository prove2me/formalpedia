-- Prove2me | Definitions.hex_a7.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComparisonOffTypePlaces
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComparisonOffTypePlaces
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:31:51.151226+00:00
-- url     : https://prove2.me/theorems/a72fada8-1ca6-56cd-9db1-4a65c58a7d0b
-- title:
--   Comparison Off Type Places
-- statement:
--   Definitions and structural lemmas for Comparison Off Type Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComparisonOffTypePlaces.lean

import Mathlib
import Definitions.hex_f0.hex_a9.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SingleIndexPlacesAreTwisted
import Definitions.hex_0a.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassSumsSpanCuspFormsBaseTupleSecondField
import Definitions.hex_ef.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondLinkOfWeightRowsStatement
import Definitions.hex_a5.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RunNumericalConditionsHoldAlongFamilyStatement
import Definitions.hex_17.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetEqOneOfMemBase
import Definitions.hex_2d.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceLatticeLeSpanThetaSeriesAwayFromOwnPrimeStatement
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
open GlobalTheory.BigTop GlobalTheory.BigOn
namespace GlobalTheory.BigOn
end GlobalTheory.BigOn



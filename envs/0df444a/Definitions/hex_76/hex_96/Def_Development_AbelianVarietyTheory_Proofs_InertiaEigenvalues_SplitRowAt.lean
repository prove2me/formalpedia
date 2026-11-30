-- Prove2me | Definitions.hex_76.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitRowAt
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitRowAt
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T14:09:20.12308+00:00
-- url     : https://prove2.me/theorems/7696c690-1c30-5bfc-af10-16764cfe6118
-- title:
--   Split Row At
-- statement:
--   Definitions and structural lemmas for Split Row At, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SplitRowAt.lean

import Mathlib
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_f2.hex_c2.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_SplitPlaceTypes
import Definitions.hex_ab.hex_cf.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_SplitRowIffOfIsEmpty
import Definitions.hex_81.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinrankMaxUnramifiedSubfieldPadicFinExtPos
import Definitions.hex_5a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPrimeImpliesPlacesSplitStatement
import Definitions.hex_f1.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalFieldUnramifiedStatement
import Definitions.hex_f6.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPrimePlaceCmTypeConjugateStatement
import Definitions.hex_1b.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CmHalfTypePlacesMeetConjugatePairsAndCountStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.FrobeniusOrbits GlobalTheory.IndefiniteRowSideFullHecke.SplitPlaceTypes
namespace GlobalTheory.SplitRowAll
end GlobalTheory.SplitRowAll



-- Prove2me | Definitions.hex_e1.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCharZeroEigenformSurvivingCompositionFactoStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCharZeroEigenformSurvivingCompositionFactoStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T09:57:37.01812+00:00
-- url     : https://prove2.me/theorems/e1f03839-c96b-5336-b058-727e11169a90
-- title:
--   Exists Char Zero Eigenform Surviving Composition Facto Statement
-- statement:
--   Definitions and structural lemmas for Exists Char Zero Eigenform Surviving Composition Facto Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCharZeroEigenformSurvivingCompositionFactoStatement.lean

import Mathlib
import Definitions.hex_ab.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCharZeroEigenformSurvivingCompositionFacto
import Definitions.hex_47.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LiftFrameEmbeddingBase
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Pj GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.ExpTie GlobalTheory.ExpFrame Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.LogSmallConstantBounds Formalism.CohomologicalDescent.ShortWeightBounds Formalism.CohomologicalDescent.LD Formalism.RankGapBounds.FormsTensorLocalization



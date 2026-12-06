-- Prove2me | Definitions.hex_dc.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisFactorTiltLogBdRPlusStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisFactorTiltLogBdRPlusStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T17:50:02.016329+00:00
-- url     : https://prove2.me/theorems/dc2a4de9-b5c8-5b67-a604-56af3389955a
-- title:
--   Galois Factor Tilt Log Bd RPlus Statement
-- statement:
--   Definitions and structural lemmas for Galois Factor Tilt Log Bd RPlus Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisFactorTiltLogBdRPlusStatement.lean

import Mathlib
import Definitions.hex_04.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisFactorTiltLogBdRPlus
import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_b1.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KummerNotCoboundary
import Definitions.hex_24.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsLogAExtends
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc GlobalTheory.Pst GlobalTheory.BKLim GlobalTheory.Cong Matrix
open scoped Formalism.Per NNReal



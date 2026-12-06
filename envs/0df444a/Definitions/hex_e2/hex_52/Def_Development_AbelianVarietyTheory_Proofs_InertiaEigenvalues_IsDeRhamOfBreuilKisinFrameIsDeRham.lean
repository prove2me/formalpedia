-- Prove2me | Definitions.hex_e2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDeRhamOfBreuilKisinFrameIsDeRham
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDeRhamOfBreuilKisinFrameIsDeRham
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T04:16:02.433527+00:00
-- url     : https://prove2.me/theorems/e252c092-6fa8-5f1b-a647-2aa74823f1be
-- title:
--   Is De Rham Of Breuil Kisin Frame Is De Rham
-- statement:
--   Definitions and structural lemmas for Is De Rham Of Breuil Kisin Frame Is De Rham, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsDeRhamOfBreuilKisinFrameIsDeRham.lean

import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_ac.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDeRhamOfInvertiblePeriodMatrix
import Definitions.hex_70.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantBasisDeRhamBreuilKisinStatement
import Definitions.hex_71.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinPreframeBoundedPolesStatement
import Definitions.hex_48.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyLocalPeriodRingsData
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
namespace GlobalTheory.BKLim
end GlobalTheory.BKLim



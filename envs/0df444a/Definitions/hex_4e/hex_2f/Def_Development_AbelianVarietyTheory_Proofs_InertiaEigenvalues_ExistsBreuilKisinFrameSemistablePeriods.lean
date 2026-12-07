-- Prove2me | Definitions.hex_4e.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBreuilKisinFrameSemistablePeriods
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBreuilKisinFrameSemistablePeriods
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T19:28:57.729482+00:00
-- url     : https://prove2.me/theorems/4e2f88ba-de04-508e-b9f2-efb0912eb880
-- title:
--   Exists Breuil Kisin Frame Semistable Periods
-- statement:
--   Definitions and structural lemmas for Exists Breuil Kisin Frame Semistable Periods, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsBreuilKisinFrameSemistablePeriods.lean

import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_c5.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBreuilKisinBasisOfSemistablePeriodsStatement
import Definitions.hex_8a.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemistablePeriodsBreuilKisinGaloisStableStatement
import Definitions.hex_e2.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemistablePeriodFrameIsDeRhamStatement
import Definitions.hex_7b.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvdGalSubStatement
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
namespace GlobalTheory
end GlobalTheory



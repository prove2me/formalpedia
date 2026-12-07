-- Prove2me | Definitions.hex_8a.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvdGalSub
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvdGalSub
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T09:46:13.977482+00:00
-- url     : https://prove2.me/theorems/8adf2d6e-832c-5ef0-82c2-cf5e6f1c5f7f
-- title:
--   Dvd Gal Sub
-- statement:
--   Definitions and structural lemmas for Dvd Gal Sub, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DvdGalSub.lean

import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_19.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDiscMaps
import Definitions.hex_6a.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisActionExtendsToAinfDiscRings
import Definitions.hex_82.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfDvdOfClosedDiscDvdEisensteinPowStatement
import Definitions.hex_c3.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinDiscExistsConstAddXMulStatement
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
namespace GlobalTheory.BKLim.CrPer
variable {l : ℕ} [Fact l.Prime] {K : FinExt l}
end GlobalTheory.BKLim.CrPer



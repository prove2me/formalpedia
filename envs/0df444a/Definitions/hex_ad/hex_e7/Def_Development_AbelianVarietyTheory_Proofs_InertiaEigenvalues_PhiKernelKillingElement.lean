-- Prove2me | Definitions.hex_ad.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiKernelKillingElement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiKernelKillingElement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T10:44:42.668315+00:00
-- url     : https://prove2.me/theorems/ade79c82-5f46-5a37-b561-21a594571493
-- title:
--   Phi Kernel Killing Element
-- statement:
--   Definitions and structural lemmas for Phi Kernel Killing Element, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PhiKernelKillingElement.lean

import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_26.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAdaptedOfSurjective
import Definitions.hex_30.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BdRFiltrationKerThetaGeneratorFacts
import Definitions.hex_2e.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiSTmul
import Definitions.hex_99.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsExtFixing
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
open GlobalTheory.HodgeAt
noncomputable section
namespace GlobalTheory.HodgeAt
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) (σ : GQ l) (L : FinExt l)
end GlobalTheory.HodgeAt



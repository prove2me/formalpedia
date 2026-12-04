-- Prove2me | Definitions.hex_fd.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HodgeStructureOfAdaptedInvariantFamily
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HodgeStructureOfAdaptedInvariantFamily
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T07:19:54.474854+00:00
-- url     : https://prove2.me/theorems/fd089c4f-6221-5e13-8106-b5bd3f351769
-- title:
--   Hodge Structure Of Adapted Invariant Family
-- statement:
--   Definitions and structural lemmas for Hodge Structure Of Adapted Invariant Family, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HodgeStructureOfAdaptedInvariantFamily.lean

import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_15.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemFilPIffEvPt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc GlobalTheory.Pst GlobalTheory.BKLim GlobalTheory.Cong Matrix
open scoped Formalism.Per NNReal
namespace GlobalTheory.BKLim.AdaptedHodge
variable {l : ℕ} [Fact l.Prime]
end GlobalTheory.BKLim.AdaptedHodge
namespace GlobalTheory.BKLim
end GlobalTheory.BKLim



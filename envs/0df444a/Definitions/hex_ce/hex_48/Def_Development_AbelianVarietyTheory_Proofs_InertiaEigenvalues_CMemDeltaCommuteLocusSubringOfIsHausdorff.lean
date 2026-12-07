-- Prove2me | Definitions.hex_ce.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CMemDeltaCommuteLocusSubringOfIsHausdorff
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CMemDeltaCommuteLocusSubringOfIsHausdorff
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T09:19:18.016009+00:00
-- url     : https://prove2.me/theorems/ce48b768-c5ed-5eeb-b048-49341eb19771
-- title:
--   CMem Delta Commute Locus Subring Of Is Hausdorff
-- statement:
--   Definitions and structural lemmas for CMem Delta Commute Locus Subring Of Is Hausdorff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CMemDeltaCommuteLocusSubringOfIsHausdorff.lean

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_71.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeltaAddSubMemPowStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
noncomputable section
namespace GlobalTheory.BSP.WDelta
variable {l : ℕ} {A : Type} [CommRing A]
variable (l) (a : ℕ) [hl : Fact l.Prime] [NeZero a]
variable {l a}
end GlobalTheory.BSP.WDelta
namespace GlobalTheory.BSP
end GlobalTheory.BSP



-- Prove2me | Definitions.hex_7a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowerSeriesEvaluation
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowerSeriesEvaluation
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T21:37:47.794239+00:00
-- url     : https://prove2.me/theorems/7a7582dd-b241-5ee8-b805-62244fff68e9
-- title:
--   Exists Power Series Evaluation
-- statement:
--   Definitions and structural lemmas for Exists Power Series Evaluation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPowerSeriesEvaluation.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_dc.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfIsIntegral
import Definitions.hex_ee.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvFilD
import Definitions.hex_15.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemFilPIffEvPt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
section
open Formalism Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.MemLoc
open scoped Formalism.Per
namespace Bridge.TateSpanAlt
end Bridge.TateSpanAlt
end
noncomputable section
open Formalism Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL GlobalTheory.MemLoc
open scoped Formalism.Per
namespace GlobalTheory.NL.EvdR
section General
variable {L A : Type*} [Field L] [CommRing A] (c : L →+* A) (t : A)
def part (M : ℕ) (f : PowerSeries L) : A := Polynomial.eval₂RingHom c t (PowerSeries.trunc M f)
variable [IsAdicComplete (Ideal.span {t}) A]
end General
end GlobalTheory.NL.EvdR



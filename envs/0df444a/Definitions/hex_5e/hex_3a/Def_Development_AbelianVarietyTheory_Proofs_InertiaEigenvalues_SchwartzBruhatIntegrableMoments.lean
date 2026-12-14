-- Prove2me | Definitions.hex_5e.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchwartzBruhatIntegrableMoments
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchwartzBruhatIntegrableMoments
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-14T05:37:51.154138+00:00
-- url     : https://prove2.me/theorems/5e3a6b31-88f2-5188-86ac-ac4b2a1d2759
-- title:
--   Schwartz Bruhat Integrable Moments
-- statement:
--   Definitions and structural lemmas for Schwartz Bruhat Integrable Moments, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SchwartzBruhatIntegrableMoments.lean

import Mathlib
import Definitions.hex_0a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DecaysOfMemSmoothSpan
import Definitions.hex_f9.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemContraIff
import Definitions.hex_4b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MeasurePreservingToMixedPiSymm
import Definitions.hex_18.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneAddPowLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxSize 1000
noncomputable section
open NumberField Matrix MeasureTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GroundTheory.Automorphic.GJMatrix GlobalTheory.ThetaPoisson
open scoped Classical
namespace GlobalTheory.SchwartzBruhatMoments
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {m : ℕ}
end GlobalTheory.SchwartzBruhatMoments



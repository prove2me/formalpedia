-- Prove2me | Definitions.hex_90.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSqIntCoeffOfIsSquareIntegrable
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSqIntCoeffOfIsSquareIntegrable
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T06:25:32.473134+00:00
-- url     : https://prove2.me/theorems/903176ab-6631-5f35-875b-75c2e00146a3
-- title:
--   Is Sq Int Coeff Of Is Square Integrable
-- statement:
--   Definitions and structural lemmas for Is Sq Int Coeff Of Is Square Integrable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsSqIntCoeffOfIsSquareIntegrable.lean

import Mathlib
import Definitions.hex_0f.hex_43.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__EssSquareIntegrableSegments_494181717effd488
import Definitions.hex_48.hex_3c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__SquareIntegrableSegment_bbefeb6d10c2f3c2
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL MeasureTheory
namespace GlobalTheory.LocGL.SqIntBridge
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V : Type} [AddCommGroup V] [Module ℂ V] {N : ℕ} {π : Representation ℂ (GL (Fin N) k) V}
end GlobalTheory.LocGL.SqIntBridge
namespace GlobalTheory.Published
end GlobalTheory.Published
end



-- Prove2me | Definitions.hex_da.hex_67.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergmanDensIntegrable
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergmanDensIntegrable
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T14:58:22.598052+00:00
-- url     : https://prove2.me/theorems/da67c3ed-4658-5d83-8381-8af4428c7372
-- title:
--   Statements Bergman Dens Integrable
-- statement:
--   Definitions and structural lemmas for Statements Bergman Dens Integrable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsBergmanDensIntegrable.lean

import Mathlib
import Definitions.hex_29.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergman
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MeasureTheory Set ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.CP
noncomputable section
def BergmanDensIntegrable.Statement : Prop :=
  ∀ {D : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X]
    [BorelSpace X] (A : FinHolAtlas D X) (L : HolLineBundle A) (W : Weight L)
    (dV : SmoothVolume A), Integrable (bergmanDens W dV) dV.μ
end
end GroundTheory.Heights₂.Heights.HilbertSamuel



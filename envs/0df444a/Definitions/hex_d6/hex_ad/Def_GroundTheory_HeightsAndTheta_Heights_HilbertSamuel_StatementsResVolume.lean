-- Prove2me | Definitions.hex_d6.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResVolume
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResVolume
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T12:53:51.237263+00:00
-- url     : https://prove2.me/theorems/d6ad294f-df6d-5f27-8c93-8b2820f395b0
-- title:
--   Statements Res Volume
-- statement:
--   Definitions and structural lemmas for Statements Res Volume, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsResVolume.lean

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory
noncomputable section
def ResVolume.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (P J : Ideal (MRing ι)) (e : ℕ)
    (R : AnRes P J e) [MeasurableSpace R.X] [BorelSpace R.X],
    IsArithVar P (e + 1) → ∃ dV : Measure R.X, IsSmoothVolume R.A dV
end
end GroundTheory.Heights₂.Heights.HilbertSamuel



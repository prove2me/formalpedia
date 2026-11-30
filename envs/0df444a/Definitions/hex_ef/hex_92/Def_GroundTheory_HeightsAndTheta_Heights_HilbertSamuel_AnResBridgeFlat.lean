-- Prove2me | Definitions.hex_ef.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridgeFlat
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridgeFlat
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T12:56:41.632774+00:00
-- url     : https://prove2.me/theorems/ef92c82b-bee2-58bc-939c-9e16ecf5c8f1
-- title:
--   An Res Bridge Flat
-- statement:
--   Definitions and structural lemmas for An Res Bridge Flat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/AnResBridgeFlat.lean

import Mathlib
import Definitions.hex_a4.hex_20.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeE
import Definitions.hex_16.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeK
import Definitions.hex_1e.hex_55.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_NullZero
import Definitions.hex_5a.hex_43.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridgeAnalytic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.AnResBridge
open ReciprocityTheory.ChartRestriction.G.Geo
open MvPolynomial MeasureTheory ReciprocityTheory.AnForm.M Topology Filter Set
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {P J : Ideal (MRing ι)} {e : ℕ} (R : AnRes P J e)
end GroundTheory.Heights₂.Heights.HilbertSamuel.AnResBridge



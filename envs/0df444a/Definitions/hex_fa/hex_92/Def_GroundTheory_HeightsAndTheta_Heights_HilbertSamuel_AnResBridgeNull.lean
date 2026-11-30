-- Prove2me | Definitions.hex_fa.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridgeNull
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridgeNull
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T13:04:34.195826+00:00
-- url     : https://prove2.me/theorems/fa921af7-fbff-5272-ae17-0d6852681656
-- title:
--   An Res Bridge Null
-- statement:
--   Definitions and structural lemmas for An Res Bridge Null, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/AnResBridgeNull.lean

import Mathlib
import Definitions.hex_0e.hex_bb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeL
import Definitions.hex_ef.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridgeFlat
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



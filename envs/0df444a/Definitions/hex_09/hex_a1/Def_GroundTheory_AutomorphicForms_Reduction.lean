-- Prove2me | Definitions.hex_09.hex_a1.Def_GroundTheory_AutomorphicForms_Reduction
-- name    : GroundTheory_AutomorphicForms_Reduction
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T08:57:34.76004+00:00
-- url     : https://prove2.me/theorems/09a18fd9-4971-5885-aca8-cde9c7bb8572
-- title:
--   Reduction
-- statement:
--   Definitions and structural lemmas for Reduction, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/Reduction.lean

import Mathlib
import Definitions.hex_25.hex_52.Def_GroundTheory_AutomorphicForms_NormDetDiagUnitsPosRealToUnits
import Definitions.hex_39.hex_12.Def_GroundTheory_AutomorphicForms_ReductionSplitting
import Definitions.hex_47.hex_be.Def_GroundTheory_AutomorphicForms_ReductionMeasure
import Definitions.hex_0d.hex_82.Def_GroundTheory_AutomorphicForms_ReductionLocalVolume
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set Matrix
open scoped NumberField.AdeleRing RestrictedProduct
open GroundTheory.Global GroundTheory.Global.IdeleGroup
open MeasureTheory
open scoped Pointwise ENNReal
namespace GroundTheory.Automorphic
noncomputable section
namespace Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
instance secondCountableTopology_normOneGL : SecondCountableTopology (normOneGL K n) :=
  TopologicalSpace.Subtype.secondCountableTopology _
end Reduction
end
end GroundTheory.Automorphic



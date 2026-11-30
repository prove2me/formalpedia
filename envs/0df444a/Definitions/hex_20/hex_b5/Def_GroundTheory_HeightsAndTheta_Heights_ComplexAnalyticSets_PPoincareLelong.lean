-- Prove2me | Definitions.hex_20.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PPoincareLelong
-- name    : GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PPoincareLelong
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T01:37:08.846106+00:00
-- url     : https://prove2.me/theorems/20b53147-47b9-4e1d-81a5-43ce1a014405
-- title:
--   PPoincare Lelong
-- statement:
--   Definitions and structural lemmas for PPoincare Lelong, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PPoincareLelong.lean

import Mathlib
import Definitions.hex_d0.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StLelongRegularise
import Definitions.hex_06.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StLelongLimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets
open scoped ContDiff
end GroundTheory.Heights₂.Heights



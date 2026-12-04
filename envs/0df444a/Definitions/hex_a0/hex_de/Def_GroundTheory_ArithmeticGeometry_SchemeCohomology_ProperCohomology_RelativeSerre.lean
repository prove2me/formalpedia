-- Prove2me | Definitions.hex_a0.hex_de.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_RelativeSerre
-- name    : GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_RelativeSerre
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T13:59:09.922002+00:00
-- url     : https://prove2.me/theorems/a0dee2d6-4ae7-5a6a-9296-d3a4e9689bc9
-- title:
--   Relative Serre
-- statement:
--   Definitions and structural lemmas for Relative Serre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/RelativeSerre.lean

import Mathlib
import Definitions.hex_9d.hex_1a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_RelSerreSections
import Definitions.hex_99.hex_69.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_AcyclicLeray
import Definitions.hex_f1.hex_ea.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_QcqsPushforward
import Definitions.hex_a2.hex_76.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ChowProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
universe u
noncomputable section
attribute [local instance] algebraOfOver
namespace ProjScheme
end ProjScheme
end
end GroundTheory.Arith.SchemeCoh



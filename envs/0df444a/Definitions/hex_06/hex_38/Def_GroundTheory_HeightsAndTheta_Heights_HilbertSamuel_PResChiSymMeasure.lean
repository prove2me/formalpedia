-- Prove2me | Definitions.hex_06.hex_38.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResChiSymMeasure
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResChiSymMeasure
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T13:01:24.493925+00:00
-- url     : https://prove2.me/theorems/0638afc2-abda-588d-8d54-2f6e5cb0a68f
-- title:
--   PRes Chi Sym Measure
-- statement:
--   Definitions and structural lemmas for PRes Chi Sym Measure, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResChiSymMeasure.lean

import Mathlib
import Definitions.hex_06.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_MeasurableResPtHsmProjLine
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace ResChiSymMeasure
variable {κ : Type} [Fintype κ]
end ResChiSymMeasure
end
end GroundTheory.Heights₂.Heights.HilbertSamuel



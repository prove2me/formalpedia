-- Prove2me | Definitions.hex_7c.hex_d7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PFibreNormBound
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PFibreNormBound
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T08:39:26.615426+00:00
-- url     : https://prove2.me/theorems/7cd708be-7570-57f1-9646-e3a4de209536
-- title:
--   PFibre Norm Bound
-- statement:
--   Definitions and structural lemmas for PFibre Norm Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PFibreNormBound.lean

import Mathlib
import Definitions.hex_dc.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreNormBound
import Definitions.hex_4a.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsProjAvoidingForm
import Definitions.hex_d5.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreRepresentatives
import Definitions.hex_74.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreNormMax
import Definitions.hex_a0.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsMetricMaxComparison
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MvPolynomial
end GroundTheory.Heights₂.Heights.HilbertSamuel



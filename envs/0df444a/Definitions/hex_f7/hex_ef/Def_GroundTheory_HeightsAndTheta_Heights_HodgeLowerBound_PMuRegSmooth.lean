-- Prove2me | Definitions.hex_f7.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PMuRegSmooth
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PMuRegSmooth
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T14:25:57.021604+00:00
-- url     : https://prove2.me/theorems/f7efd39f-95d3-50ba-8603-a073018121e0
-- title:
--   PMu Reg Smooth
-- statement:
--   Definitions and structural lemmas for PMu Reg Smooth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PMuRegSmooth.lean

import Mathlib
import Definitions.hex_2d.hex_a0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuRegSmooth
import Definitions.hex_1d.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsVertFactorPos
import Definitions.hex_24.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHermExtend
import Definitions.hex_88.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsProjSmoothAlong
import Definitions.hex_7a.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsVertFactorSmooth
import Definitions.hex_29.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PTopNPoly
import Definitions.hex_ad.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PGlueRegularised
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
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology Metric Set
namespace MuRegSmooth
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
end MuRegSmooth
end GroundTheory.Heights₂.Heights.LowerBoundFree



-- Prove2me | Definitions.hex_4b.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSecMRankBound
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSecMRankBound
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T13:24:10.003496+00:00
-- url     : https://prove2.me/theorems/4b98a83a-9d46-596a-a078-fb8d40f476cb
-- title:
--   PSec MRank Bound
-- statement:
--   Definitions and structural lemmas for PSec MRank Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSecMRankBound.lean

import Mathlib
import Definitions.hex_d4.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSecMRankBound
import Definitions.hex_6c.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenericFibreVar
import Definitions.hex_7b.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenericFibreVar
import Definitions.hex_44.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionLatticeFinite
import Definitions.hex_c7.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PDegLTGrowth
import Definitions.hex_04.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyCN
import Definitions.hex_3d.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PGradedFinite
import Definitions.hex_d3.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_IsMultiHomogIdealIff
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
namespace SecMRankBound
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
variable [DecidableEq K]
end SecMRankBound
end
end GroundTheory.Heights₂.Heights.HilbertSamuel



-- Prove2me | Definitions.hex_a4.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineBlockLatticesOverPowerSeriesRing
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineBlockLatticesOverPowerSeriesRing
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T23:02:00.189422+00:00
-- url     : https://prove2.me/theorems/a4d63f19-eeaf-538a-8a99-7198ac89ec0e
-- title:
--   Crystalline Block Lattices Over Power Series Ring
-- statement:
--   Definitions and structural lemmas for Crystalline Block Lattices Over Power Series Ring, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CrystallineBlockLatticesOverPowerSeriesRing.lean

import Mathlib
import Definitions.hex_20.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBlockOfOccurs
import Definitions.hex_43.hex_2e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChebotarevDegreeOneIffCheb_897d6ff5a2cb8115
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_c4.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralBlock
import Definitions.hex_ba.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCrystallineBlockDataOfReductionPairStatement
import Definitions.hex_9b.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WachLatticesRankOneModelsReducedFiltrationStatement
import Definitions.hex_6b.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedBasesBlockTriangularOfReducedEtaleFiltratStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.DIV GlobalTheory.ExpFrame Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.LogSmallConstantBounds Formalism.CohomologicalDescent.ShortWeightBounds Formalism.CohomologicalDescent.LD Formalism.RankGapBounds.FormsTensorLocalization
namespace GlobalTheory.WachBlock
end GlobalTheory.WachBlock
end



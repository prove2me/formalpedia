-- Prove2me | Definitions.hex_3c.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WachLatticesRankOneModelsReducedFiltration
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WachLatticesRankOneModelsReducedFiltration
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T23:24:22.249513+00:00
-- url     : https://prove2.me/theorems/3cb87568-61cf-550e-8d3a-7a2302bbfe7e
-- title:
--   Wach Lattices Rank One Models Reduced Filtration
-- statement:
--   Definitions and structural lemmas for Wach Lattices Rank One Models Reduced Filtration, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WachLatticesRankOneModelsReducedFiltration.lean

import Mathlib
import Definitions.hex_c4.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralBlock
import Definitions.hex_a5.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSlotsGlobal
import Definitions.hex_97.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulVecEqPow
import Definitions.hex_4a.hex_9e.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HeckeLFunctionIdealEulerProduct
import Definitions.hex_81.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitRootCyclotomicExpExpansionsStatement
import Definitions.hex_fc.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableLatticeChainWithLinesMatrixFormStatement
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
open NumberField PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.CohomologicalDescent Formalism.CohomologicalDescent.HeightDescentMinors Formalism.CohomologicalDescent.FrobeniusPeriodChange IsLocalRing GlobalTheory.WachPlace
end



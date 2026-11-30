-- Prove2me | Definitions.hex_6f.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_ArchimedeanWhittakerDerivatives_AvgIntegralSwap
-- name    : Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_ArchimedeanWhittakerDerivatives_AvgIntegralSwap
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T01:24:52.106107+00:00
-- url     : https://prove2.me/theorems/6f005421-269b-5b32-8e0c-e33861f5180e
-- title:
--   Avg Integral Swap
-- statement:
--   Definitions and structural lemmas for Avg Integral Swap, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/ArchimedeanWhittakerDerivatives/AvgIntegralSwap.lean

import Mathlib
import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentBlockColumnIndex
import Definitions.hex_06.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotientAverageAddOfPeriodic
import Definitions.hex_b1.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgSubOfPer
import Definitions.hex_ea.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgIntervalIntegralSwap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace PositivityTheory.Rg.Cz
open GlobalTheory.CuspGeneric MeasureTheory
variable {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G]
end PositivityTheory.Rg.Cz



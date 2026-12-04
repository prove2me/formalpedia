-- Prove2me | Definitions.hex_72.hex_eb.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_NefDivisors_NefRR
-- name    : Development_WeilBound_CoreStatements_TemperedRepresentationTheory_NefDivisors_NefRR
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T02:26:20.81432+00:00
-- url     : https://prove2.me/theorems/72ebddb1-449b-5aa2-b07f-dd2b6ff63818
-- title:
--   Nef RR
-- statement:
--   Definitions and structural lemmas for Nef RR, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/NefDivisors/NefRR.lean

import Definitions.hex_90.hex_1b.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__ProjLineLimit_d0f80322312d4c63
import Definitions.hex_12.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartLatticeLeSpanNormStatement
import Definitions.hex_b5.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartLatticeSpanTwistShiftStatement
import Definitions.hex_63.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimensionalChartLatticeStatement
import Definitions.hex_dc.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinrankLeAddOfMem
import Definitions.hex_f4.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartLatticeDimensionUpperStatement
import Definitions.hex_a2.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TendstoOfAsymptoticBoundsStatement
import Definitions.hex_e4.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNefSectionsAsymptotic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace PositivityTheory.Tls2.Nef
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry GroundTheory.Heights₂.Heights.HilbertSamuel Filter Topology
end PositivityTheory.Tls2.Nef



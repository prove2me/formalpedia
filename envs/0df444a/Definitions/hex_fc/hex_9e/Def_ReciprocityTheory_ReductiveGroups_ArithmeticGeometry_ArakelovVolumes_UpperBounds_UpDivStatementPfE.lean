-- Prove2me | Definitions.hex_fc.hex_9e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_UpDivStatementPfE
-- name    : ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_UpDivStatementPfE
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-30T15:53:39.590427+00:00
-- url     : https://prove2.me/theorems/fc9ecea2-aaba-5240-a751-4d3af323665a
-- title:
--   Up Div Statement Pf E
-- statement:
--   Definitions and structural lemmas for Up Div Statement Pf E, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/UpDivStatementPfE.lean

import Definitions.hex_37.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_UpDivStatementPfD
import Definitions.hex_d8.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfH
import Definitions.hex_3d.hex_df.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfE
import Definitions.hex_06.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustFStatementPfE
import Definitions.hex_b3.hex_b5.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_LogNormSq
import Definitions.hex_41.hex_a3.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_AApproxC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace ReciprocityTheory.ChartRestriction.G.AR.Up
namespace UpDivE
open NumberField Complex Topology Filter ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates UpDivD
open scoped ContDiff
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable (X : Data E r) (Xa : ArchInM X) (x0 : Frame X.Ψ r) (bb : ℝ)
end UpDivE
end ReciprocityTheory.ChartRestriction.G.AR.Up



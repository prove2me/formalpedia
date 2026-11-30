-- Prove2me | Definitions.hex_2d.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryChartSectionFderivBelowDiagonal
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryChartSectionFderivBelowDiagonal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T10:47:01.190004+00:00
-- url     : https://prove2.me/theorems/2d9d697a-a337-53bc-a7e1-c6fe76c9f66b
-- title:
--   Unitary Chart Section Fderiv Below Diagonal
-- statement:
--   Definitions and structural lemmas for Unitary Chart Section Fderiv Below Diagonal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryChartSectionFderivBelowDiagonal.lean

import Mathlib
import Definitions.hex_2c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDomOfOrth
import Definitions.hex_fb.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryChartSectionFrameEntriesHasStrictFDerivAtStatement
import Definitions.hex_3a.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnGramSchmidtUpperTriangularFactorStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates GlobalTheory.SUVol GlobalTheory.RiemConst GlobalTheory.SUChartSection
open scoped ComplexConjugate ContDiff
namespace GlobalTheory.SUChartSection
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
end GlobalTheory.SUChartSection



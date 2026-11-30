-- Prove2me | Definitions.hex_23.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnGramSchmidtUpperTriangularFactor
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnGramSchmidtUpperTriangularFactor
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T09:57:52.652591+00:00
-- url     : https://prove2.me/theorems/23cf64d7-1323-41f5-9bdd-5e9cdb5abf62
-- title:
--   Cont Diff On Gram Schmidt Upper Triangular Factor
-- statement:
--   Definitions and structural lemmas for Cont Diff On Gram Schmidt Upper Triangular Factor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOnGramSchmidtUpperTriangularFactor.lean

import Mathlib
import Definitions.hex_2c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDomOfOrth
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
noncomputable section
namespace GlobalTheory.SUChartSection.GSSmooth
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
section Mat
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {s : Set W}
end Mat
end GlobalTheory.SUChartSection.GSSmooth


